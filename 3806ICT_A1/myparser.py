# This file converts text into Formula objects

import re
from formula import Formula

# find all tokens - break down each section
TOKEN_RE = re.compile(r"""
                        forall|exists|[A-Za-z][A-Za-z0-9_]*|->|[()~&|.,]
                      """, re.VERBOSE)

class Parser:
    def __init__(self, text):
        self.tokens = TOKEN_RE.findall(text)
        self.i = 0 # current pos in token list

    # look at current token without remoing
    def peek(self):
        if self.i < len(self.tokens): 
            return self.tokens[self.i]
        return None
    
    # removes current token and moves forward
    def eat(self, expected=None):
        token = self.peek()

        if token is None: # if we run out of tokens unexpectedly, raise error
            raise SyntaxError("Unexpected end of input ")
        
        if expected and token != expected: # error if token is not as expected
            raise SyntaxError(f"Expected {expected}, got {token}")
        
        # move to next token
        self.i += 1
        return token
    
    # entry point of parser
    def parse(self):
        return self.parse_imp()

    # handles A -> B
    def parse_imp(self):
        left = self.parse_or()

        if self.peek() == "->":
            self.eat("->")
            right = self.parse_imp()
            return Formula("IMP", left=left, right=right)

        return left

    # handles A | B
    def parse_or(self):
        left = self.parse_and()

        # handles mutiple ORs
        while self.peek() == "|":
            self.eat("|")
            left = Formula("OR", left=left, right=self.parse_and())

        return left

    # handles A & B
    def parse_and(self):
        left = self.parse_unary()

        while self.peek() == "&":
            self.eat("&")
            left = Formula("AND", left=left, right=self.parse_unary())

        return left

    # handles parse unary expressions
    def parse_unary(self):
        token = self.peek()

        # nOT
        if token == "~":
            self.eat("~")
            return Formula("NOT", left=self.parse_unary())

        # quantifiers
        if token in ("forall", "exists"):
            q = self.eat()
            var = self.eat()

            if self.peek() == ".":
                self.eat(".")

            body = self.parse_unary()

            return Formula("FORALL" if q == "forall" else "EXISTS", var=var, body=body)

        # parentheses
        if token == "(":
            self.eat("(")
            formula = self.parse_imp()
            self.eat(")")
            return formula

        # otherwise: atomic formula
        return self.parse_atom()

    def parse_atom(self):
        name = self.eat()
        args = []

        if self.peek() == "(":
            self.eat("(")

            while self.peek() != ")":
                args.append(self.eat())

                if self.peek() == ",":
                    self.eat(",")

            self.eat(")")

        return Formula("ATOM", name=name, args=tuple(args))

# parse full formula string
def parse_formula(text):
    return Parser(text).parse()  