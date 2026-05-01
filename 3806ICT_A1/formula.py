# This file is used to define how logical formulas are represented 

from dataclasses import dataclass
from typing import Optional, Tuple

# Formula class represents logical expression

@dataclass(frozen=True) # cannot be changed so it can be used in sets

class Formula:
    #type of formula
    kind: str

    # used for atomic formulas 
    name: Optional[str] = None

    # arguments for predicates
    args: Tuple[str, ...] = ()

    # left and right children for binary operators
    left: Optional["Formula"] = None
    right: Optional["Formula"] = None

    # variable name for quantifiers
    var: Optional[str] = None

    # body of quantifier
    body: Optional["Formula"] = None

    # convert formula back to readable string for print
    def __str__(self):

        # atomic
        if self.kind == "ATOM":
            return self.name if not self.args else f"{self.name}({','.join(self.args)})"

        # negation
        if self.kind == "NOT":
            return f"~{self.left}"
        
        # binary operators
        if self.kind in {"AND", "OR", "IMP"}:
            # map names to symbols
            op = {"AND": "&", "OR": "|", "IMP": "->"}[self.kind]
            return f"({self.left} {op} {self.right})" 

        # quantifiers
        if self.kind in {"FORALL", "EXISTS"}:
            q = "forall" if self.kind == "FORALL" else "exists"
            return f"{q} {self.var}. {self.body}"
        
        return self.kind
    
    # measure how complex formula is to help improve algos
    def complexity(self):

        # find atomic formulas as they are the easiest
        if self.kind == "ATOM":
            return 1
        
        # negation adds an extra level of complexity
        if self.kind == "NOT":
            return 1 + self.left.complexity()
        
        # binary operators combine L&R complexity
        if self.kind in {"AND", "OR", "IMP"}:
            return 1 + self.left.complexity() + self.right.complexity()
        
        # quantifiers add complecity based on body
        if self.kind in {"FORALL", "EXISTS"}:
            return 1 + self.body.complexity()
        
        return 1
    
# replace variable with term
def substitute(formula: Formula, var: str, term: str) -> Formula:

    # if its an atomic formula, replace variable in arguments
    if formula.kind == "ATOM":
        new_args = tuple(term if arg == var else arg for arg in formula.args)
        return Formula("ATOM", formula.name, new_args)
        
    # negation - apply substitution inside
    if formula.kind == "NOT":
        return Formula("NOT", left=substitute(formula.left, var, term))
        
    # binary operators - substitution on both sides
    if formula.kind in {"AND", "OR", "IMP"}:
        return Formula(
            formula.kind,
            left=substitute(formula.left, var, term),
            right=substitute(formula.right, var, term)
        )

    # quantifiers
    if formula.kind in {"FORALL", "EXISTS"}:
    # do not replace variable if bound here
        if formula.var == var:
            return formula
        
    # or substitute in body
        return Formula(
            formula.kind,
            var=formula.var,
            body=substitute(formula.body, var, term)
        )

