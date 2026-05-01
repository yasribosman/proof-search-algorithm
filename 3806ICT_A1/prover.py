from dataclasses import dataclass
from typing import FrozenSet
from formula import Formula


# A sequent represents: Γ ⊢ Δ
# left = assumptions and right = what we are trying to prove
@dataclass(frozen=True)
class Sequent:
    left: FrozenSet[Formula]   # assumptions
    right: FrozenSet[Formula]  # what to prove

    def __str__(self):
        l = ", ".join(map(str, self.left)) or " "
        r = ", ".join(map(str, self.right)) or " "
        return f"{l} |- {r}"


# if same formula on both side, branch is closed
def is_closed(seq):
    return bool(seq.left & seq.right)


# apply rules to break formula down
def expand(seq):
    L = set(seq.left)
    R = set(seq.right)

    # try rules on right side first 
    for f in list(R):

        # implication - move left part across
        ## A -> B becomes add A to left, and keep B on the right
        if f.kind == "IMP":
            R.remove(f)
            L.add(f.left)
            R.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # OR: add both options to right
        if f.kind == "OR":
            R.remove(f)
            R.add(f.left)
            R.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # AND: two seperate branches
        if f.kind == "AND":
            R.remove(f)
            return [
                Sequent(frozenset(L), frozenset(R | {f.left})),
                Sequent(frozenset(L), frozenset(R | {f.right}))
            ]

        # NOT: move to left side
        if f.kind == "NOT":
            R.remove(f)
            L.add(f.left)
            return [Sequent(frozenset(L), frozenset(R))]
        
    # handle left side (assumptions)
    for f in list(L):

        # AND on left: break into both parts
        if f.kind == "AND":
            L.remove(f)
            L.add(f.left)
            L.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # OR on left: branch
        if f.kind == "OR":
            L.remove(f)
            return [
                Sequent(frozenset(L | {f.left}), frozenset(R)),
                Sequent(frozenset(L | {f.right}), frozenset(R))
            ]

        # implication on left: branch
        if f.kind == "IMP":
            L.remove(f)
            return [
                Sequent(frozenset(L), frozenset(R | {f.left})),
                Sequent(frozenset(L | {f.right}), frozenset(R))
            ]

        # NOT on left: move to right
        if f.kind == "NOT":
            L.remove(f)
            R.add(f.left)
            return [Sequent(frozenset(L), frozenset(R))]

    return []

def expand_ordered(seq):
    L = set(seq.left)
    R = set(seq.right)

    # try rules on right side first 
    for f in sorted(R, key=lambda x: x.complexity()):

        # implication - move left part across
        ## A -> B becomes add A to left, and keep B on the right
        if f.kind == "IMP":
            R.remove(f)
            L.add(f.left)
            R.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # OR: add both options to right
        if f.kind == "OR":
            R.remove(f)
            R.add(f.left)
            R.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # AND: two seperate branches
        if f.kind == "AND":
            R.remove(f)
            return [
                Sequent(frozenset(L), frozenset(R | {f.left})),
                Sequent(frozenset(L), frozenset(R | {f.right}))
            ]

        # NOT: move to left side
        if f.kind == "NOT":
            R.remove(f)
            L.add(f.left)
            return [Sequent(frozenset(L), frozenset(R))]
        
    # handle left side (assumptions)
    for f in sorted(L, key=lambda x: x.complexity()):

        # AND on left: break into both parts
        if f.kind == "AND":
            L.remove(f)
            L.add(f.left)
            L.add(f.right)
            return [Sequent(frozenset(L), frozenset(R))]

        # OR on left: branch
        if f.kind == "OR":
            L.remove(f)
            return [
                Sequent(frozenset(L | {f.left}), frozenset(R)),
                Sequent(frozenset(L | {f.right}), frozenset(R))
            ]

        # implication on left: branch
        if f.kind == "IMP":
            L.remove(f)
            return [
                Sequent(frozenset(L), frozenset(R | {f.left})),
                Sequent(frozenset(L | {f.right}), frozenset(R))
            ]

        # NOT on left: move to right
        if f.kind == "NOT":
            L.remove(f)
            R.add(f.left)
            return [Sequent(frozenset(L), frozenset(R))]

    return []


    


# main proof search
def prove_baseline(formula, max_steps=1000):

    # start with ⊢ A
    initial = Sequent(frozenset(), frozenset({formula}))

    stack = [initial]
    steps = 0


    while stack and steps < max_steps: # keep going until we run out of branches or hit the limit
        seq = stack.pop()

        # If closed, skip
        if is_closed(seq):
            continue

        # apply rules
        children = expand(seq)

        # If no rules apply, its an open branch so not valid
        if not children:
            return False, steps

        stack.extend(children) # explore new branches
        steps += 1

    # if all branches closed
    return True, steps

# improved with duplicate removal proof search
def prove_duplicate(formula, max_steps=1000):

    # start with ⊢ A
    initial = Sequent(frozenset(), frozenset({formula}))

    stack = [initial]
    steps = 0

    seen = set() # stores sequents already checked

    while stack and steps < max_steps: # keep going until we run out of branches or hit the limit
        seq = stack.pop()

        # skip sequent if already seen
        if seq in seen:
            continue

        seen.add(seq)

        # If closed, skip
        if is_closed(seq):
            continue

        # apply rules
        children = expand(seq)

        # If no rules apply, its an open branch so not valid
        if not children:
            return False, steps

        stack.extend(children) # explore new branches
        steps += 1

    # if all branches closed
    return True, steps

# improved with rule ordering proof search
def prove_ordering(formula, max_steps=1000):

    # start with ⊢ A
    initial = Sequent(frozenset(), frozenset({formula}))

    stack = [initial]
    steps = 0

    while stack and steps < max_steps: # keep going until we run out of branches or hit the limit
        seq = stack.pop()

        # If closed, skip
        if is_closed(seq):
            continue

        # apply rules
        children = expand_ordered(seq)

        # If no rules apply, its an open branch so not valid
        if not children:
            return False, steps

        stack.extend(children) # explore new branches
        steps += 1

    # if all branches closed
    return True, steps

# improved with both proof search
## duplicate removal and rule ordering
def prove_improved(formula, max_steps=1000):

    # start with ⊢ A
    initial = Sequent(frozenset(), frozenset({formula}))

    stack = [initial]
    steps = 0

    seen = set() # stores sequents already checked

    while stack and steps < max_steps: # keep going until we run out of branches or hit the limit
        seq = stack.pop()

        # skip sequent if already seen(duplicate removal)
        if seq in seen:
            continue

        seen.add(seq)

        # If closed, skip
        if is_closed(seq):
            continue

        # apply rules: rule ordering
        children = expand_ordered(seq)

        # If no rules apply, its an open branch so not valid
        if not children:
            return False, steps

        stack.extend(children) # explore new branches
        steps += 1

    # if all branches closed
    return True, steps
