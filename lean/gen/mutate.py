# Mutation tests: writes changed copies of the Lean files into the folder given as the argument.
# Each copy differs from its source in the places printed below, and must fail to compile.
# Usage: python mutate.py <folder>
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
src = os.path.dirname(here)
dst = sys.argv[1]

TESTS = [
    # one cell of each starting cycle moved to a neighboring place
    ("Cycles.lean", "MutCycles.lean", [("(8, 6), (8, 7),", "(9, 6), (8, 7),"),
                                       ("(6, 6), (7, 7), (8, 6)", "(6, 6), (7, 6), (8, 6)")]),
    # the D-ring keeps the cell (4,0)
    ("Cycles.lean", "MutRing.lean", [("(2, 0), (3, 0), (4, 0)} :", "(2, 0), (3, 0)} :")]),
    # an edge between a border cell and the cell behind it is given to the wrong end
    ("Loss.lean", "MutLoss.lean", [("else if Up a a' b b' dx dy then 2", "else if Up a a' b b' dx dy then 0"),
                                   ("(-dx) (-dy) then 0", "(-dx) (-dy) then 2")]),
    # three neighbors allowed
    ("Loss.lean", "MutSparse.lean", [("o v8 \u2264 2)", "o v8 \u2264 3)")]),
]

for name, new, changes in TESTS:
    text = open(os.path.join(src, name), encoding="utf-8").read()
    for a, b in changes:
        assert text.count(a) == 1, (name, ascii(a), text.count(a))
        text = text.replace(a, b)
        print(new, ":", ascii(a), "->", ascii(b))
    with open(os.path.join(dst, new), "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
