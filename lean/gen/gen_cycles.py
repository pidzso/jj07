# Prints the ordered cell lists c13 and c14 of Cycles.lean and checks them with integer arithmetic only.
# Input: the rows of the two cycles (row y : occupied columns x), as in the figure of the paper.
# Order: starts with (1,0), (2,1) and ends with (0,1), so consecutive cells of the closed list are king neighbors.
import sys

R13 = {0: [1] + list(range(5, 12)), 1: [0, 2, 4, 12], 2: [0, 2, 4, 7, 9, 12], 3: [0, 2, 4, 6, 8, 10, 12],
       4: [0, 2, 4, 6, 10, 12], 5: [0, 2, 4, 7, 10, 12], 6: [0, 2, 5, 8, 10, 12], 7: [0, 2, 4, 8, 10, 12],
       8: [0, 2, 5, 6, 7, 10, 12], 9: [0, 2, 10, 12], 10: [0, 3, 4, 5, 6, 7, 8, 9, 12], 11: [0, 12],
       12: list(range(1, 12))}
R14 = {0: [1] + list(range(5, 13)), 1: [0, 2, 4, 13], 2: [0, 2, 4, 7, 10, 13], 3: [0, 2, 4, 6, 8, 9, 11, 13],
       4: [0, 2, 4, 6, 11, 13], 5: [0, 2, 4, 6, 11, 13], 6: [0, 2, 4, 6, 8, 11, 13], 7: [0, 2, 4, 7, 9, 11, 13],
       8: [0, 2, 4, 9, 11, 13], 9: [0, 2, 5, 6, 7, 8, 11, 13], 10: [0, 2, 11, 13],
       11: [0, 3, 4, 5, 6, 7, 8, 9, 10, 13], 12: [0, 13], 13: list(range(1, 13))}


def king(p, q):
    return max(abs(p[0] - q[0]), abs(p[1] - q[1])) == 1


def dring(n):
    s = {(x, y) for x in range(n) for y in range(n) if min(x, y, n - 1 - x, n - 1 - y) == 0}
    s -= {(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1), (2, 0), (3, 0), (4, 0)}
    return s | {(2, 1), (4, 1)}


def order(cells):
    seq = [(1, 0), (2, 1)]
    while True:
        nxt = [c for c in cells if king(c, seq[-1]) and c != seq[-2]]
        assert len(nxt) == 1, (seq[-1], nxt)
        if nxt[0] == seq[0]:
            return seq
        seq.append(nxt[0])


def check(seq, cells, n, length):
    m = len(seq)
    assert m == length == len(cells) == len(set(seq)) and set(seq) == cells
    assert all(0 <= x < n and 0 <= y < n for x, y in seq)
    for i in range(m):
        for j in range(m):
            assert king(seq[i], seq[j]) == ((i - j) % m in (1, m - 1))
    assert seq[0] == (1, 0) and seq[1] == (2, 1) and seq[-1] == (0, 1)
    assert {c for c in cells if min(c[0], c[1], n - 1 - c[0], n - 1 - c[1]) <= 1} == dring(n)


for name, rows, n, length in (("c13", R13, 13, 82), ("c14", R14, 14, 95)):
    cells = {(x, y) for y, xs in rows.items() for x in xs}
    seq = order(cells)
    check(seq, cells, n, length)
    out, line = [], "  ["
    for k, c in enumerate(seq):
        tok = "(%d, %d)" % c + ("]" if k == len(seq) - 1 else ", ")
        if len(line) + len(tok) > 98:
            out.append(line.rstrip())
            line = "   "
        line += tok
    out.append(line)
    print("def %s : List (\u2124 \u00d7 \u2124) :=" % name if sys.stdout.encoding.lower().startswith("utf") else "def %s : List (Int x Int) :=" % name)
    print("\n".join(out))
    print()
