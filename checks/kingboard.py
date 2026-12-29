"""Boards, systems, symmetries, the D-ring and the frame, as defined in the paper; used by the programs of this folder.

A cell is a pair (x, y) with 0 <= x, y <= n-1; a set of cells is a frozenset of pairs.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
CYCLES = os.path.join(HERE, '..', 'cycles')
STEPS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1) if (i, j) != (0, 0)]


def b(n):
    return {0: n*n//2, 1: (n*n-1)//2, 2: n*n//2 - 1, 3: (n*n-1)//2}[n % 4]


def neighbors(c, S):
    return [(c[0]+i, c[1]+j) for i, j in STEPS if (c[0]+i, c[1]+j) in S]


def adjacent(c, d):
    return max(abs(c[0]-d[0]), abs(c[1]-d[1])) == 1


def level(c, n):
    return min(c[0], c[1], n-1-c[0], n-1-c[1])


def is_system(S):
    """Every cell has exactly two neighbors in S, and these are not neighbors of each other."""
    for c in S:
        q = neighbors(c, S)
        if len(q) != 2 or adjacent(*q):
            return False
    return bool(S)


def components(S):
    left, found = set(S), []
    while left:
        stack = [left.pop()]
        part = set(stack)
        while stack:
            for d in neighbors(stack.pop(), left):
                left.discard(d)
                part.add(d)
                stack.append(d)
        found.append(part)
    return found


def is_induced_cycle(S):
    return is_system(S) and len(components(S)) == 1


def images(S, n):
    """The images of S under the eight symmetries of the board; the first one is S."""
    m = n - 1
    maps = [lambda x, y: (x, y), lambda x, y: (m-x, y), lambda x, y: (x, m-y), lambda x, y: (m-x, m-y),
            lambda x, y: (y, x), lambda x, y: (m-y, x), lambda x, y: (y, m-x), lambda x, y: (m-y, m-x)]
    return [frozenset(f(x, y) for x, y in S) for f in maps]


def outer(S, n, levels=2):
    """The cells of S of level less than `levels`."""
    return frozenset(c for c in S if level(c, n) < levels)


def d_ring(n):
    R = {(x, y) for x in range(n) for y in range(n) if level((x, y), n) == 0}
    R -= {(0, 0), (n-1, 0), (0, n-1), (n-1, n-1), (2, 0), (3, 0), (4, 0)}
    return frozenset(R | {(2, 1), (4, 1)})


def frame(n):
    """F_n of Section 1.1."""
    start = 13 if n % 2 else 14
    F = set(d_ring(n))
    for i in range(2, (n-start)//2 + 1, 2):
        D = set(d_ring(n-2*i))
        D.remove((1, 0))
        F |= {(x+i, y+i) for x, y in D | {(0, 0), (2, 0)}}
    return frozenset(F)


def grow(C, n):
    """From a cycle C of side n-4 whose outer part is the D-ring to side n: the inverse map of Lemma 9.1."""
    T = (set(C) - {(1, 0)}) | {(0, 0), (2, 0)}
    return frozenset({(x+2, y+2) for x, y in T} | d_ring(n))


def shrink(U, n):
    """The map of Lemma 9.1, from side n to side n-4."""
    T = {(x-2, y-2) for x, y in U if level((x, y), n) >= 2}
    return frozenset((T - {(0, 0), (2, 0)}) | {(1, 0)})


def ring_loss(S, n, j):
    """The loss of the part of S on the concentric board of side n-4j, from its definition."""
    A = {c for c in S if level(c, n) >= 2*j}
    touching = sum(1 for c in A for d in neighbors(c, A) if c < d and min(level(c, n), level(d, n)) <= 2*j+1)
    return 4*(n-4*j-2) - touching


def accounting_holds(S, n):
    """Equation (2): b(n) minus the number of edges is the sum of the losses and of eta_r - eta."""
    r = (n-1) % 4 + 1
    J = (n-r)//4
    core = {c for c in S if level(c, n) >= 2*J}
    eta = sum(len(neighbors(c, core)) for c in core)//2
    edges = sum(len(neighbors(c, S)) for c in S)//2
    losses = [ring_loss(S, n, j) for j in range(J)]
    rest = {1: 0, 2: 1, 3: 4, 4: 8}[r] - eta
    return min(losses + [rest]) >= 0 and b(n)-edges == sum(losses) + rest


def read_list(path, n):
    """The lists of the Go programs: n row numbers in a line, bit x of number y is the cell (x, y)."""
    found, cells = [], [[(x, y) for x in range(n)] for y in range(n)]
    with open(path) as f:
        for line in f:
            rows = [int(q) for q in line.split()]
            assert len(rows) == n
            found.append(frozenset(c for y in range(n) for c in cells[y] if rows[y] >> c[0] & 1))
    return found


def read_pictures(name):
    """The files of the folder cycles: a title line, then the rows of the board, the row y = n-1 first, # for a cell of
    the set. Returns a list of (title, n, set)."""
    with open(os.path.join(CYCLES, name)) as f:
        blocks = f.read().strip().split('\n\n')
    found = []
    for block in blocks:
        title, *rows = block.split('\n')
        n = len(rows)
        assert all(len(r) == n and set(r) <= {'#', '.'} for r in rows)
        found.append((title, n, frozenset((x, n-1-i) for i, r in enumerate(rows) for x in range(n) if r[x] == '#')))
    return found


def finish(ok):
    print('PASS' if ok else 'FAIL')
    raise SystemExit(0 if ok else 1)
