"""Tests Lemma 2.1, equation (1) and the bounds eta <= eta_r of Proposition 2.2 on sparse sets.

For the boards of sides 4 and 5 all sparse sets are tested, for the sides 6 to 14 random ones, for which equation (2)
and the bound b(n) are tested as well. The central squares of sides 1 to 4 are treated completely.

Usage: python checks/check_ring_formula.py [control]
  control   leaves out the loose end cells in equation (1); this must fail
"""
import random
import sys
sys.dont_write_bytecode = True
from collections import Counter
from kingboard import accounting_holds, adjacent, components, finish, level, neighbors

control = 'control' in sys.argv
wrong = Counter()


def can_add(S, c):
    """S + c is sparse, if S is."""
    q = neighbors(c, S)
    return len(q) <= 2 and not (len(q) == 2 and adjacent(*q)) and all(len(neighbors(d, S)) <= 1 for d in q)


def all_sparse(N):
    cells, S = [(x, y) for y in range(N) for x in range(N)], set()

    def decide(i):
        if i == len(cells):
            yield S
            return
        yield from decide(i+1)
        if can_add(S, cells[i]):
            S.add(cells[i])
            yield from decide(i+1)
            S.discard(cells[i])
    return decide(0)


def test(S, N):
    """Compares both sides of Lemma 2.1(i), and h(P) with Lemma 2.1(ii) and equation (1), for the sparse set S."""
    far = N-1
    corners = {(0, 0), (0, far), (far, 0), (far, far)}
    diagonals = {(1, 1), (1, far-1), (far-1, 1), (far-1, far-1)}
    track = {(x, y) for x in range(1, N) for y in range(1, N) if x in (1, N-1) or y in (1, N-1)}
    ring = {c for c in S if level(c, N) <= 1}
    inner = S - ring
    points = {c: [(c[0]+i, c[1]+j) for i in (0, 1) for j in (0, 1) if (c[0]+i, c[1]+j) in track] for c in ring}
    covered = Counter(p for c in ring for p in points[c])
    edges = sum(len(neighbors(c, S)) for c in ring) - sum(len(neighbors(c, ring)) for c in ring)//2
    loss = 4*(N-2) - edges
    total = len(track) - len(covered)
    for P in components(ring):
        kappa, delta = len(P & corners), len(P & diagonals)
        omega = sum(covered[p] == 1 for c in P for p in points[c])
        degree = {c: len(neighbors(c, P)) for c in P}
        cycle = all(degree[c] == 2 for c in P)
        q = sum(len(neighbors(c, inner)) for c in P)
        twice = omega + delta - kappa + (0 if cycle else 2 - 2*q)
        h = twice//2
        total += h
        if twice % 2 or h < delta:
            wrong['Lemma 2.1(ii)'] += 1
        if len(P) == 1:
            continue
        # skew edges: {(1,2),(2,1)} and its images, the two level-1 neighbors of a diagonal cell across the corner
        skew = set()
        for x, y in diagonals:
            u, v = (x, y + (1 if y == 1 else -1)), (x + (1 if x == 1 else -1), y)
            if u in P and v in P:
                skew.add(frozenset((u, v)))
        loose = 0
        for c in P:
            if cycle or degree[c] != 1 or c in corners or neighbors(c, inner):
                continue
            f, = neighbors(c, P)
            upright = level(c, N) == 0 and level(f, N) == 1 and (c[0] == f[0] or c[1] == f[1])
            loose += not upright
        if h != delta + len(skew) + (0 if control else loose):
            wrong['equation (1)'] += 1
    if loss != total:
        wrong['Lemma 2.1(i)'] += 1
    return loss


for r, eta in ((1, 0), (2, 1), (3, 4), (4, 8)):
    number = most = 0
    for S in all_sparse(r):
        number += 1
        most = max(most, sum(len(neighbors(c, S)) for c in S)//2)
    print('central square of side %d: %d sparse sets, at most %d edges, eta_r = %d' % (r, number, most, eta))
    if most > eta:
        wrong['Proposition 2.2'] += 1
for N in (4,) if control else (4, 5):
    losses = [test(S, N) for S in all_sparse(N)]
    print('side %d: all %d sparse sets, least loss %d' % (N, len(losses), min(losses)))
if not control:
    random.seed(1)
    number, least = 0, Counter()
    for N in range(6, 15):
        cells = [(x, y) for x in range(N) for y in range(N)]
        for t in range(1000):
            random.shuffle(cells)
            if t % 3 == 1:    # the outer ring first
                cells.sort(key=lambda c: level(c, N) > 2)
            elif t % 3 == 2:  # the corners first
                cells.sort(key=lambda c: abs(c[0]-c[1]) > 2 and abs(c[0]+c[1]-N+1) > 2)
            S, share = set(), random.choice((0.6, 0.8, 1))
            for c in cells:
                if random.random() < share and can_add(S, c):
                    S.add(c)
            test(S, N)
            wrong['equation (2)'] += not accounting_holds(S, N)
            number += 1
    print('sides 6 to 14: %d random sparse sets' % number)
for name in ('Lemma 2.1(i)', 'Lemma 2.1(ii)', 'equation (1)', 'equation (2)', 'Proposition 2.2'):
    print('cases against %s: %d' % (name, wrong[name]))
finish(not any(wrong.values()))
