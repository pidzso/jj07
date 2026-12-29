"""Tests the 69 and 72 cycles of the folder cycles, carries them to larger boards by Lemma 9.1, and compares their outer
parts with the frame F_n (Theorem B(a)), which is also compared with the set D_n of Beluhov's paper.

Usage: python checks/check_frame.py last [control]
  last      the largest side of the board, for example 34
  control   uses D_n itself in place of its reflection F_n; this must fail
"""
import sys
sys.dont_write_bytecode = True
from kingboard import (b, d_ring, finish, frame, grow, images, is_induced_cycle, level, outer, read_pictures, shrink)


def beluhov_frame(n, start):
    """The set D_n for n* = start, from its definition in Section 7 of Beluhov's paper."""
    D = {(x, y) for x in range(n) for y in range(n) if x-y >= 1 and x+y <= n-2 and y % 2 == 0 and y <= (n-start)//2}
    D = {c for T in images(D, n) for c in T}
    D -= {(0, 2), (0, 3), (0, 4)}
    D |= {(1, 2), (1, 4)}
    for i in range(2, (n-start)//2 + 1, 2):
        D -= {(i, i+1), (i, i+3), (i, i+4)}
        D |= {(i, i), (i+1, i+2), (i+1, i+4)}
    return frozenset(D)


last, control = int(sys.argv[1]), 'control' in sys.argv
ok = True
for start, number in ((13, 69), (14, 72)):
    cycles = [S for _, n, S in read_pictures('n%d.txt' % start) if n == start]
    good = (len(cycles) == number and all(is_induced_cycle(S) and len(S) == b(start)-2 for S in cycles)
            and all(outer(S, start) == d_ring(start) for S in cycles))
    everything = {T for S in cycles for T in images(S, start)}
    print('n %d: %d cycles with %d cells and the D-ring: %s; different images under the symmetries: %d'
          % (start, len(cycles), b(start)-2, good, len(everything)))
    ok = ok and good and len(everything) == 8*number
    for n in range(start+4, last+1, 4):
        carried = [grow(S, n) for S in cycles]
        induced = all(is_induced_cycle(U) and len(U) == b(n)-2 for U in carried)
        back = all(shrink(U, n) == S for U, S in zip(carried, cycles))
        width = (n-start)//2 + 2  # the levels outside the concentric board of side start-4
        F = beluhov_frame(n, start)
        if not control:
            F = frozenset((y, x) for x, y in F)
        same = F == frame(n) and all(level(c, n) < width for c in F)
        equal = sum(outer(U, n, width) == F for U in carried)
        print('n %d: %d different induced cycles with b(n)-2 = %d cells: %s; Lemma 9.1 leads back: %s; '
              'D_n, %s, is F_n: %s; cycles equal to it outside the square of side %d: %d'
              % (n, len(set(carried)), b(n)-2, induced, back, 'not reflected' if control else 'reflected', same,
                 start-4, equal))
        ok = ok and induced and back and same and equal == len(set(carried)) == number
        cycles = carried
finish(ok)
