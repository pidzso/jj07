"""Tests every system of a list from its cells alone, and compares the counts with Proposition 10.1 and Section 10.

Usage: python checks/check_lists.py n list [--same other] [--half other] [--drop] [--change]
  --same other   the other list must hold the same systems
  --half other   the other list and the images of its systems in the middle row must together be the same systems
  --drop         control: leaves out the last system of the list
  --change       control: takes one cell out of the first system of the list
"""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from kingboard import (accounting_holds, b, components, d_ring, finish, grow, images, is_system, level, outer, read_list,
                       read_pictures)

# numbers of the paper: number of systems by size, and for the longest single cycles: length, number, classes, number
# with a non-trivial symmetry, number that contain an image of the D-ring
SYSTEMS = {9: {38: 3452, 39: 160, 40: 7}, 10: {47: 3808, 48: 81},
           13: {82: 8718, 83: 244, 84: 7}, 14: {95: 6204, 96: 81},
           17: {142: 14236, 143: 328, 144: 7}, 18: {159: 8392, 160: 81}}
CYCLES = {9: (38, 1260, 166, 68, 216), 10: (47, 640, 80, 0, 208), 13: (82, 552, 69, 0, 552), 14: (95, 576, 72, 0, 576),
          17: (142, 552, 69, 0, 552), 18: (159, 576, 72, 0, 576)}

n, listed = int(sys.argv[1]), read_list(sys.argv[2], int(sys.argv[1]))
if '--drop' in sys.argv:
    listed.pop()
if '--change' in sys.argv:
    listed[0] = listed[0] - {min(listed[0])}
ok = True


def report(text, value, wanted=None):
    global ok
    good = wanted is None or value == wanted
    ok = ok and good
    print(text + ':', value if good else '%s, but the paper has %s' % (value, wanted))


all_sets = set(listed)
report('n %d, systems in the list' % n, len(listed))
report('different systems', len(all_sets), len(listed))
sizes = dict(sorted(Counter(map(len, listed)).items()))
report('number of systems by number of cells', sizes, SYSTEMS.get(n))
report('least number of cells is b(n)-2', min(sizes) == b(n)-2, True)
bad = [S for S in listed if not is_system(S)]
report('listed sets that are not systems', len(bad), 0)
report('systems for which equation (2) fails', sum(not accounting_holds(S, n) for S in listed), 0)
report('list closed under the eight symmetries', all(T in all_sets for S in listed for T in images(S, n)), True)

parts = {S: components(S) for S in listed}
single = [S for S in listed if len(parts[S]) == 1]
longest = max(map(len, single))
single = [S for S in single if len(S) == longest]
rings = images(d_ring(n), n)
classes = {min(tuple(sorted(T)) for T in images(S, n)) for S in single}
symmetric = sum(len(set(images(S, n))) < 8 for S in single)
with_ring = sum(any(R <= S for R in rings) for S in single)
report('longest single cycles: length, number, classes, with a non-trivial symmetry, with an image of the D-ring',
       (longest, len(single), len(classes), symmetric, with_ring), CYCLES[n])

if n >= 13:  # Proposition 10.1(a), Theorem 4.1, Theorem B(a), (b)
    reach = [S for S in listed if all(min(level(c, n) for c in P) <= 1 for P in parts[S])]
    report('systems in which every component has a cell of level 0 or 1', len(reach), CYCLES[n][1])
    report('of these, not a single cycle with b(n)-2 cells', sum(len(parts[S]) > 1 or len(S) != b(n)-2 for S in reach), 0)
    report('of these, cells of levels 0 and 1 not an image of the D-ring', sum(outer(S, n) not in rings for S in reach), 0)
    start = 13 if n % 2 else 14
    kept = [S for _, _, S in read_pictures('n%d.txt' % start)]
    for m in range(start+4, n+1, 4):
        kept = [grow(S, m) for S in kept]
    report('they are the images of the cycles of cycles/n%d.txt%s' % (start, '' if n == start else ', carried to n = %d' % n),
           set(reach) == {T for S in kept for T in images(S, n)}, True)

for option in ('--same', '--half'):
    if option in sys.argv:
        path = sys.argv[sys.argv.index(option)+1]
        other = read_list(path, n)
        text = 'systems in the other list %d, the same systems' % len(other)
        if option == '--half':
            text = 'systems in the other list %d, with their images in the middle row the same systems' % len(other)
            other += [frozenset((x, n-1-y) for x, y in S) for S in other]
        report(text, set(other) == all_sets, True)
finish(ok)
