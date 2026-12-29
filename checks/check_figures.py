"""Tests the sets of cycles/figures.txt, and compares them with the pictures in jj07.tex.

Every set must be a single induced cycle with the number of cells given in the caption. The program reads the cells,
the labels and the marks of deleted and added cells from the TeX source. Labels must lie on cells of the set and be
neighbors where the paper says so; the dark cells of Figure 1 must be the frame F_n; and the moves must lead to systems.

Usage: python checks/check_figures.py [control]
  control   takes one cell out of the first set; this must fail
"""
import os
import re
import sys
sys.dont_write_bytecode = True
from kingboard import (HERE, adjacent, b, components, finish, frame, is_induced_cycle, is_system, level, outer,
                       read_pictures)

# panel: side, number of cells, pairs of labels that are neighbors, number of cells after the move
PANELS = [('Figure 1, left', 13, 82, '', None), ('Figure 1, middle', 14, 95, '', None),
          ('Figure 1, right', 21, 218, '', None), ('Figure 2, left', 13, b(13)-3, '', None),
          ('Figure 2, right', 17, b(17)-2, '', 82), ('Figure 3, left', 13, b(13)-3, "v-e v'-e' e-f e'-f'", None),
          ('Figure 3, middle', 13, b(13)-3, "v-e v'-e' e-f e'-f'", None),
          ('Figure 3, right', 17, b(17)-12, "v-e v'-e' e-f e'-f d_0-d_1 y-w", None),
          ('Figure 4, left', 14, b(14)-6, '', 45), ('Figure 4, right', 14, b(14)-4, "v-e v'-e'", 47)]


def drawn(text):
    """The cells drawn by the macro R{row}{first/last,...}, by color."""
    found = {}

    def add(color, y, spans):
        for span in spans.split(','):
            p, q = map(int, span.split('/'))
            for x in range(p, q+1):
                assert not any((x, y) in S for S in found.values()), 'a cell is drawn twice'
                found.setdefault(color, set()).add((x, y))
    for color, body in re.findall(r'\\begin\{scope\}\[color=([^\]]*)\](.*?)\\end\{scope\}', text, re.S):
        loop = r'\\foreach \\y in \{(\d+),\.\.\.,(\d+)\}\{\\R\{\\y\}\{([^}]*)\}\}'
        for low, high, spans in re.findall(loop, body):
            for y in range(int(low), int(high)+1):
                add(color, y, spans)
        body = re.sub(loop, '', body)
        for y, spans in re.findall(r'\\R\{(\d+)\}\{([^}]*)\}', body):
            add(color, int(y), spans)
        assert not re.sub(r'\\R\{\d+\}\{[^}]*\}', '', body).strip(), 'something else is drawn'
    return found


def pictures():
    """The panels of the TeX file: side, cells by color, labels, deleted cells, added cells."""
    with open(os.path.join(HERE, '..', 'jj07.tex'), encoding='utf8') as f:
        tex = f.read()
    for figure in re.findall(r'\\begin\{tikzpicture\}(.*?)\\end\{tikzpicture\}', tex, re.S):
        parts = re.split(r'\\brd\{(\d+)\}', figure)
        for i in range(1, len(parts), 2):
            after = parts[i+1].split(r'\begin{scope}')[0]
            labels = {name: (int(x), int(y)) for x, y, name in
                      re.findall(r'\\Lb(?:\[\w+\])?\{(\d+)\}\{(\d+)\}\{([^}]*)\}', after)}
            marks = [{(int(x), int(y)) for x, y in re.findall(r'\\%s\{(\d+)\}\{(\d+)\}' % m, after)}
                     for m in ('del', 'add')]
            yield int(parts[i]), drawn(parts[i-1]), labels, *marks


sets = read_pictures('figures.txt')
if 'control' in sys.argv:
    title, n, S = sets[0]
    sets[0] = title, n, S - {min(S)}
panels = list(pictures())
ok = len(sets) == len(panels) == len(PANELS)
print('panels in cycles/figures.txt %d, in jj07.tex %d' % (len(sets), len(panels)))
for wanted, (title, n, S), (side, colors, labels, deleted, added) in zip(PANELS, sets, panels):
    name, wanted_n, size, pairs, moved = wanted
    good = {'one induced cycle': title == name and is_induced_cycle(S),
            'n and number of cells': n == side == wanted_n and len(S) == size,
            'the cells of the picture': S == {c for T in colors.values() for c in T}}
    if name.startswith('Figure 1'):
        good['dark cells are F_n'] = colors['rng'] == frame(n)
    if name == 'Figure 2, left':
        strands = [T for color, T in colors.items() if 'blue' in color or 'orange' in color]
        parts = components(outer(S, n))
        good['two strands, blue and orange'] = len(strands) == len(parts) == 2 and all(T in parts for T in strands)
    if labels:
        good['labels'] = (all(c in S for c in labels.values())
                          and all(adjacent(*(labels[q] for q in pair.split('-'))) for pair in pairs.split()))
    if name == 'Figure 3, right':
        good['y is an isolated entry of B"'] = (level(labels['y'], n) == 6 and
                                                all(level(c, n) < 6 for c in S if adjacent(c, labels['y'])))
    if moved:
        T = {c for c in S if level(c, n) >= 2}
        result = (T - deleted) | added
        good['the move leads to a system with %d cells' % moved] = (deleted <= T and not added & S and is_system(result)
                                                                   and len(result) == moved)
        if name == 'Figure 2, right':
            good['which is the cycle of Figure 1, left'] = {(x-2, y-2) for x, y in result} == sets[0][2]
    print('%s: n = %d, %d cells; %s' % (title, n, len(S), '; '.join('%s: %s' % q for q in good.items())))
    ok = ok and all(good.values())
finish(ok)
