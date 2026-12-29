# Lean files: long induced cycles of the king graph, and the edges at the outer ring

Two parts of the paper: the lower bound for the greatest length of an induced cycle (two explicit cycles and the step from side n to side n + 4), and the bound for the number of edges of a sparse set. The column Paper names the statement of the paper.

## Files

- `Cycles.lean`: the two cycles of sides 13 and 14, the frame step, the lower bounds.
- `Loss.lean`: the edges of a sparse set at the outer ring of width 2, the bound for all edges, systems and cycles.
- `gen/gen_cycles.py`: orders the cells of the two cycles, checks them in integer arithmetic and prints the lists `c13` and `c14`.
- `gen/mutate.py`: the mutation tests.

Both Lean files are written by hand, with the lists `c13` and `c14` taken from the output of `gen/gen_cycles.py`. Each file imports Mathlib only and compiles on its own; the definitions `King`, `board`, `level` and `IsInducedCycle` occur in both files with the same text.

## Definitions

- "The board of side n is the set of the cells (x,y) with integers 0 <= x, y <= n-1": `board n`, a finite set of pairs of integers.
- "Two different cells are neighbors if they share a point, that is, if a king can move from one to the other": `King p q` says that p and q are different and that both coordinates differ by at most 1.
- "A cycle is induced if two of its vertices are adjacent only when they are consecutive on the cycle; we identify an induced cycle with the set of its cells": `IsInducedCycle n C` says that the set C lies on the board and that its cells can be numbered, without repetition, by the integers modulo some L >= 3 such that two cells are neighbors if and only if their numbers are consecutive modulo L. `isInducedCycle_iff` proves that this is the same as: the subgraph of the king graph induced on C is isomorphic to the cycle graph of Mathlib with L >= 3 vertices.
- "Its length is the number of its cells": `C.card`. "a(n) is the greatest length of an induced cycle": `a n` is the supremum of the lengths of all induced cycles on the board of side n; the set of these lengths is bounded, and `card_le_a` proves that no induced cycle is longer than `a n` (for a board without an induced cycle, `a n` is 0).
- "The level of a cell is its distance min(x, y, n-1-x, n-1-y) to the border": `level n p`.
- "The D-ring consists of all cells of level 0 except the four corner cells and (2,0), (3,0), (4,0), together with (2,1), (4,1)": `dring n`. "The cells of levels 0 and 1" of a set C: `outer n C`.
- The corner condition `Corner C`: (1,0), (0,1), (2,1) are in C and (3,0), (3,1) are not. It holds for every C whose cells of levels 0 and 1 are the D-ring of a board of side at least 9 (`corner_of_outer`). It is all that the frame step uses.
- "Replace (1,0) by (0,0) and (2,0). Add the D-ring of the whole board": `frameExt n C`, in the coordinates of the board of side n + 4, so the changed set C is moved by (2,2).
- "A set of cells is sparse if no three cells of S are pairwise neighbors and every cell of S has at most two neighbors in S": `Sparse S`.
- "An edge of S is a pair of neighbors in S": `edges S`, a finite set of unordered pairs. "The edges with at least one end in the outer ring": `ringEdges n S`, those with an end of level 0 or 1.
- "b(n) = (n^2-1)/2 for odd n, n^2/2 - 1 for n = 2 mod 4, n^2/2 for n = 0 mod 4": `b n`.
- "A system is a non-empty set in which every cell has exactly two neighbors, and these two are not neighbors of each other": `IsSystem S`; the empty set is allowed, and the bound holds for it too.

Powers, divisions and differences in the statements about n are those of the natural numbers (division rounds down, 3 - 5 = 0); in all cases used the division is exact and the difference is not cut off.

## Theorems

`Cycles.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `cycle13` | Figure 1, Theorems A and B | an induced cycle of length 82 for n = 13, with the corner condition, whose cells of levels 0 and 1 are the D-ring |
| `cycle14` | Figure 1, Theorems A and B | the same of length 95 for n = 14 |
| `corner_of_outer` | proof of Lemma 9.1 | for n >= 9 the corner condition follows if the cells of levels 0 and 1 are the D-ring |
| `frame_step` | proof of Lemma 9.1 | from an induced cycle C of side n with the corner condition: `frameExt n C` is an induced cycle of side n + 4 with 4n + 8 more cells, again has the corner condition, and its cells of levels 0 and 1 are the D-ring |
| `exists_cycle_one` | Theorem A, lower bound | for n = 1 mod 4, n >= 13, there is an induced cycle of length (n^2-5)/2 whose cells of levels 0 and 1 are the D-ring |
| `exists_cycle_two` | Theorem A, lower bound | for n = 2 mod 4, n >= 14, the same with length n^2/2 - 3 |
| `card_le_a` | definition | every induced cycle on the board of side n has at most a(n) cells |
| `lower_bound` | Theorem A, lower bound for n >= 13 | a(n) >= (n^2-5)/2 for n = 1 mod 4, n >= 13, and a(n) >= n^2/2 - 3 for n = 2 mod 4, n >= 14 |
| `isInducedCycle_iff` | definition | the definition of an induced cycle in terms of Mathlib's cycle graph |

`Loss.lean`

| Lean name | Paper | Meaning |
|---|---|---|
| `local_check` | none (the Lean proof is another one) | the finite check: a cell of a sparse set places no more edge ends on the track than its own points can take |
| `ring_loss` | Lemma 2.1, only that the loss is not negative | a sparse set on the board of side n >= 3 has at most 4(n-2) edges with an end of level 0 or 1, so the loss is not negative |
| `edge_bound_all` | Proposition 2.2 | a sparse set on the board of side n has at most b(n) edges, for every n |
| `edge_bound` | Proposition 2.2, odd n | for odd n this is (n^2-1)/2 |
| `system_bound` | Proposition 2.2 for systems | a system on the board of side n has at most b(n) cells |
| `cycle_bound` | Proposition 2.2 for cycles | an induced cycle with at least four cells on the board of side n has at most b(n) cells |

No theorem has a hypothesis that stands for an unproved step.

## Proof of `ring_loss`

The Lean proof does not use the components of S in the ring. Each edge at the ring has weight 2. An edge from the ring to the inner board puts its weight on its end in the ring, an edge between a border cell and the cell straight behind it puts it on the border cell, and every other edge puts 1 on each end. A cell w of S can place on each point of the track in w the amount 3 - k, where k (1 or 2) is the number of cells of S that contain the point. `local_check` proves, over all patterns of the eight neighbors and all positions with respect to the border, that this is enough. A point in k cells takes k(3 - k) <= 2 in all, so twice the number of edges is at most twice the number of points of the track.

## Not formalized

- The exact formula of Lemma 2.1 for the loss, l(S) = g + sum of h(P). Only l(S) >= 0 is proved.
- The upper bounds a(n) <= (n^2-5)/2 and a(n) <= n^2/2 - 3 of Theorem A; `cycle_bound` gives b(n), which is larger by 2.
- The cases n = 9 and n = 10 of Theorem A.
- The structure theorem (Theorem 4.1), the numbers of cycles (Theorem B, Propositions 10.1 and 10.2), and the bound n^2/2 - 1 for n = 0 mod 4 (Remark 2.3).

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

In a Lake project with these versions copy the two files into a folder `R/jj07` and run from the root of the project

```
lake env lean R/jj07/Cycles.lean
lake env lean R/jj07/Loss.lean
```

With 4 threads the first takes about 1.5 minutes and the second about 2 minutes, the loading of Mathlib included. Each command must end with exit status 0 and without a line that contains `error` or `sorry`. The lines at the end are, for `Cycles.lean`, one line for each of `corner_of_outer`, `cycle13`, `cycle14`, `frame_step`, `exists_cycle_one`, `exists_cycle_two`, `card_le_a`, `lower_bound`, `isInducedCycle_iff` (with the prefix `KingCycles.`), and for `Loss.lean` one line for each of `ring_loss`, `edge_bound_all`, `edge_bound`, `system_bound`, `cycle_bound` (with the prefix `KingLoss.`), each of the form

```
'...' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and for `Loss.lean` also `'KingLoss.local_check' does not depend on any axioms`.

`python gen/gen_cycles.py` prints the two lists of `Cycles.lean`. `python gen/mutate.py <folder>` writes four changed copies into the folder; each of them must fail to compile.
