# Supplementary programs for "The longest induced cycles of the king graph on square boards"

This folder belongs to the paper `jj07.tex`, `jj07.pdf`. Let a(n) be the greatest length of an induced cycle in the king graph of side n, and b(n) = (n^2-1)/2 for odd n, b(n) = n^2/2 - 1 for n = 2 mod 4, b(n) = n^2/2 for n = 0 mod 4. The paper proves that a(n) = (n^2-5)/2 for n = 1 mod 4, n >= 9, and a(n) = n^2/2 - 3 for n = 2 mod 4, n >= 10 (Theorem A); that for n >= 13 and n >= 14 in these classes there are exactly 552 and 576 longest cycles, 69 and 72 up to symmetry, none of them with a non-trivial symmetry, and that up to symmetry they coincide with a frame F_n outside the concentric board of side 9 or 10, while this fails for n = 9 and n = 10 (Theorem B). Both follow from a structure theorem for systems, that is, unions of pairwise non-adjacent induced cycles of length at least 4 (Theorem 4.1), which is proved by induction from n-4 to n with the loss of a ring (Lemma 2.1). The induction step is proved by hand. The starts n = 13, 14 and the statements on n = 9, 10 are complete lists made by computer (Proposition 10.1); so are the numbers of cycles one cell shorter than the longest (Proposition 10.2), as exact counts. The programs here make these lists and counts, test every listed system from its cells alone, and check the structure theorem for n = 17, 18, the frame, the formula for the loss, and the sets shown in the figures.

Requirements: Python 3 (the runs below used 3.14.11; standard library only) and Go 1.27 (1.27.5; standard library only). Run every command from this folder. Every program computes in one thread (the Go compiler and runtime may use more). The programs that make lists write them to the folder `lists`, which they create; the lists are not part of this folder. A command passes if its output has the expected text. The programs in `checks` and the two counting programs end with `PASS` (exit status 0) or `FAIL` (exit status 1; `go run` adds the line `exit status 1`). The commands marked "control" must end with `FAIL`.

## Lists of systems (Proposition 10.1, Theorem 4.1)

Each command writes all systems with at least b(n)-2 cells on the board of side n to a file (the last command only up to the reflection in the middle row) and prints their number by size.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 10.1(b), n = 9 | list, row by row | `go -C list_by_rows run . 9 38 ../lists/rows_9.txt` | `systems with 38 cells: 3452`, 39: 160, 40: 7 | 2 s |
| Proposition 10.1(b), n = 10 | the same | `go -C list_by_rows run . 10 47 ../lists/rows_10.txt` | `systems with 47 cells: 3808`, 48: 81 | 1 s |
| Proposition 10.1(a), n = 13 | the same | `go -C list_by_rows run . 13 82 ../lists/rows_13.txt` | `systems with 82 cells: 8718`, 83: 244, 84: 7 | 6 s |
| Proposition 10.1(a), n = 14 | the same | `go -C list_by_rows run . 14 95 ../lists/rows_14.txt` | `systems with 95 cells: 6204`, 96: 81 | 8 s |
| Section 10, Verification, n = 17 | the same | `go -C list_by_rows run . 17 142 ../lists/rows_17.txt` | `systems with 142 cells: 14236`, 143: 328, 144: 7 | 3 min |
| Section 10, Verification, n = 18 | the same | `go -C list_by_rows run . 18 159 ../lists/rows_18.txt` | `systems with 159 cells: 8392`, 160: 81 | 6 min |
| Proposition 10.1(a), n = 13 | list, cell by cell | `go -C list_by_cells run . 13 82 ../lists/cells_13.txt` | as above for n = 13 | 7 s |
| Proposition 10.1(a), n = 14 | the same | `go -C list_by_cells run . 14 95 ../lists/cells_14.txt` | as above for n = 14 | 27 s |
| Proposition 10.1(b), n = 9 | list by the loss, with equation (2) tested for every system | `go -C list_by_loss run . 9 2 ../lists/loss_9.txt` | as above for n = 9, and `systems for which equation (2) fails: 0` | 2 s |
| Proposition 10.1(b), n = 10 | the same | `go -C list_by_loss run . 10 2 ../lists/loss_10.txt` | as above for n = 10, `fails: 0` | 2 s |
| Proposition 10.1(a), n = 13 | the same | `go -C list_by_loss run . 13 2 ../lists/loss_13.txt` | as above for n = 13, `fails: 0` | 12 s |
| Proposition 10.1(a), n = 14 | the same | `go -C list_by_loss run . 14 2 ../lists/loss_14.txt` | as above for n = 14, `fails: 0` | 48 s |
| Section 10, Verification, n = 17 | the same; only systems with at most half of the loss in the lower half of the board, which are all systems up to the reflection in the middle row | `go -C list_by_loss run . 17 2 ../lists/loss_17.txt half` | `systems with 142 cells: 10205`, 143: 328, 144: 7, `fails: 0` | 9 min |

`list_by_rows`, `list_by_cells` and `list_by_loss` have no search code in common, only lines that write the lists. They differ in method: `list_by_rows` computes for every state of a row the greatest number of cells before and after it; `list_by_cells` decides one cell after the other and gives up a partial set when a bound for the number of cells in the undecided part shows that it stays too small; `list_by_loss` does not count cells, but adds up the losses of all rings as sums of local terms, by Lemma 2.1, and gives up a partial set when its loss exceeds 2.

## Theorems A and B: test of the lists

`check_lists.py` reads a list and tests from the cells alone that the sets are different systems and satisfy equation (2), and that the list is closed under the eight symmetries. It determines the components, the longest single cycles, their classes under the symmetries, and those that contain an image of the D-ring. For n >= 13 it also tests that the systems in which every component has a cell of level 0 or 1 are single cycles with b(n)-2 cells whose cells of levels 0 and 1 are an image of the D-ring, and that they are the images of the cycles in the folder `cycles`, carried to side n by Lemma 9.1. All numbers are compared with those of the paper. In the output, five numbers in brackets are the length, the number, the number of classes, the number with a non-trivial symmetry, and the number with an image of the D-ring.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem A for n = 9; Theorem B(c); Proposition 10.1(b) | the list for n = 9; two programs give the same list | `python checks/check_lists.py 9 lists/rows_9.txt --same lists/loss_9.txt` | `(38, 1260, 166, 68, 216)`, `the same systems: True`, `PASS` | 6 s |
| Theorem A for n = 10; Theorem B(c); Proposition 10.1(b) | the same for n = 10 | `python checks/check_lists.py 10 lists/rows_10.txt --same lists/loss_10.txt` | `(47, 640, 80, 0, 208)`, `the same systems: True`, `PASS` | 10 s |
| Proposition 10.1(a); Theorems A, B and 4.1 for n = 13 | the list for n = 13; two programs give the same list | `python checks/check_lists.py 13 lists/rows_13.txt --same lists/cells_13.txt` | `systems in the list: 8969`, `{82: 8718, 83: 244, 84: 7}`, `(82, 552, 69, 0, 552)`, `PASS` | 18 s |
| Section 10, Verification | the third program gives the same list | `python checks/check_lists.py 13 lists/rows_13.txt --same lists/loss_13.txt` | `the same systems: True`, `PASS` | 18 s |
| Proposition 10.1(a); Theorems A, B and 4.1 for n = 14 | the list for n = 14; two programs give the same list | `python checks/check_lists.py 14 lists/rows_14.txt --same lists/cells_14.txt` | `systems in the list: 6285`, `{95: 6204, 96: 81}`, `(95, 576, 72, 0, 576)`, `PASS` | 16 s |
| Section 10, Verification | the third program gives the same list | `python checks/check_lists.py 14 lists/rows_14.txt --same lists/loss_14.txt` | `the same systems: True`, `PASS` | 12 s |
| Section 10, Verification; Theorem 4.1 for n = 17 | the list for n = 17; the list by the loss and its images in the middle row are the same systems | `python checks/check_lists.py 17 lists/rows_17.txt --half lists/loss_17.txt` | `{142: 14236, 143: 328, 144: 7}`, `(142, 552, 69, 0, 552)`, `the same systems: True`, `PASS` | 50 s |
| Section 10, Verification; Theorem 4.1 for n = 18 | the list for n = 18 | `python checks/check_lists.py 18 lists/rows_18.txt` | `{159: 8392, 160: 81}`, `(159, 576, 72, 0, 576)`, `PASS` | 25 s |
| control: a changed system | one cell is taken out of the first system | `python checks/check_lists.py 13 lists/rows_13.txt --change` | `not systems: 1, but the paper has 0`, `FAIL` | 11 s |
| control: a missing system | the last system is left out | `python checks/check_lists.py 13 lists/rows_13.txt --drop` | `closed under the eight symmetries: False`, `FAIL` | 9 s |
| control: two different lists | the list by the loss for n = 17 without its images | `python checks/check_lists.py 17 lists/rows_17.txt --same lists/loss_17.txt` | `systems in the other list 10540, the same systems: False`, `FAIL` | 42 s |

## Theorem B(a): the frame, and Lemma 9.1

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Theorem B(a), Lemma 9.1; Section 1.1: F_n is the reflected set D_n of Beluhov | the 69 and 72 cycles are induced cycles with the D-ring and have 552 and 576 images; carried by Lemma 9.1 to n = 17, 21, ..., 33 and 18, 22, ..., 34 they are different induced cycles with b(n)-2 cells, the map of the lemma leads back, and they equal F_n outside the central square | `python checks/check_frame.py 34` | for every n `69` or `72` cycles and `True` three times, `PASS` | 2 s |
| control: a wrong frame | D_n is not reflected | `python checks/check_frame.py 34 control` | `D_n, not reflected, is F_n: False`, 0 cycles equal to it, `FAIL` | 2 s |

## Lemma 2.1 and Proposition 2.2: the loss of a ring

Both statements are proved by hand; this is a test of the formulas.

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Lemma 2.1, equations (1) and (2), Proposition 2.2 | all sparse sets on the boards of sides 4 (7641 sets) and 5 (858825 sets), 9000 random ones for sides 6 to 14; the greatest number of edges in a square of side 1, 2, 3, 4 | `python checks/check_ring_formula.py` | at most 0, 1, 4, 8 edges; five lines `cases against ...: 0`; `PASS` | 2 min |
| control: a wrong formula | equation (1) without the loose end cells | `python checks/check_ring_formula.py control` | `cases against equation (1): 9836`, `FAIL` | 1 s |

## Proposition 10.2: cycles one cell shorter

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Proposition 10.2 | exact count, cell by cell | `go -C count_by_cells run .` | 532, 1704, 2688 for n = 8, 12, 16; 12936, 24392 for n = 10, 14; `PASS` | 20 s |
| Section 10, Verification | exact count from the center outward, ring by ring | `go -C count_by_rings run .` | the same numbers, `PASS` | 4 min |
| control: all systems are counted, not only single cycles | n = 8, cell by cell | `go -C count_by_cells run . control` | `n 8 length 30: 1038 systems`, `FAIL` | 2 s |
| control: the same | n = 8, ring by ring | `go -C count_by_rings run . control` | `n 8 length 30: 1038 systems`, `FAIL` | 14 s |

The two programs have no search code in common.

## Figures 1 to 4

| Statement | What is checked | Command | Expected output | Run time |
|---|---|---|---|---|
| Figures 1 to 4 and their captions | the ten sets in `cycles/figures.txt` are the sets drawn in `jj07.tex`; each is one induced cycle with the number of cells of its caption; the dark cells of Figure 1 are F_n; the strands, the labels, and the moves of Figures 2 and 4, which lead to systems with 82, 45 and 47 cells | `python checks/check_figures.py` | ten lines in which every test is `True`, `PASS` | 1 s |
| control: a changed set | one cell is taken out of the first set | `python checks/check_figures.py control` | `one induced cycle: False`, `FAIL` | 1 s |

## Folders and files

`jj07.tex` and `jj07.pdf`: the paper. `list_by_rows/`, `list_by_cells/`, `list_by_loss/`, `count_by_cells/`, `count_by_rings/`: the Go programs (`main.go`, `go.mod`). `checks/`: the four Python programs above and `kingboard.py`, the module that they import. `cycles/n13.txt` and `cycles/n14.txt`: the 69 and 72 longest induced cycles for n = 13 and n = 14 up to symmetry, each in the position in which its cells of levels 0 and 1 are the D-ring. `cycles/figures.txt`: the sets shown in the ten panels of the figures. In these files a set is drawn as a board, with `#` for a cell of the set and the row y = n-1 first, after a title line.

## Lean formalization

The folder `lean` holds two Lean 4 files (Lean 4.36.0 with Mathlib) that prove part of the results: `Cycles.lean` the two explicit cycles for n = 13 and 14, the step from side n to side n+4 in the proof of Lemma 9.1, and the lower bound of Theorem A for all n >= 13; `Loss.lean` that the loss of a ring is not negative (part of Lemma 2.1), Proposition 2.2, and the deduction of Theorem A for n >= 13 from the structure theorem (Theorem 4.1), whose statement is a named hypothesis there and is not proved. The structure theorem itself, the cases n = 9 and n = 10 of Theorem A, and Theorem B are not formalized. `lean/README.md` lists the theorems with the statements of the paper, the definitions, and how to compile the files.

## Exact arithmetic

All programs count with exact integers. Floating point is used only for the printed run times and for the random choice of sets in `check_ring_formula.py`.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
