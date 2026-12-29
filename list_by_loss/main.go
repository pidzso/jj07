// Lists all systems U on the board of side n with |U| >= b(n) - budget, by their loss and not by their cells.
//
// Let r be the side of the central square, 1 <= r <= 4, r = n mod 4. By equation (2) of the paper b(n) - |U| is
// the sum of the losses of the concentric boards of sides n, n-4, ..., r+4 and of eta_r - eta >= 0. As every
// cell of U has two neighbors, by Lemma 2.1(i) twice the loss of one board A is the sum of
//
//	2 for every free point of the track of A, and
//	own + 2 - j       for a cell of U of level 0 in A, less 1 if it is a corner cell of A,
//	own + j - 2       for a cell of U of level 1 in A, plus 1 if it is a diagonal cell of A,
//
// where j is the number of neighbors of the cell in U of level 0 or 1 in A, and own the number of its own points.
// The terms of cells are added in groups: the four cells at a corner of A, and elsewhere the pair of cells of levels
// 0 and 1 beside each other. No group is negative: a cell of level 0 has a term >= 0, since j <= 2, and j <= 1
// for a corner cell. A cell of level 1 shares its points only with neighbors, at most two with each. So a diagonal
// cell, with three points, has a term >= 0, and another cell of level 1 has a term < 0 only if j = 1 and it shares both
// its points with this neighbor, the cell of level 0 beside it. Then the term is -1, and the neighbor, which has no
// other neighbor in U of level 0 or 1 in A, has a term of 1. So a partial set
// whose terms so far exceed twice the budget can be given up. A term is known when the rows y-1, y, y+1 around it
// are known.
//
// The rows are chosen one by one; the state is the last two rows and the sum of the terms so far. At the end of every
// listed system the program counts the cells and tests equation (2).
//
// With the word half at the end the terms that belong to the lower half of the board may use only half of the
// budget. This holds for U or for its image in the middle row, so the list and the images of its systems in the
// middle row are together the whole list.
//
// Output file: one system per line, as n decimal numbers, row 0 first; bit x of a number is the cell (x, row).
//
// Usage: go -C list_by_loss run . n budget file [half]     (n <= 20; the path of the file is relative to list_by_loss)
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"time"
)

type pair struct{ x, y int }

type term struct {
	board int    // the number i of the concentric board of side n-4i
	point bool   // the term of a free point, or else of a group of cells
	at    []pair // the point, or the cells of the group
}

var n, budget, r, eta, bound, boards int
var halfRow = -1               // with half: the last row whose terms belong to the lower half
var ring [6][33]uint32         // ring[i][y]: the columns of the cells of levels 0, 1 of board i in row y
var track [6][33][33]bool      // the points of the track of board i
var terms [33][33][]term       // terms[y][x]: known when row y+1 is known up to column x
var rows [33]uint32            // the set chosen so far
var memo [33]map[uint64]uint32 // number of ways to complete a state
var listed = map[int]int{}     // number of listed systems by b(n) - |U|
var wrong int                  // systems for which equation (2) fails
var out *bufio.Writer

func level(x, y int) int { return min(x, y, n-1-x, n-1-y) }

func prepare() {
	r = (n-1)%4 + 1
	eta = []int{0, 0, 1, 4, 8}[r]
	bound = (n*n-r*r)/2 + eta
	boards = (n - r) / 4
	for i := 0; i < boards; i++ {
		low, high := 2*i, n-1-2*i // the cells of level 0 of board i
		for y := low; y <= high; y++ {
			for x := low; x <= high; x++ {
				if level(x, y) <= low+1 {
					ring[i][y] |= 1 << uint(x)
				}
			}
		}
		add := func(y int, t term) {
			last := 0
			for _, c := range t.at {
				last = max(last, c.x+1)
			}
			if t.point {
				last = t.at[0].x
			}
			last = min(last, n-1)
			terms[y][last] = append(terms[y][last], t)
		}
		for x := low + 1; x <= high; x++ {
			for y := low + 1; y <= high; y++ {
				if x == low+1 || x == high || y == low+1 || y == high {
					track[i][x][y] = true
					add(y-1, term{i, true, []pair{{x, y}}})
				}
			}
		}
		for _, x := range []int{low, high - 1} {
			add(low+1, term{i, false, []pair{{x, low}, {x + 1, low}, {x, low + 1}, {x + 1, low + 1}}})
			add(high-1, term{i, false, []pair{{x, high - 1}, {x + 1, high - 1}, {x, high}, {x + 1, high}}})
		}
		for k := low + 2; k <= high-2; k++ {
			add(low+1, term{i, false, []pair{{k, low}, {k, low + 1}}})
			add(high-1, term{i, false, []pair{{k, high}, {k, high - 1}}})
			add(k, term{i, false, []pair{{low, k}, {low + 1, k}}})
			add(k, term{i, false, []pair{{high, k}, {high - 1, k}}})
		}
	}
}

// value is the term t, known from the rows y-1, y, y+1 in three.
func value(t *term, y int, three *[3]uint32) int {
	i := t.board
	in := func(x, yy int) int { // 1 if (x,yy) is in U and has level 0 or 1 in board i
		k := yy - y + 1
		if k < 0 || k > 2 || x < 0 || yy < 0 {
			return 0
		}
		return int(three[k] & ring[i][yy] >> uint(x) & 1)
	}
	cellsAt := func(x, yy int) int { return in(x-1, yy-1) + in(x, yy-1) + in(x-1, yy) + in(x, yy) } // at a point
	if t.point {
		if cellsAt(t.at[0].x, t.at[0].y) == 0 {
			return 2
		}
		return 0
	}
	sum := 0
	for _, c := range t.at {
		if in(c.x, c.y) == 0 {
			continue
		}
		j := -1
		for dx := -1; dx <= 1; dx++ {
			for dy := -1; dy <= 1; dy++ {
				j += in(c.x+dx, c.y+dy)
			}
		}
		own, points := 0, 0
		for px := c.x; px <= c.x+1; px++ {
			for py := c.y; py <= c.y+1; py++ {
				if track[i][px][py] {
					points++
					if cellsAt(px, py) == 1 {
						own++
					}
				}
			}
		}
		if level(c.x, c.y) == 2*i {
			sum += own + 2 - j
			if points == 1 { // a corner cell
				sum--
			}
		} else {
			sum += own + j - 2
			if points == 3 { // a diagonal cell
				sum++
			}
		}
	}
	return sum
}

func bit(m uint32, x int) int {
	if x < 0 || x >= n {
		return 0
	}
	return int(m >> uint(x) & 1)
}

// follow calls f for all rows c that can follow the rows a, b, where b is row y, with the new sum of the terms.
func follow(y int, a, b uint32, sum int, f func(c uint32, sum int)) {
	var missing [33]int
	for x := 0; x < n; x++ {
		if bit(b, x) == 1 {
			missing[x] = 2 - bit(a, x-1) - bit(a, x) - bit(a, x+1) - bit(b, x-1) - bit(b, x+1)
			if missing[x] < 0 {
				return
			}
		}
	}
	three := [3]uint32{a, b, 0}
	var choose func(x int, c uint32, sum int)
	choose = func(x int, c uint32, sum int) {
		if x == n {
			f(c, sum)
			return
		}
		for v := uint32(0); v < 2; v++ {
			if v == 1 && y == n-1 { // no row n
				break
			}
			d := c | v<<uint(x)
			if x > 0 && bit(b, x-1)+bit(b, x)+bit(d, x-1)+bit(d, x) > 2 {
				continue
			}
			if bit(b, x-1) == 1 && bit(d, x-2)+bit(d, x-1)+bit(d, x) != missing[x-1] {
				continue
			}
			if x == n-1 && bit(b, x) == 1 && bit(d, x-1)+bit(d, x) != missing[x] {
				continue
			}
			if bit(d, x-1) == 1 && bit(b, x-2)+bit(b, x-1)+bit(b, x)+bit(d, x-2)+bit(d, x) > 2 {
				continue
			}
			three[2] = d
			new := sum
			for k := range terms[y][x] {
				new += value(&terms[y][x][k], y, &three)
			}
			if new > 2*budget || y <= halfRow && new > budget {
				continue
			}
			choose(x+1, d, new)
		}
	}
	choose(0, 0, sum)
}

// ways is the number of ways to complete the rows a, b, where b is row y.
func ways(y int, a, b uint32, sum int) uint32 {
	if y == n {
		return 1
	}
	key := uint64(a)<<24 | uint64(b)<<4 | uint64(sum)
	if v, ok := memo[y][key]; ok {
		return v
	}
	total := uint64(0)
	follow(y, a, b, sum, func(c uint32, s int) { total += uint64(ways(y+1, b, c, s)) })
	if total >= 1<<32 {
		panic("overflow")
	}
	memo[y][key] = uint32(total)
	return uint32(total)
}

func finish(sum int) {
	size := 0
	for y := 0; y < n; y++ {
		size += bits.OnesCount32(rows[y])
	}
	if size == 0 {
		return
	}
	edges, low := 0, 2*boards // edges with both ends in the central square of side r
	in := func(x, y int) int {
		if x < low || x >= low+r || y >= low+r {
			return 0
		}
		return bit(rows[y], x)
	}
	for y := low; y < low+r; y++ {
		for x := low; x < low+r; x++ {
			if in(x, y) == 1 {
				edges += in(x+1, y) + in(x-1, y+1) + in(x, y+1) + in(x+1, y+1)
			}
		}
	}
	loss := bound - size
	if 2*loss != sum+2*(eta-edges) {
		wrong++
	}
	if loss > budget {
		return // the terms are within the budget, but eta_r - eta is not
	}
	listed[loss]++
	for y := 0; y < n; y++ {
		fmt.Fprint(out, rows[y], " ")
	}
	fmt.Fprintln(out)
}

func list(y int, a, b uint32, sum int) {
	rows[y] = b
	follow(y, a, b, sum, func(c uint32, s int) {
		if y == n-1 {
			finish(s)
		} else if ways(y+1, b, c, s) > 0 {
			list(y+1, b, c, s)
		}
	})
}

func main() {
	runtime.GOMAXPROCS(1)
	n, _ = strconv.Atoi(os.Args[1])
	budget, _ = strconv.Atoi(os.Args[2])
	if n < 5 || n > 20 || budget < 0 || budget > 7 {
		panic("5 <= n <= 20 and 0 <= budget <= 7 are needed")
	}
	if len(os.Args) > 4 && os.Args[4] == "half" {
		halfRow = (n+1)/2 - 2
	}
	start := time.Now()
	prepare()
	for y := range memo {
		memo[y] = map[uint64]uint32{}
	}
	os.MkdirAll(filepath.Dir(os.Args[3]), 0o755)
	file, err := os.Create(os.Args[3])
	if err != nil {
		panic(err)
	}
	out = bufio.NewWriter(file)
	for b := uint32(0); b < 1<<uint(n); b++ {
		if ways(0, 0, b, 0) > 0 {
			list(0, 0, b, 0)
		}
	}
	out.Flush()
	file.Close()
	states := 0
	for y := range memo {
		states += len(memo[y])
	}
	fmt.Println("n", n, "b(n)", bound, "budget", budget, "states", states)
	for loss := budget; loss >= 0; loss-- {
		if listed[loss] > 0 {
			fmt.Println("systems with", bound-loss, "cells:", listed[loss])
		}
	}
	fmt.Println("systems for which equation (2) fails:", wrong)
	fmt.Println("time", time.Since(start).Round(100*time.Millisecond))
}
