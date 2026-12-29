// Lists all systems on the board of side n with at least `least` cells, cell by cell.
//
// A system is a non-empty set of cells in which every cell has exactly two neighbors in the set, and these
// two are not neighbors of each other. The cells are decided in the order (0,0), (1,0), ..., (n-1,n-1).
// The state is, for each of the last n+1 decided cells, 0 if it is not in the set and 1+m if it is in the
// set and still misses m neighbors.
//
//	Pass 1: most[p] is the greatest number of cells of a partial set among the first p cells of the board.
//	        By the half turn of the board the last p cells hold at most most[p] cells of a system.
//	Pass 2: the states whose cells so far, together with this bound for the undecided cells, reach `least`;
//	        then backwards the exact best completion of each of them; then the list.
//
// Output file: one system per line, as n decimal numbers, row 0 first; bit x of a number is the cell (x, row).
//
// Usage: go -C list_by_cells run . n least file     (the path of the file is relative to list_by_cells)
package main

import (
	"bufio"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"time"
)

var n int

// slot(s, i) is the entry of the state s for the cell decided i+1 steps ago; two bits each.
func slot(s uint64, i int) int { return int(s >> uint(2*i) & 3) }

// next is the state after cell number p, in the set if in is 1; false if no system arises in this way.
func next(s uint64, p, in int) (uint64, bool) {
	x := p % n
	// the decided neighbors: left (slot 0), above right (n-2), above (n-1), above left (n); "above" is the row before
	left, right, above, corner := 0, 0, slot(s, n-1), 0
	if x > 0 {
		left, corner = slot(s, 0), slot(s, n)
	}
	if x < n-1 {
		right = slot(s, n-2)
	}
	missing := 2
	if in == 1 {
		if left > 0 && (above > 0 || corner > 0) || above > 0 && (corner > 0 || right > 0) {
			return 0, false // three pairwise neighbors
		}
		for _, q := range [4][2]int{{left, 0}, {right, n - 2}, {above, n - 1}, {corner, n}} {
			if q[0] == 0 {
				continue
			}
			if q[0] == 1 || missing == 0 {
				return 0, false // a cell with three neighbors
			}
			s -= 1 << uint(2*q[1])
			missing--
		}
	}
	// the cell in slot n leaves the state; all its neighbors are decided now
	if slot(s, n) > 1 {
		return 0, false
	}
	s = s << 2 & (1<<uint(2*(n+1)) - 1)
	if in == 1 {
		s |= uint64(missing + 1)
	}
	return s, true
}

func complete(s uint64) bool {
	for i := 0; i <= n; i++ {
		if slot(s, i) > 1 {
			return false
		}
	}
	return true
}

func main() {
	runtime.GOMAXPROCS(1)
	n, _ = strconv.Atoi(os.Args[1])
	least, _ := strconv.Atoi(os.Args[2])
	if n < 2 || n > 30 || least < 1 {
		panic("2 <= n <= 30 and least >= 1 are needed")
	}
	start := time.Now()
	all := n * n

	// pass 1
	most := make([]int, all+1)
	now := map[uint64]int16{0: 0}
	for p := 0; p < all; p++ {
		then := make(map[uint64]int16, len(now))
		for s, c := range now {
			for in := 0; in < 2; in++ {
				if t, ok := next(s, p, in); ok {
					d := c + int16(in)
					if old, seen := then[t]; !seen || d > old {
						then[t] = d
						most[p+1] = max(most[p+1], int(d))
					}
				}
			}
		}
		now = then
	}

	// pass 2, forwards: layer[p] holds the states after p cells with the most cells so far
	layer := make([]map[uint64]int16, all+1)
	layer[0] = map[uint64]int16{0: 0}
	total := 0
	for p := 0; p < all; p++ {
		layer[p+1] = map[uint64]int16{}
		for s, c := range layer[p] {
			for in := 0; in < 2; in++ {
				if t, ok := next(s, p, in); ok && int(c)+in+most[all-p-1] >= least {
					if old, seen := layer[p+1][t]; !seen || c+int16(in) > old {
						layer[p+1][t] = c + int16(in)
					}
				}
			}
		}
		total += len(layer[p+1])
	}
	// backwards: rest[p][s] is the greatest number of cells of a completion
	rest := make([]map[uint64]int16, all+1)
	rest[all] = map[uint64]int16{}
	for s := range layer[all] {
		if complete(s) {
			rest[all][s] = 0
		}
	}
	for p := all - 1; p >= 0; p-- {
		rest[p] = map[uint64]int16{}
		for s := range layer[p] {
			best := int16(-1)
			for in := 0; in < 2; in++ {
				if t, ok := next(s, p, in); ok {
					if c, seen := rest[p+1][t]; seen {
						best = max(best, c+int16(in))
					}
				}
			}
			if best >= 0 {
				rest[p][s] = best
			}
		}
		layer[p+1] = nil
	}
	fmt.Println("n", n, "states of pass 2:", total)
	fmt.Println("largest system:", rest[0][0], "cells")

	// the list
	os.MkdirAll(filepath.Dir(os.Args[3]), 0o755)
	file, err := os.Create(os.Args[3])
	if err != nil {
		panic(err)
	}
	w := bufio.NewWriter(file)
	rows := make([]uint32, n)
	bySize := map[int]int{}
	var follow func(p int, s uint64, size int)
	follow = func(p int, s uint64, size int) {
		if p == all {
			bySize[size]++
			for _, r := range rows {
				fmt.Fprint(w, r, " ")
			}
			fmt.Fprintln(w)
			return
		}
		for in := 0; in < 2; in++ {
			t, ok := next(s, p, in)
			if !ok {
				continue
			}
			if c, seen := rest[p+1][t]; seen && size+in+int(c) >= least {
				bit := uint32(in) << uint(p%n)
				rows[p/n] |= bit
				follow(p+1, t, size+in)
				rows[p/n] &^= bit
			}
		}
	}
	follow(0, 0, 0)
	w.Flush()
	file.Close()
	var sizes []int
	for size := range bySize {
		sizes = append(sizes, size)
	}
	sort.Ints(sizes)
	for _, size := range sizes {
		fmt.Println("systems with", size, "cells:", bySize[size])
	}
	fmt.Println("time", time.Since(start).Round(100*time.Millisecond))
}
