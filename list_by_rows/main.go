// Lists all systems on the board of side n with at least `least` cells, row by row.
//
// A system is a non-empty set of cells such that every 2x2 square contains at most two of its cells
// and every cell has exactly two neighbors in the set. After k rows the possible continuations depend
// only on the state: the cells in row k and, for each of them, the number (0, 1 or 2) of its neighbors
// still missing, which must come from row k+1. The program
//  1. finds all states that can be reached from the empty row (one of each pair of mirror images);
//  2. computes for every state and every k the greatest number of cells in the first k rows and in the
//     remaining rows, and drops a state where their sum is below `least`;
//  3. lists the systems, following a state only if the cells so far and the best continuation reach `least`.
//
// Output file: one system per line, as n decimal numbers, row 0 first; bit x of a number is the cell (x, row).
//
// Usage: go -C list_by_rows run . n least file     (n <= 18; the path of the file is relative to list_by_rows)
package main

import (
	"bufio"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"sort"
	"strconv"
	"time"
)

var n int
var full uint64

// A state is  row | one<<n | two<<2n : the cells of the row, those that miss one neighbor, those that miss two.

func cells(s uint64) int { return bits.OnesCount64(s & full) }

// near is the number of cells of the row t in the columns x-1, x, x+1.
func near(t uint64, x int) int { return bits.OnesCount64(t << 1 >> uint(x) & 7) }

// successors appends to out the states of all rows that can follow the state s.
func successors(s uint64, out []uint64) []uint64 {
	row, one, two := s&full, s>>uint(n)&full, s>>uint(2*n)&full
	// satisfied: the cell of the old row in column x, if there is one, gets the neighbors that it misses
	satisfied := func(x int, t uint64) bool {
		return row>>uint(x)&1 == 0 || near(t, x) == int(one>>uint(x)&1+two>>uint(x)&1*2)
	}
	var choose func(x int, t uint64)
	choose = func(x int, t uint64) { // the columns below x of the new row t are decided
		if x >= 2 && !satisfied(x-2, t) {
			return
		}
		if x == n {
			if !satisfied(n-1, t) {
				return
			}
			var a, b uint64
			for y := 0; y < n; y++ {
				if t>>uint(y)&1 == 0 {
					continue
				}
				switch near(row, y) + near(t, y) - 1 { // neighbors so far
				case 0:
					b |= 1 << uint(y)
				case 1:
					a |= 1 << uint(y)
				case 2:
				default:
					return
				}
			}
			out = append(out, t|a<<uint(n)|b<<uint(2*n))
			return
		}
		choose(x+1, t)
		// a new cell in column x: the 2x2 squares in the columns x-1, x and x, x+1
		if x > 0 && row>>uint(x-1)&1+row>>uint(x)&1+t>>uint(x-1)&1 >= 2 {
			return
		}
		if row>>uint(x)&3 == 3 {
			return
		}
		choose(x+1, t|1<<uint(x))
	}
	choose(0, 0)
	return out
}

// mirror is the state reflected left to right.
func mirror(s uint64) uint64 {
	r := func(t uint64) uint64 { return bits.Reverse64(t&full) >> uint(64-n) }
	return r(s) | r(s>>uint(n))<<uint(n) | r(s>>uint(2*n))<<uint(2*n)
}

// The numbered states: number returns the number of s (or of its mirror image) and adds it if it is new.
const tableBits = 24

var states []uint64
var table = make([]uint32, 1<<tableBits)

func number(s uint64) uint32 {
	s = min(s, mirror(s))
	i := s * 0x9E3779B97F4A7C15 >> (64 - tableBits)
	for ; table[i] != 0; i = (i + 1) % (1 << tableBits) {
		if states[table[i]-1] == s {
			return table[i] - 1
		}
	}
	states = append(states, s)
	if len(states) > 3<<(tableBits-2) {
		panic("too many states")
	}
	table[i] = uint32(len(states))
	return uint32(len(states) - 1)
}

// The arcs state -> successor, three bytes for each number, in blocks of 2^16 states.
var blocks [][]byte
var first []uint32 // where the arcs of a state begin in its block

func arcs(i int) []byte {
	b := blocks[i>>16]
	if (i+1)&0xffff == 0 || i+1 == len(states) {
		return b[first[i]:]
	}
	return b[first[i]:first[i+1]]
}
func arc(a []byte, j int) uint32 { return uint32(a[j]) | uint32(a[j+1])<<8 | uint32(a[j+2])<<16 }

const none = 255 // no system goes through the state after this number of rows

func main() {
	runtime.GOMAXPROCS(1)
	debug.SetGCPercent(20)
	n, _ = strconv.Atoi(os.Args[1])
	least, _ := strconv.Atoi(os.Args[2])
	if n < 2 || n > 18 || least < 1 {
		panic("2 <= n <= 18 and least >= 1 are needed")
	}
	full = 1<<uint(n) - 1
	start := time.Now()

	// 1. states and arcs
	number(0)
	var out []uint64
	var block []byte
	count := 0
	for i := 0; i < len(states); i++ {
		first = append(first, uint32(len(block)))
		out = successors(states[i], out[:0])
		for _, t := range out {
			u := number(t)
			block = append(block, byte(u), byte(u>>8), byte(u>>16))
		}
		count += len(out)
		if (i+1)&0xffff == 0 || i+1 == len(states) {
			blocks = append(blocks, append(make([]byte, 0, len(block)), block...))
			block = block[:0]
		}
	}
	fmt.Println("n", n, "states up to reflection", len(states), "arcs", count)

	// 2. rest[k][i]: most cells in the rows after the first k, if the state after k rows is i
	rest := make([][]uint8, n+1)
	for k := n; k >= 0; k-- {
		rest[k] = make([]uint8, len(states))
		for i := range states {
			best := -1
			if k == n {
				if states[i]>>uint(n) == 0 {
					best = 0
				}
			} else {
				a := arcs(i)
				for j := 0; j < len(a); j += 3 {
					u := arc(a, j)
					if r := rest[k+1][u]; r != none {
						best = max(best, int(r)+cells(states[u]))
					}
				}
			}
			if best < 0 {
				rest[k][i] = none
			} else {
				rest[k][i] = uint8(best)
			}
		}
	}
	largest := int(rest[0][0])
	fmt.Println("largest system:", largest, "cells")
	// most[i]: most cells in the first k rows, if the state after k rows is i
	most := make([]uint8, len(states))
	for i := range most {
		most[i] = none
	}
	most[0] = 0
	consistent := true
	for k := 0; ; k++ {
		best := 0
		for i := range states {
			if most[i] == none || rest[k][i] == none {
				rest[k][i] = none
				continue
			}
			sum := int(most[i]) + int(rest[k][i])
			best = max(best, sum)
			if sum < least {
				rest[k][i] = none
			}
		}
		consistent = consistent && best == largest
		if k == n {
			break
		}
		next := make([]uint8, len(states))
		for i := range next {
			next[i] = none
		}
		for i := range states {
			if most[i] == none {
				continue
			}
			a := arcs(i)
			for j := 0; j < len(a); j += 3 {
				u := arc(a, j)
				v := most[i] + uint8(cells(states[u]))
				if next[u] == none || next[u] < v {
					next[u] = v
				}
			}
		}
		most = next
	}
	fmt.Println("the same largest number after each number of rows:", consistent)

	// 3. the list
	os.MkdirAll(filepath.Dir(os.Args[3]), 0o755)
	file, err := os.Create(os.Args[3])
	if err != nil {
		panic(err)
	}
	w := bufio.NewWriter(file)
	rows := make([]uint64, n)
	bySize := map[int]int{}
	var follow func(k int, s uint64, size int)
	follow = func(k int, s uint64, size int) {
		if k == n {
			bySize[size]++
			for _, r := range rows {
				fmt.Fprint(w, r, " ")
			}
			fmt.Fprintln(w)
			return
		}
		for _, t := range successors(s, nil) {
			r := rest[k+1][number(t)]
			if r != none && size+cells(t)+int(r) >= least {
				rows[k] = t & full
				follow(k+1, t, size+cells(t))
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
