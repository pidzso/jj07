// Counts the induced cycles of length n^2/2 - j in the king graph of side n (n even), cell by cell.
//
// The cells are decided in the order (0,0), (1,0), ..., (n-1,n-1). The boundary consists of the last n+1 decided cells
// that may still have undecided neighbors. The state holds one symbol for each of them: 0 not in the set, 1 with two
// neighbors, 2 with no neighbor yet, and 3 and 4 for the left and the right end of a path with one neighbor each;
// the paths do not cross, so these symbols are paired like brackets. It also holds the number of missing cells over
// the finished 2x2 blocks (each block holds at most two cells), at most j, and whether a cycle has been closed. After
// that no further cell is allowed, and no open path may be left; so only single cycles are counted.
//
// Without arguments the program counts the five cases of Proposition 10.2 and compares the results with it.
// With the word control the condition "only one cycle" is dropped: all systems are counted. This must fail.
//
// Usage: go -C count_by_cells run . [control]
package main

import (
	"fmt"
	"os"
	"runtime"
	"time"
)

var n, most int // side of the board; greatest number of missing cells
var single = true

const closed = 1 << 60 // flag in a state; bits 3i to 3i+2 hold symbol i, bits 56 to 59 the missing cells

// partner is the position of the other end of the path that ends at position a.
func partner(s *[20]int, a int) int {
	step := 1
	if s[a] == 4 {
		step = -1
	}
	depth := 0
	for i := a; ; i += step {
		if s[i] == s[a] {
			depth++
		} else if s[i] == 7-s[a] {
			depth--
		}
		if depth == 0 {
			return i
		}
	}
}

// next is the state after the cell (x,y), in the set if in is 1; false if no counted set arises in this way.
// The symbols before the step: positions 0..x-1 are the cells (0..x-1, y), position x is (x-1, y-1),
// positions x+1..n are (x..n-1, y-1).
func next(state uint64, x, y, in int) (uint64, bool) {
	var s [20]int
	for i := 0; i <= n; i++ {
		s[i] = int(state >> uint(3*i) & 7)
	}
	missing := int(state >> 56 & 15)
	done := state&closed != 0
	if x&1 == 1 && y&1 == 1 { // the last cell of a 2x2 block
		missing += 2 - in
		for _, i := range []int{x - 1, x, x + 1} {
			if s[i] != 0 {
				missing--
			}
		}
		if missing > most {
			return 0, false
		}
	}
	symbol := 0
	if in == 1 {
		if done {
			return 0, false
		}
		var a []int // the decided neighbors
		for i := x - 1; i <= x+2; i++ {
			if i >= 0 && i <= n && s[i] != 0 && !(x == 0 && i == 0) {
				a = append(a, i)
			}
		}
		// two neighbors that are not neighbors of each other: the second one is (x+1, y-1), the first (x-1, y) or (x-1, y-1)
		if len(a) > 2 || len(a) == 2 && !(a[1] == x+2 && a[0] <= x) {
			return 0, false
		}
		for _, i := range a {
			if s[i] == 1 {
				return 0, false
			}
		}
		farEnd := func(i int) int { // of the path that ends at i; a single cell is its own far end
			if s[i] == 2 {
				return i
			}
			return partner(&s, i)
		}
		switch len(a) {
		case 0:
			symbol = 2
		case 1:
			k := farEnd(a[0])
			s[a[0]] = 1
			if k <= x { // the new cell is the other end, at position x
				s[k], symbol = 3, 4
			} else {
				s[k], symbol = 4, 3
			}
		case 2:
			symbol = 1
			if s[a[0]] > 2 && partner(&s, a[0]) == a[1] {
				s[a[0]], s[a[1]] = 1, 1
				if single {
					done = true
				}
			} else {
				k, l := farEnd(a[0]), farEnd(a[1])
				s[a[0]], s[a[1]] = 1, 1
				s[min(k, l)], s[max(k, l)] = 3, 4
			}
		}
	}
	// the cell (x-1, y-1) leaves the boundary, and at the end of a row also (n-1, y-1)
	if x > 0 && s[x] > 1 || x == n-1 && s[n] > 1 {
		return 0, false
	}
	s[x] = symbol
	if done {
		for i := 0; i <= n; i++ {
			if s[i] > 1 {
				return 0, false
			}
		}
	}
	if x == n-1 { // the positions for the next row
		copy(s[1:n+1], s[0:n])
		s[0] = 0
	}
	t := uint64(missing) << 56
	if done {
		t |= closed
	}
	for i := 0; i <= n; i++ {
		t |= uint64(s[i]) << uint(3*i)
	}
	return t, true
}

func count(side, j int) uint64 {
	n, most = side, j
	now := map[uint64]uint64{0: 1}
	for p := 0; p < n*n; p++ {
		then := make(map[uint64]uint64, len(now))
		for s, c := range now {
			for in := 0; in < 2; in++ {
				if t, ok := next(s, p%n, p/n, in); ok {
					then[t] += c
				}
			}
		}
		now = then
	}
	total := uint64(0)
	for s, c := range now {
		finished := int(s>>56&15) == j && (s&closed != 0 || !single)
		for i := 0; i <= n; i++ {
			finished = finished && s>>uint(3*i)&7 <= 1
		}
		if finished {
			total += c
		}
	}
	return total
}

func main() {
	runtime.GOMAXPROCS(1)
	single = len(os.Args) < 2 || os.Args[1] != "control"
	cases := [][3]int{{8, 2, 532}, {12, 2, 1704}, {16, 2, 2688}, {10, 4, 12936}, {14, 4, 24392}} // Proposition 10.2
	kind := "induced cycles"
	if !single {
		cases = cases[:1]
		kind = "systems"
	}
	pass := true
	for _, c := range cases {
		start := time.Now()
		v := count(c[0], c[1])
		pass = pass && v == uint64(c[2])
		fmt.Printf("n %d length %d: %d %s, Proposition 10.2 has %d (%.1f s)\n",
			c[0], c[0]*c[0]/2-c[1], v, kind, c[2], time.Since(start).Seconds())
	}
	if !pass {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
