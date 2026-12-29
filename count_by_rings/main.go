// Counts the induced cycles of length n^2/2 - j in the king graph of side n (n even), from the center outward.
//
// The board of side n = 2k is cut into k x k blocks of 2x2 cells; each block holds at most two cells of an induced
// cycle. For a set S on the board of side 2k let J(S) be the number of cells that S misses against two per block, plus
// half the number of neighbors that its cells miss against two per cell. For an induced cycle J is the number j above.
// So J(S) = 2k^2 minus the number of edges of S. By Lemma 2.1 of the paper a ring of blocks that is added touches at most
// 8k+8 edges, so J does not fall. Hence the part of the cycle on every smaller concentric board of side 2k-4, 2k-8, ...
// is a union of paths with J at most j, and sets with a greater J are dropped. The program stops if J ever falls.
//
// The program starts from the board of side 0 (k even) or 2 (k odd) and adds one ring of blocks after the other. The next
// ring depends only on the interface of the set: J, and for every cell of level 0 whether it is in the set, how many
// neighbors it has, and which ends belong to the same path. Interfaces are kept up to the symmetries of the square, each
// with the number of its sets.
//
// Without arguments the program counts the five cases of Proposition 10.2 and compares the results with it.
// With the word control the condition "only one cycle" is dropped: all systems are counted. This must fail.
//
// Usage: go -C count_by_rings run . [control]
package main

import (
	"fmt"
	"os"
	"runtime"
	"time"
)

var most int // the greatest J
var single = true

type cell struct{ x, y int }

// border lists the cells of level 0 on a board of side m in cyclic order, starting at (0,0) along y = 0.
func border(m int) []cell {
	var b []cell
	for i := 0; i < m-1; i++ {
		b = append(b, cell{i, 0})
	}
	for i := 0; i < m-1; i++ {
		b = append(b, cell{m - 1, i})
	}
	for i := m - 1; i > 0; i-- {
		b = append(b, cell{i, m - 1})
	}
	for i := m - 1; i > 0; i-- {
		b = append(b, cell{0, i})
	}
	return b
}

// An interface is a word: first the digit J, then for the cells of border(2k) one letter each: '.' not in the set, '2'
// with two neighbors, '0' with none, and 'a', 'b', ... with one, where equal letters mark the two ends of one path.

// rename gives the paths the letters a, b, ... in the order in which they occur.
func rename(w []byte) {
	name := map[byte]byte{}
	for i := 1; i < len(w); i++ {
		if w[i] >= 'a' {
			if _, ok := name[w[i]]; !ok {
				name[w[i]] = 'a' + byte(len(name))
			}
			w[i] = name[w[i]]
		}
	}
}

// canonical is the least of the eight images of an interface.
func canonical(w string) string {
	m := len(w) - 1
	best := w
	for turn := 0; turn < 4 && m > 0; turn++ {
		for flip := 0; flip < 2; flip++ {
			v := []byte(w)
			for i := 0; i < m; i++ {
				from := i
				if flip == 1 {
					from = (m - i) % m
				}
				v[1+i] = w[1+(from+turn*m/4)%m]
			}
			rename(v)
			best = min(best, string(v))
		}
	}
	return best
}

// board holds the cells that matter when a ring of blocks is added around the board of side 2k: the cells of the new
// ring, and the cells of level 0 of the old board.
type board struct {
	cells     []cell
	neighbors [][]int // without the pairs of old cells, whose edges are counted in the interface
	blocks    [][4]int
	decided   [][]int // the cells all of whose neighbors are decided with this block, but not before
	old, rim  []int   // the cells of level 0 of the old board and of the new board, in the order of border
	isRim     []bool
}

func newBoard(k int) *board {
	b := &board{}
	index := map[cell]int{}
	var step []int // the block to which a cell belongs, -1 for an old cell
	add := func(c cell, s int) int {
		index[c] = len(b.cells)
		b.cells = append(b.cells, c)
		step = append(step, s)
		return index[c]
	}
	for s, c := range border(k + 2) {
		b.blocks = append(b.blocks, [4]int{add(cell{2 * c.x, 2 * c.y}, s), add(cell{2*c.x + 1, 2 * c.y}, s),
			add(cell{2 * c.x, 2*c.y + 1}, s), add(cell{2*c.x + 1, 2*c.y + 1}, s)})
	}
	for _, c := range border(2 * k) {
		b.old = append(b.old, add(cell{c.x + 2, c.y + 2}, -1))
	}
	b.isRim = make([]bool, len(b.cells))
	for _, c := range border(2*k + 4) {
		b.rim = append(b.rim, index[c])
		b.isRim[index[c]] = true
	}
	b.neighbors = make([][]int, len(b.cells))
	b.decided = make([][]int, len(b.blocks))
	for i, c := range b.cells {
		last := step[i]
		for dx := -1; dx <= 1; dx++ {
			for dy := -1; dy <= 1; dy++ {
				j, ok := index[cell{c.x + dx, c.y + dy}]
				if ok && j != i && (step[i] >= 0 || step[j] >= 0) {
					b.neighbors[i] = append(b.neighbors[i], j)
					last = max(last, step[j])
				}
			}
		}
		b.decided[last] = append(b.decided[last], i)
	}
	return b
}

// extend finds all ways to add a ring to a set with the interface w. It calls found with the new interface; closed is true
// if the result has no path, that is, if it is one single cycle (with control: a system).
func (b *board) extend(w string, found func(w string, closed bool)) {
	in := make([]bool, len(b.cells))
	degree := make([]int, len(b.cells))
	mate := map[int]int{} // the two ends of the paths of the old set
	open := map[byte]int{}
	twice := 2 * int(w[0]-'0') // twice the number of missing cells
	for i, c := range b.old {
		letter := w[1+i]
		in[c] = letter != '.'
		switch {
		case letter == '2':
			degree[c] = 2
		case letter == '0':
			twice -= 2
		case letter >= 'a':
			degree[c] = 1
			twice--
			if d, ok := open[letter]; ok {
				mate[c], mate[d] = d, c
			}
			open[letter] = c
		}
	}
	var chosen []int
	put := func(c int) bool { // the cell c goes in, unless a cell gets three neighbors or two neighbors that are neighbors
		var a []int
		for _, d := range b.neighbors[c] {
			if in[d] {
				if len(a) == 2 || degree[d] == 2 {
					return false
				}
				a = append(a, d)
			}
		}
		if len(a) == 2 {
			p, q := b.cells[a[0]], b.cells[a[1]]
			if max(p.x-q.x, q.x-p.x, p.y-q.y, q.y-p.y) <= 1 {
				return false
			}
		}
		in[c] = true
		degree[c] = len(a)
		for _, d := range a {
			degree[d]++
		}
		chosen = append(chosen, c)
		return true
	}
	take := func(c int) {
		in[c] = false
		degree[c] = 0
		for _, d := range b.neighbors[c] {
			if in[d] {
				degree[d]--
			}
		}
		chosen = chosen[:len(chosen)-1]
	}
	var decide func(s, twice, missing int)
	decide = func(s, twice, missing int) { // the blocks before s are decided; missing: neighbors missed by decided cells
		if s == len(b.blocks) {
			if twice+missing < 2*int(w[0]-'0') {
				panic("J falls")
			}
			b.finish(in, degree, mate, chosen, (twice+missing)/2, found)
			return
		}
		goOn := func(twice int) {
			m := missing
			for _, c := range b.decided[s] {
				if in[c] && degree[c] < 2 {
					if !b.isRim[c] {
						return
					}
					m += 2 - degree[c]
				}
			}
			if twice+m <= 2*most {
				decide(s+1, twice, m)
			}
		}
		goOn(twice + 4)
		for i, c := range b.blocks[s] {
			if put(c) {
				goOn(twice + 2)
				for _, d := range b.blocks[s][i+1:] {
					if put(d) {
						goOn(twice)
						take(d)
					}
				}
				take(c)
			}
		}
	}
	decide(0, twice, 0)
}

// finish determines the paths of the new set. A set with a cycle is dropped unless it is one single cycle.
func (b *board) finish(in []bool, degree []int, mate map[int]int, chosen []int, j int, found func(string, bool)) {
	start := append([]int{}, chosen...)
	for _, c := range b.old {
		if _, end := mate[c]; end {
			start = append(start, c)
		} else if in[c] {
			for _, d := range b.neighbors[c] {
				if in[d] {
					start = append(start, c)
					break
				}
			}
		}
	}
	component := map[int]int{}
	components, cycles := 0, 0
	for _, c := range start {
		if component[c] != 0 {
			continue
		}
		components++
		component[c] = components
		stack := []int{c}
		cyclic := true
		for len(stack) > 0 {
			d := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			cyclic = cyclic && degree[d] == 2
			visit := func(e int) {
				if component[e] == 0 {
					component[e] = components
					stack = append(stack, e)
				}
			}
			for _, e := range b.neighbors[d] {
				if in[e] {
					visit(e)
				}
			}
			if e, ok := mate[d]; ok {
				visit(e)
			}
		}
		if cyclic {
			cycles++
		}
	}
	if single && cycles > 0 && components > 1 {
		return
	}
	w := []byte{'0' + byte(j)}
	for _, c := range b.rim {
		switch {
		case !in[c]:
			w = append(w, '.')
		case degree[c] == 2:
			w = append(w, '2')
		case degree[c] == 0:
			w = append(w, '0')
		default:
			w = append(w, 'a'+byte(component[c]))
		}
	}
	rename(w)
	found(string(w), cycles == components)
}

// count returns the numbers of induced cycles of length n^2/2 - j for n = 2k, k = ..., last-2, last.
func count(last, j int) map[int]uint64 {
	most = j
	sets := map[string]uint64{"0": 1} // the board of side 0
	k := 0
	if last%2 == 1 { // the board of side 2: no cell (J = 2), one cell (J = 2), two cells (J = 1)
		k = 1
		sets = map[string]uint64{"2....": 1, canonical("20..."): 4, canonical("1aa.."): 4, canonical("1a.a."): 2}
	}
	result := map[int]uint64{}
	for ; k < last; k += 2 {
		b := newBoard(k)
		next := map[string]uint64{}
		for w, c := range sets {
			if int(w[0]-'0') > most {
				continue
			}
			b.extend(w, func(v string, closed bool) {
				if closed && int(v[0]-'0') == j {
					result[k+2] += c
				}
				if !closed || !single {
					next[canonical(v)] += c
				}
			})
		}
		sets = next
	}
	return result
}

func main() {
	runtime.GOMAXPROCS(1)
	single = len(os.Args) < 2 || os.Args[1] != "control"
	kind := "induced cycles"
	type family struct{ last, j int }
	families := []family{{8, 2}, {7, 4}}
	paper := map[int]uint64{8: 532, 12: 1704, 16: 2688, 10: 12936, 14: 24392} // Proposition 10.2
	if !single {
		kind = "systems"
		families = []family{{4, 2}}
	}
	pass := true
	for _, f := range families {
		start := time.Now()
		result := count(f.last, f.j)
		for n := 8; n <= 2*f.last; n += 2 {
			if n/2%2 == f.last%2 {
				v := result[n/2]
				pass = pass && v == paper[n]
				fmt.Printf("n %d length %d: %d %s, Proposition 10.2 has %d\n", n, n*n/2-f.j, v, kind, paper[n])
			}
		}
		fmt.Printf("time %.1f s\n", time.Since(start).Seconds())
	}
	if !pass {
		fmt.Println("FAIL")
		os.Exit(1)
	}
	fmt.Println("PASS")
}
