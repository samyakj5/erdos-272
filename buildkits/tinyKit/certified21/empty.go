// Check a possible family on [0,20] in the presence of a fixed triple X, no shorter rows,
// and empty total intersection of its triples. Independent of any search generator.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
)

const n = 21

var X int = 132097

func bit(i int) int   { return 1 << i }
func count(m int) int { return bits.OnesCount(uint(m)) }
func low(m int) int   { return bits.TrailingZeros(uint(m)) }
func high(m int) int  { return bits.Len(uint(m)) - 1 }
func pad(m int) int   { return bit(high(m)+1) - bit(low(m)) }
func ap(m int) bool {
	if m == 0 {
		return false
	}
	if count(m) <= 2 {
		return true
	}
	d := low(m&(m-1)) - low(m)
	return count(m^(m<<d)) == 2
}

var rate [21][21][21]int
var ns, attempts, fail int

type pair struct{ a, b, off int }

func rem(u, v int) int {
	for v != 0 {
		u, v = v, u%v
	}
	return u
}
func init() {
	for x := 0; x < n; x++ {
		for y := x + 1; y < n; y++ {
			for z := 0; z < n; z++ {
				if z == x || z == y {
					continue
				}
				g := rem(y-x, abs(x-z))
				var t [6]int
				for d := 1; d <= g; d++ {
					if g%d == 0 {
						q := d
						a := 0
						for i := 2; q > 1; i++ {
							for q%i == 0 {
								q /= i
								a++
							}
						}
						t[a]++
						rate[x][y][z] = max(rate[x][y][z], t[a])
					}
				}
				rate[y][x][z] = rate[x][y][z]
			}
		}
	}
}
func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
func cap(g pair, t []int) int {
	b := n - 2 - count(g.off)
	for _, u := range t {
		if u&(bit(g.a)|bit(g.b)) == 0 {
			d, price := g.off, 0
			for m := u &^ d; m != 0; m &= m - 1 {
				x := low(m)
				v := bit(g.a) | bit(g.b) | bit(x)
				step := rem(abs(g.a-g.b), abs(g.a-x))
				h := 0
				for j := low(v); j <= high(v); j += step {
					h |= bit(j)
				}
				ok := h&d == 0
				for _, q := range t {
					if q&h == q && !ap(q) {
						ok = false
					}
				}
				c := 1
				if ok {
					c = max(1, n-count(h|d))
				}
				price += c
				d |= bit(x)
			}
			b = min(b, price)
		}
	}
	return b
}
func final(t []int, groups []pair, p int, ever bool, off []int) bool {
	// Remove any candidate regular row that would preclude a counterexample.
	var intervals [21][21]int
	var weights [11][10]int
	regs := []int{}
	for d := 1; d <= 10; d++ {
		for i := 0; i+2*d < n && i <= p; i++ {
			m := bit(i) | bit(i+d)
			for j := i + 2*d; j < n; j += d {
				m |= bit(j)
				if j < p {
					continue
				}
				ok := true
				for _, r := range off {
					if m == r {
						ok = false
					}
				}
				for _, x := range t {
					if !ap(m & x) {
						ok = false
					}
				}
				if !ok {
					continue
				}
				regs = append(regs, m)
				if d == 1 {
					intervals[i][j] = 1
				} else {
					weights[d][i%d]++
				}
			}
		}
	}
	fees := make([]int, len(groups))
	for i, g := range groups {
		fees[i] = cap(g, t)
	}
	ans := 0
	for d := 2; d <= 10; d++ {
		w := 0
		for _, q := range weights[d] {
			w = max(w, q)
		}
		ans += w
	}
	// color by mutual disjointness as a second bound
	for k := 0; k < 2; k++ {
		var colors []int
		for j, m := range regs {
			if k == 1 {
				m = regs[len(regs)-1-j]
			}
			if low(m&(m-1))-low(m) == 1 {
				continue
			}
			i := 0
			for i < len(colors) && colors[i]&m != 0 {
				i++
			}
			if i == len(colors) {
				colors = append(colors, m)
			} else {
				colors[i] |= m
			}
		}
		ans = min(ans, len(colors))
	}
	for use := (1 << len(groups)) - 1; use >= 0; use-- {
		cells := intervals
		sum := ans
		for u, g := range groups {
			if use&bit(u) == 0 {
				sum += fees[u]
				continue
			}
			for z, w := range rate[g.a][g.b] {
				if w != 0 && bit(z)&g.off == 0 {
					sum += w
					cells[min(p, g.a, g.b, z)][max(p, g.a, g.b, z)] -= w
				}
			}
		}
		for _, m := range t {
			if count(m) >= 3 && pad(m) == m {
				cells[low(m)][high(m)] += 5000
				sum -= 5000
			}
		}
		var best [21]int
		for i := 0; i <= p; i++ {
			s, r := 0, 0
			for j := p; j < n; j++ {
				r = max(r, best[j])
				s += cells[i][j]
				best[j] = r + s
			}
		}
		z := 0
		for _, w := range best {
			z = max(z, w)
		}
		if sum+z <= 216 {
			return false
		}
	}
	if ever {
		howMany := len(off)
		for _, m := range regs {
			if !final(append(t, m), groups, p, false, off) {
				off = append(off, m)
			}
		}
		if len(off) > howMany {
			return final(t, groups, p, true, off)
		}
	}
	return true
}
func replay(t []int, groups []pair, p int) bool {
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			for c := b + 1; c < n; c++ {
				hub := bit(a) | bit(b) | bit(c)
				poss := func(i int) []int {
					seen := map[int]bool{}
					for _, r := range t {
						if r&hub == hub^bit(i) {
							seen[low(r&^hub)] = true
						}
					}
					v := []int{}
					for x := range seen {
						v = append(v, x)
					}
					return v
				}
				for _, x := range poss(a) {
					for _, y := range poss(b) {
						for _, z := range poss(c) {
							if x == y && x == z {
								continue
							}
							v := y
							if x == y {
								v = z
							}
							alt := []pair{{a, b, 0}, {a, c, bit(b)}, {b, c, bit(a)}, {a, x, bit(b) | bit(c)}, {b, y, bit(a) | bit(c)}, {c, z, bit(a) | bit(b)}, {x, v, hub}}
							if !final(t, alt, p, true, nil) {
								return false
							}
						}
					}
				}
			}
		}
	}
	return true
}
func bound(t []int, groups []pair) {
	l, r := 0, n-1
	for i, x := range t {
		l = max(l, low(x))
		r = min(r, high(x))
		if l > r {
			return
		}
		for _, y := range t[:i] {
			if x&y == 0 {
				return
			}
		}
	}
	ns++
	var allowance [7]int
	for i, g := range groups {
		allowance[i] = cap(g, t)
	}
	// All progressions are filtered against each prescribed triple.
	var intervals [21][21]int
	var steps [21][11]int
	var res [21][11][10]int
	for d := 1; d <= 10; d++ {
		for i := 0; i+2*d < n; i++ {
			m := bit(i) | bit(i+d)
			for j := i + 2*d; j < n; j += d {
				m |= bit(j)
				if j < l || i > r {
					continue
				}
				good := true
				for _, x := range t {
					if !ap(m & x) {
						good = false
						break
					}
				}
				if !good {
					continue
				}
				if d == 1 {
					intervals[i][j] = 1
				} else {
					for p := i; p <= j; p++ {
						res[p][d][i%d]++
						steps[p][d] = max(steps[p][d], res[p][d][i%d])
					}
				}
			}
		}
	}
	for p := l; p <= r; p++ {
		total := 0
		for d := 2; d <= 10; d++ {
			total += steps[p][d]
		}
		for i := range groups {
			total += allowance[i]
		}
		for i := 0; i <= p; i++ {
			for j := p; j < n; j++ {
				total += intervals[i][j]
			}
		}
		if total <= 216 {
			continue
		}
		attempts++
		// For any subset of the groups use the weighted uncovered-position bound.
		// The other groups retain the elementary sharp pair cap.
		for use := (1 << len(groups)) - 1; use >= 0; use-- {
			cells := intervals
			sum := 0
			for d := 2; d <= 10; d++ {
				sum += steps[p][d]
			}
			for u, g := range groups {
				if use&bit(u) == 0 {
					sum += allowance[u]
					continue
				}
				for z, w := range rate[g.a][g.b] {
					if w != 0 && bit(z)&g.off == 0 {
						sum += w
						cells[min(p, g.a, g.b, z)][max(p, g.a, g.b, z)] -= w
					}
				}
			}
			var best [21]int
			for i := 0; i <= p; i++ {
				acc, prev := 0, 0
				for j := p; j < n; j++ {
					prev = max(prev, best[j])
					acc += cells[i][j]
					best[j] = prev + acc
				}
			}
			z := 0
			for _, w := range best {
				z = max(z, w)
			}
			total = min(total, sum+z)
			if total <= 216 {
				break
			}
		}
		if total > 216 && final(t, groups, p, true, nil) && replay(t, groups, p) {
			fail++
			if fail <= 4 {
				fmt.Println("gap", t, p, total)
			}
		}
	}
}
func main() {
	if len(os.Args) > 1 {
		X, _ = strconv.Atoi(os.Args[1])
		if count(X) != 3 {
			panic("bad triple")
		}
	}
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			for c := b + 1; c < n; c++ {
				A, B, C := bit(a), bit(b), bit(c)
				d := A | B | C
				g := []pair{{a, b, 0}, {a, c, B}, {b, c, A}}
				for x := 0; x < n; x++ {
					if bit(x)&d != 0 {
						continue
					}
					if x > c {
						bound([]int{X, d, B | C | bit(x), A | C | bit(x), A | B | bit(x)}, append(g, pair{a, x, B | C}, pair{b, x, A | C}, pair{c, x, A | B}))
					}
					if (B|C|bit(x))&X == 0 {
						continue
					}
					for y := 0; y < n; y++ {
						if bit(y)&d != 0 || (A|C|bit(y))&X == 0 {
							continue
						}
						for z := 0; z < n; z++ {
							if bit(z)&d != 0 || (A|B|bit(z))&X == 0 || x == y && x == z {
								continue
							}
							v := y
							if v == x {
								v = z
							}
							bound([]int{X, B | C | bit(x), A | C | bit(y), A | B | bit(z)}, append(g, pair{a, x, B | C}, pair{b, y, A | C}, pair{c, z, A | B}, pair{x, v, d}))
						}
					}
				}
			}
		}
	}
	fmt.Println("checked", X, ns, attempts, fail)
	if fail > 0 {
		os.Exit(1)
	}
}
