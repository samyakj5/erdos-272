package main

import (
	"fmt"
	"os"
	"strconv"
	"time"
)

var view, deep, focus int
var counters [10]int
var rem [X][X]int
var results []pending
var active [4 * X]bool

type pending struct{ n, h, c, p, L, R, t, umin, umax, d int }

var feeCap int
var selected *cover

func trial(g *Figure, ret bool) bool {
	// During a preliminary enlargement only the actual through extent
	// is forced. Compute the exception allowance once free is set.
	g.exc = g.costE()
	feeCap = stepBase
	return branch(g, ret, lo, 4*m-4, 4*n*n, true)
}
func branch(g *Figure, ret bool, floor, top, limit int, root bool) bool {
	counters[0]++
	x := star(g.w)
	K := max(sep, g.k)

	total := -1
	for u := floor; u <= top; u++ {
		t := edgeMax[u]
		need := g.a - ind(u <= 2*m-1) + 1 - u
		if need+sep > g.r || 2*need+sep > x+g.exc+t-K {
			continue
		}
		d := min(H-need, x+exFull+t-K-2*need)
		if d >= sep {
			total = max(total, min(d, limit))
		}
	}
	if total < sep {
		return true
	}
	counters[1]++

	initRecords()
	var a Prices
	for loop := 0; loop < 100; loop++ {
		counters[2]++
		a.make(g, total-sep, total)
		top = min(top, a.cap())
		if top < floor {
			return true
		}
		normal := floor >= a.maxV+3
		bound := a.T(a.stroke, normal)
		e, o := a.root(g, normal, false)
		ec, oc := a.root(g, normal, true)
		var out, clean graph
		for x := 0; x < n; x++ {
			out[x] = a.stroke[x]
			if g.I&bit(x) != 0 {
				out[x] &^= g.I
			}
			clean[x] = out[x] &^ reg[x]
		}
		outside, erased := a.T(out, normal), a.T(clean, normal)
		var state line
		high, low, ceiling := -1, 4*n, -1
		for u := top; u >= floor; u-- {
			t := min(bound, edgeMax[u])
			q := ind(a.pair != 0 && u <= 2*m-1)
			need := g.a - q + 1 - u
			if need+sep > g.r || 2*need+sep > x+g.exc+min(t, outside)-K || 2*need > x+g.exc+min(t, erased)-g.k {
				continue
			}
			d := min(H-need, x+exFull+t-K-2*need, min(e+t, o)/2-need, min(ec+t, oc)-2*need)
			if d < sep {
				continue
			}
			t = min(t, a.Tlimit(u, normal))
			if 2*need+sep > x+g.exc+min(t, outside)-K || 2*need > x+g.exc+min(t, erased)-g.k {
				continue
			}
			d = min(d, total, x+exFull+t-K-2*need, min(e+t, o)/2-need, min(ec+t, oc)-2*need)
			if d < sep {
				continue
			}
			state[u] = d + 1
			high = max(high, u)
			low = min(low, u)
			ceiling = max(ceiling, d)
		}
		if high < 0 {
			return true
		}
		if ceiling >= total && high == top && low == floor {
			if ret {
				for i := range state {
					state[i]--
				}
				counters[6]++
				low = a.joint(g, low, high, &state)
				a.gap(g, low, high, &state)
				if !root && low <= high {
					a.covers(g, low, high, total, &state, normal)
					maxi := -1
					for u := low; u <= high; u++ {
						maxi = max(maxi, state[u])
					}
					if maxi >= total && state[low] >= sep && state[high] >= sep {
						a.barriers(g, low, high, total, &state)
					}
				}
				for low <= high && state[low] < 0 {
					low++
				}
				if low > high {
					return true
				}
				for high >= low && state[high] < 0 {
					high--
				}
				ceiling = -1
				for i := low; i <= high; i++ {
					ceiling = max(ceiling, state[i])
				}
				if ceiling < total || high < top || low > floor {
					total = min(ceiling, total)
					top = high
					floor = low
					continue
				}
				if root {
					prev := sep
					defer func() { sep = prev; feeCap = stepBase }()
					for i := prev; i <= total; i++ {
						sep = i
						feeCap = i
						if !branch(g, true, low, high, total, false) {
							return false
						}
					}
					return true
				}
				if selected == nil && g.checked {
					for j := range g.covers {
						y := &g.covers[j]
						if y.fee > sep || y.ord+sep > total {
							continue
						}
						counters[7]++
						setLimit(y)
						ok := branch(g, true, low, high, total, false)
						selected = nil
						if !ok {
							return false
						}
					}
					return true
				}
				z := pending{n, h, c, p, g.L, g.R, g.t, low, high, total}
				results = append(results, z)
				if view >= 2 || focus > 0 {
					if selected != nil {
						fmt.Println("witness", selected.S, selected.fee, selected.ord, len(g.covers))
					}
					fmt.Println("open", z, "base", g.a, "A", g.score, "step", stepBase, sep, "T", bound, "marks", e, o, ec, oc, "K", g.k, "w", g.w)
				}
			}
			return false
		}
		total = min(ceiling, total)
		top = high
		floor = low
	}
	panic("number of passes")
}
func single() {
	begin := len(results)
	// First use the through extent alone, then the extent of all intervals.
	for l := 0; l <= c; l++ {
		for t := max(p, l+2); t < n; t++ {
			r := N
			if p == c {
				r = t
			}
			g := figure(l, r, t)
			g.free = r > t
			if trial(&g, !g.free) {
				continue
			}
			if g.free {
				counters[3]++
				for k := t; k <= r; k++ {
					if k > t && k-c < h {
						continue
					}
					f := figure(l, k, t)
					trial(&f, true)
				}
			}
		}
	}
	// No ordinary through c. The full family of positive intervals dominates the empty union.
	g := figure(c+1, N, -1)
	g.free = true
	if !trial(&g, false) {
		f := figure(0, -1, -1)
		trial(&f, true)
		for a := c + 1; a <= p; a++ {
			for b := max(p, a+h-1); b < n; b++ {
				f := figure(a, b, -1)
				trial(&f, true)
			}
		}
	}
	if len(results) > begin {
		rem[c][p] = len(results) - begin
		counters[5]++
	}
}
func test(z string) {
	var n0, h0, c0, p0 int
	k, _ := fmt.Sscanf(z, "%d:%d:%d:%d", &n0, &h0, &c0, &p0)
	if n0 < 22 || n0 > 51 || h0 < 4 || h0 > n0/2+1 || k != 2 && k != 4 {
		panic("use n:h or n:h:c:p")
	}
	start := time.Now()
	geometry(n0)
	base(n0, h0)
	counters = [10]int{}
	results = nil
	for cc := 0; cc < n; cc++ {
		if k == 4 && cc != c0 {
			continue
		}
		for pp := cc; pp < n; pp++ {
			if k == 4 && pp != p0 {
				continue
			}
			activated(cc, pp)
			old := len(results)
			single()
			if view > 0 && len(results) > old {
				fmt.Println("location", cc, pp, len(results)-old, results[old], time.Since(start))
			}
		}
	}
	fmt.Println("cove", z, counters[:8], "unresolved", len(results), time.Since(start))
}
func main() {
	view, _ = strconv.Atoi(os.Getenv("V"))
	focus, _ = strconv.Atoi(os.Getenv("DETAIL"))

	for _, z := range os.Args[1:] {
		test(z)
	}
}
