// Independent comparisons inserted by replay.py into an isolated pressure.go copy.
// Integer checks use the first bound of lg:tariff, the two contact directions
// by inclusion-exclusion, and the uncompressed sum over first-hit ranks.
package main

import "sort"

var nContexts, nSystems, nGates, nTerminal int
var directE Vec

func init() {
	for g := 1; g < Cap; g++ {
		pairs := 0
		for r := 1; r <= g; r++ {
			if g%r != 0 {
				continue
			}
			z := g / r
			for p := 2; p <= z; p++ {
				if z%p == 0 {
					pairs++
					for z%p == 0 {
						z /= p
					}
				}
			}
		}
		directE[g] = 2 * max(0, pairs-1)
	}
}

// Count intervals on either side of c by direct endpoint enumeration.
// Every short interval strictly on that side is deleted from every pivot it covers.
func auditSetup(y *Context) {
	nContexts++
	n, h := y.n, y.h
	for c, row := range y.absent {
		var miss Vec
		for l := 0; l < n; l++ {
			for r := l; r < n && r-l+1 < h; r++ {
				if r < c || c < l {
					miss[l]++
					miss[r+1]--
				}
			}
		}
		var remain Vec
		for p := 0; p < n; p++ {
			if p > 0 {
				miss[p] += miss[p-1]
			}
			remain[p] = (n-p)*(p+1) - miss[p]
		}
		var expected Vec
		for j := range expected {
			expected[j] = -1
		}
		for x := 0; x < n; x++ {
			if x == c {
				continue
			}
			j := c - x
			if x > c {
				j = x - c + n
			}
			a, b := min(c, x), max(c, x)
			for p := 0; p < n; p++ {
				expected[j] = max(expected[j], remain[p]-(n-max(b, p))*(min(a, p)+1))
			}
		}
		check(row == expected)
	}
}
func bounded(x int) int {
	ans := 0
	for i := 3; i <= x; i++ {
		ans += min(i, x-i+1)
	}
	return ans
}
func auditSystem(y *Context, z *Test) {
	nSystems++
	var abs Vec
	for j := range abs {
		abs[j] = -1
		for c := z.lo; c <= z.hi; c++ {
			abs[j] = max(abs[j], y.absent[c][j])
		}
	}
	check(abs == z.absent)
	n, h, q := z.n, z.h, z.q
	check(len(z.cfg) == (n-1)/2-1)
	for i, list := range z.cfg {
		d := i + 2
		b := (n + d - 1) / d
		check(q >= b-2)
		prime := d <= 31
		for t := 2; t*t <= d; t++ {
			if d%t == 0 {
				prime = false
			}
		}
		fee := func(i int) int {
			if prime {
				return q - i + 2
			}
			return q
		}
		mb := bounded(b)
		top := 1 << 50
		w0 := b
		if prime {
			w0 = 0
		}
		for w := w0; w <= b; w++ {
			base := q * (mb - bounded(w))
			if prime {
				base -= choose3(b) - choose3(w)
			}
			for j := 3; j < h && j <= w; j++ {
				base += fee(j) * min(j, w-j+1)
			}
			top = min(top, base)
		}
		cfg := map[[2]int]int{}
		for _, g := range list {
			cfg[[2]int{g.u, g.v}] = g.cost
		}
		check(len(cfg) == len(list))
		check(list[0] == Gate{0, 0, top})
		delete(cfg, [2]int{0, 0})
		L, R := z.hi/d, (n-z.lo-1)/d
		for a := 0; a <= min(L, h-2); a++ {
			for b1 := 0; b1 <= min(R, h-2); b1++ {
				if a == 0 && b1 == 0 {
					continue
				}
				val := top
				for j := 3; j <= min(h-1, b); j++ {
					// Use left extent as the variable. True contact means left>=a or right>=b1.
					lo, hi := max(0, j-1-R), min(j-1, L)
					count := 0
					if a > 0 {
						count += max(0, hi-max(a, lo)+1)
					}
					if b1 > 0 {
						count += max(0, min(j-1-b1, hi)-lo+1)
					}
					if a > 0 && b1 > 0 {
						count -= max(0, min(j-1-b1, hi)-max(a, lo)+1)
					}
					val -= fee(j) * min(j, b-j+1, count)
				}
				id := [2]int{a * d, 0}
				if b1 > 0 {
					id[1] = n + b1*d
				}
				if val < top {
					price, ok := cfg[id]
					check(ok && price == max(0, val))
					delete(cfg, id)
				}
			}
		}
		check(len(cfg) == 0)
		nGates += len(list)
	}
}
func auditTerminal(z *Test, D, need, total int) {
	nTerminal++
	n, h, q := z.n, z.h, z.q
	got := 0
	var scores Vec
	for i, row := range z.cfg {
		lambda := z.weights[i]
		check(lambda[0] == 0)
		for j, b := range lambda {
			check(b >= 0)
			scores[j] -= b
		}
		val := 1 << 50
		for _, g := range row {
			val = min(val, g.cost+lambda[g.u]+lambda[g.v])
		}
		got += val
	}
	board := bounded(n) - D
	candidates := make([]int, 0, 2*n)
	for j, a := range z.absent {
		if a < 0 {
			continue
		}
		H := board - a
		if H > 0 {
			lo, hi := 0, n+1
			for lo < hi {
				mid := (lo + hi) / 2
				if mid*mid < 4*H {
					lo = mid + 1
				} else {
					hi = mid
				}
			}
			g := j % n
			W := g + lo - 3 - directE[g]
			credit := 0
			for earlier := 0; earlier < h; earlier++ {
				credit += max(0, W-earlier)
			}
			scores[j] += q * credit / h
		}
		candidates = append(candidates, scores[j])
	}
	sort.Ints(candidates)
	for _, x := range candidates[:h] {
		got += x
	}
	check(got == total && got >= need)
}
