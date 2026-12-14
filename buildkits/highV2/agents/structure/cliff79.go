// Integer certificate for the joint through-interval and shortest-avoider test.
package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"sort"
)

const Cap = 500

type Vec [Cap]int

func check(t bool) {
	if !t {
		panic("invalid")
	}
}
func choose3(n int) int { return n * (n - 1) * (n - 2) / 6 }
func m(n int) int       { return max(0, (n+1)*(n+1)/4-3) }
func priceBase(T, h, q int, prime bool) int {
	best := int(1 << 50)
	for w := 0; w <= T; w++ {
		if !prime && w != T {
			continue
		}
		b := q*(m(T)-m(w)) - choose3(T) + choose3(w)
		for i := 3; i <= w && i < h; i++ {
			r := q
			if prime {
				r -= i - 2
			}
			b += r * min(i, w-i+1)
		}
		best = min(best, b)
	}
	check(best >= 0)
	return best
}

type Gate struct{ u, v, cost int }
type Grid []Gate
type Test struct {
	n, h, q, lo, hi, k, mode int
	cfg                      []Grid
	absent                   Vec
	weights                  []Vec
}

var E Vec
var extra [Cap]Vec

func divisorsWidth(g int) int {
	m := g
	hist := [12]int{}
	for m > 1 {
		q := 2
		for ; m%q != 0; q++ {
		}
		m /= q
		hist[0]++
	}
	hist = [12]int{}
	for v := 1; v <= g; v++ {
		if g%v > 0 {
			continue
		}
		x, k := v, 0
		for q := 2; x > 1; q++ {
			for x%q == 0 {
				x /= q
				k++
			}
		}
		hist[k]++
	}
	r := 1
	for _, a := range hist {
		r = max(r, a)
	}
	return r - 1
}
func weighted(g, miss int) int { return min(E[g], extra[g][min(miss, Cap-1)]) }

var omega Vec

func init() {
	for d := 2; d < Cap; d++ {
		if omega[d] == 0 {
			for m := d; m < Cap; m += d {
				omega[m]++
			}
		}
		for m := d; m < Cap; m += d {
			E[m] += omega[d]
		}
	}
	var a Vec
	for g := 1; g < Cap; g++ {
		W := divisorsWidth(g)
		a[g] = W
		for d := 2; d < g; d++ {
			if g%d == 0 {
				a[g] -= a[d]
			}
		}
		a[g] = max(0, a[g])
		for d := 2; d <= g; d++ {
			if g%d == 0 && a[d] > 0 {
				for s := 0; s < Cap; s++ {
					extra[g][s] += a[d] * ((s + 2*d - 2) / d)
				}
			}
		}
	}
	for m := 1; m < Cap; m++ {
		E[m] = 2 * max(0, E[m]-1)
	}
}

// For a nonempty collection of short rows, count the available long rows
// subject to a common pivot r, expressed in grid coordinates around c.
type Position struct{ r, price int }

func pivotCost(T, h, q, L, R, r int, prime bool) int {
	S := min(T, L+R+1)
	best := int(1 << 50)
	for w := 3; w <= T; w++ {
		if !prime && w != T {
			continue
		}
		if prime && w > S {
			continue
		}
		base := q * (m(T) - m(w))
		if prime {
			base += choose3(w) - choose3(T)
		}
		for i := 3; i <= w; i++ {
			avail := 0
			if i >= h {
				avail = max(0, min(i, S-i+1, L+r+1, R-r+1))
			}
			fee := q
			if prime {
				fee -= i - 2
			}
			base += max(0, min(i, w-i+1)-avail) * fee
		}
		best = min(best, base)
	}
	return best
}
func (z *Test) grid(d int) Grid {
	n, h, q, L, R := z.n, z.h, z.q, z.hi/d, (z.n-1-z.lo)/d
	T := (n-1)/d + 1
	prime := false
	for _, p := range []int{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} {
		if p == d {
			prime = true
		}
	}
	full := priceBase(T, h, q, prime)
	V := Grid{{0, 0, full}}
	var pivots []Position
	first := -min(L, h-2)
	if z.mode > 0 {
		first = (z.mode + d - 1) / d
	}
	for r := first; r <= min(R, h-2); r++ {
		pivots = append(pivots, Position{r, pivotCost(T, h, q, L, R, r, prime)})
	}
	for a := 0; a <= L && a < h-1; a++ {
		for b := 0; b <= R && b < h-1; b++ {
			if a+b == 0 {
				continue
			}
			u, v := 0, 0
			A, B := a, b
			if a > 0 {
				u = a * d
			} else {
				A = h
			}
			if b > 0 {
				v = n + b*d
			} else {
				B = h
			}
			value := full
			for _, p := range pivots {
				cost := p.price
				for i := z.k; i <= T && i < h; i++ {
					l, r := max(0, i-1-L, p.r), min(i-1, R, i-1+p.r)
					excluded := max(0, min(B-1, r)-max(l, i-A)+1)
					sh := min(max(0, r-l+1-excluded), min(i, T-i+1))
					fee := q
					if prime {
						fee -= i - 2
					}
					cost -= fee * sh
				}
				value = min(value, max(0, cost))
			}
			if value < full {
				V = append(V, Gate{u, v, value})
			}
		}
	}
	return V
}

type Context struct {
	n, h, q, s, k, mode int
	absent              []Vec
	tests               map[[3]int]*Test
}

func next(mode int) int {
	for _, v := range []int{1, 4, 8, 12, 16, 24, 500} {
		if mode < v {
			return v
		}
	}
	panic(mode)
}
func bound(n, h, p int) int {
	if p == 0 {
		return (n - 1) / 2
	}
	return n - h - p
}
func setup(n, h, q, s, mode int) *Context {
	check(n >= 70 && n <= 79 && h >= 11 && h <= 61 && s == (n-1)/2-1 && s <= q && q <= 4000)
	y := &Context{n: n, h: h, q: q, s: s, mode: mode, absent: make([]Vec, n), tests: map[[3]int]*Test{}}
	for c := range y.absent {
		for j := 0; j < Cap; j++ {
			y.absent[c][j] = -1
		}
		for p := 0; p < n; p++ {
			if mode == 0 && p != c {
				continue
			}
			if mode > 0 && (p < c+mode || p >= c+next(mode) || p > n-h) {
				continue
			}
			total := (p + 1) * (n - p)
			for i := 1; i < h; i++ {
				l, r := max(0, p-i+1), min(p, n-i)
				total -= r - l + 1 - max(0, min(r, c)-max(l, c-i+1)+1)
			}
			for x := 0; x < n; x++ {
				if x == c {
					continue
				}
				j := c - x
				if x > c {
					j = n + x - c
				}
				other := total - (min(p, c, x)+1)*(n-max(p, c, x))
				y.absent[c][j] = max(y.absent[c][j], other)
			}
		}
	}
	return y
}
func (y *Context) data(lo, hi, q int) *Test {
	key := [3]int{lo, hi, q}
	if z := y.tests[key]; z != nil {
		return z
	}
	z := &Test{k: y.k, n: y.n, h: y.h, q: q, lo: lo, hi: hi, mode: y.mode}
	for d := 2; 2*d < z.n; d++ {
		z.cfg = append(z.cfg, z.grid(d))
	}
	for j := 0; j < Cap; j++ {
		t := -1
		for c := lo; c <= hi; c++ {
			t = max(t, y.absent[c][j])
		}
		z.absent[j] = t
	}
	if lo == hi {
		z.cfg = append(z.cfg, Grid{{0, 0, 0}})
	}
	z.weights = make([]Vec, len(z.cfg))
	y.tests[key] = z
	return z
}

var capThree, feeTwo int
var markFees [Cap][Cap]int

func init() {
	for x := 1; x < Cap; x++ {
		for g := 1; g < Cap; g++ {
			markFees[x][g] = markFees[x][g-1]
			if g <= x {
				for d := 1; d <= g; d++ {
					if g%(2*d) == 0 {
						markFees[x][g] += 2
					}
					if g%(3*d) == 0 {
						markFees[x][g] += 2
					}
				}
			}
		}
	}
}

var feesCache = map[[4]int]int{}

func extFees(n, c, l, r int) int {
	key := [4]int{n, c, l, r}
	if v, ok := feesCache[key]; ok {
		return v
	}
	wing := func(stop, near, far int) int {
		sum := 0
		for x := near + 1; x <= stop; x++ {
			if x%2 != 0 {
				continue
			}
			if x <= far {
				sum++
			}
			for z := 2; z <= near && 2*z <= x; z += 2 {
				if x%z == 0 && x-z <= near {
					sum++
				}
			}
		}
		return sum
	}
	ans := wing(c, l, r) + wing(n-1-c, r, l)
	feesCache[key] = ans
	return ans
}

var missCache = map[[5]int]int{}

func unpriced(n, U, V, p, z int) int {
	// c=0, J=[U,V], pivot p with U>0.
	key := [5]int{n, U, V, p, z}
	if v, ok := missCache[key]; ok {
		return v
	}
	extra := [4]int{}
	for b := p + 1; b <= V; b++ {
		// For a fully missing prefix of the column b, maximize its profit.
		// Weight of an uncovered edge (a,b) is 1+[2|b] for 2a<b,
		// a−1−[2|a] for 2a=b, and 0 for 2a>b.
		last := min(p-1, U-1+z/(V+1-b))
		if last < U {
			continue
		}
		cnt := max(0, min(last, (b-1)/2)-U+1)
		val := cnt * (2 - b%2)
		for t := 0; t <= 3; t++ {
			top := max(0, val-t*cnt)
			if b%2 == 0 && U <= b/2 && b/2 <= last {
				top = max(top, val+b/2-2+b/2%2-t*(cnt+1))
			}
			extra[t] += top
		}
	}
	v := V/4 - (U-1)/2
	// Midpoint possible for even d, U<=d<=V/2.
	f := max(0, v) + min(extra[0], z+extra[1], 2*z+extra[2], 3*z+extra[3])
	missCache[key] = f
	return f
}
func (z *Test) mandatory(D, W, left, pivot int) int {
	if left < -z.n {
		return 0
	}
	n, h, c := z.n, z.h, z.lo
	R := h * (2*n - 3 - h) / 2
	l, r := left+pivot+1, W-left-pivot
	V := W - 1 - left
	A := m(n) - D
	total := l*r - A
	if l < 1 || r < 1 || total < 0 || pivot > 0 && r < h {
		return R + 1
	}
	if left < 0 {
		t := min(l, h-1)
		debt := t*(h-1) - t*(t-1)/2
		if total < debt {
			return R + 1
		}
		forced := t + h - 2
		if l >= h && (l-h+2)*(r-h+2) > total {
			forced = debt
		}
		edges := total - forced
		if edges < 0 {
			return R + 1
		}
		o := n - W - 1
		s := o * (2*n - 3 - o) / 2
		return max(0, R-(R+feeTwo+capThree+s+unpriced(n, -left, V, pivot, edges))/2)
	}
	debt := 0
	if pivot == 0 {
		debt = 1
		if l >= 2 {
			debt++
		}
		if r >= 2 {
			debt++
		}
	} else {
		t := min(pivot, h-1)
		debt = t*(h-1) - t*(t-1)/2
		if pivot == 1 {
			debt++
		}
	}
	if total < debt {
		return R + 1
	}
	maxU := 0
	if pivot > 0 {
		maxU = min(r-1, (total-debt)/(left+1))
	}
	best := R + 1
	for u := 0; u <= maxU; u++ {
		o := n - W + u
		edge := total - debt - (left+1)*u
		fee := extFees(n, c, left, V-u)
		limit := min(o*(2*n-3-o)/2, (o*(n-2)+fee+capThree)/2)
		if z.k >= 5 {
			exc := markFees[c][c] - markFees[c][left] + markFees[n-1-c][n-1-c] - markFees[n-1-c][V-u]
			limit = min(limit, (o*(n-2)+exc+n-2+capThree)/3)
		}
		charge := R - limit - edge
		if pivot > 0 && n-V-1 < h && l >= h && (l-h+2)*(r-h+2) > total {
			// Use the right side only, leaving c at the exterior.
			e := n - V - 1
			extra := e * (2*n - 3 - e) / 2
			label := unpriced(n, 1, V, pivot, edge)
			charge = max(charge, R-(R+feeTwo+capThree+extra+label)/2)
		}
		best = min(best, charge)
	}
	return max(0, best)
}

var queries, iter, cm int

type Candidate struct{ price, j int }
type Prices []Candidate

func (p Prices) Len() int      { return len(p) }
func (p Prices) Swap(i, j int) { p[i], p[j] = p[j], p[i] }
func (p Prices) Less(i, j int) bool {
	return p[i].price < p[j].price || p[i].price == p[j].price && p[i].j < p[j].j
}
func (z *Test) solve(D, need, steps, W int, left, pivot int) int {
	n, h, q := z.n, z.h, z.q
	mn := z.mandatory(D, W, left, pivot)
	if mn > cm {
		return need
	}
	if mn > 0 {
		base := mn * q
		for _, V := range z.cfg {
			low := V[0].cost
			for _, ch := range V {
				low = min(low, ch.cost)
			}
			base += low
		}
		if base >= need {
			return need
		}
	}
	A := m(n) - D
	var P Vec
	X := make(Prices, 0, 2*n)
	// Every ordinary interval contains a common pivot p within mode.
	wall := 0
	if A > 0 {
		z0 := (W+1)*(W+1) - 4*A
		delta := int(math.Sqrt(float64(z0)))
		check(delta*delta <= z0 && z0 < (delta+1)*(delta+1))
		wall = (W + 2 - delta) / 2
	}
	for j, a := range z.absent {
		if a < 0 {
			continue
		}
		g := j % n
		check(g > 0)
		if A > a {
			p := 4 * (A - a)
			root := int(math.Sqrt(float64(p-1))) + 1
			check(root*root >= p && (root-1)*(root-1) < p)
			w := max(0, g+root-3-E[g])
			t := min(h, w)
			P[j] = q * t * (2*w - t + 1) / (2 * h)
		}
		span := g
		if z.mode > 0 {
			p := next(z.mode) - 1
			if j < n {
				span += p
			} else {
				span = max(span, p)
			}
		}
		u := wall - span
		if u > 0 {
			v := W + 1 - span - u
			deficit := (W+1)*(W+1)/4 - A
			if u*v > deficit {
				d := 4 * (u*v - deficit)
				root := int(math.Sqrt(float64(d-1))) + 1
				check((root-1)*(root-1) < d && d <= root*root)
				lack := u + v - root
				if deficit <= u*(v-u) {
					lack = deficit / u
				}
				w := max(0, W-2-lack-weighted(g, n-W+lack))
				t := min(h, w)
				P[j] = max(P[j], q*t*(2*w-t+1)/(2*h))
			}
		}
		if left >= -n {
			l, r := left, W-1-left
			// left and right counts of grid steps about c in J
			a, b := l+1, r-pivot+1
			if j < n {
				a -= g
			} else {
				b -= max(g-pivot, 0)
			}
			if a > b {
				a, b = b, a
			}
			miss := (l+1+pivot)*(r-pivot+1) - A
			if a > 0 && a*b > miss {
				z0 := 4 * (a*b - miss)
				root := int(math.Sqrt(float64(z0-1))) + 1
				check((root-1)*(root-1) < z0 && z0 <= root*root)
				lack := a + b - root
				if miss <= a*(b-a) {
					lack = miss / a
				}
				w := max(0, W-2-lack-weighted(g, n-W+lack))
				t := min(h, w)
				P[j] = max(P[j], q*t*(2*w-t+1)/(2*h))
			}
		}
		if left >= 0 {
			l, r := left, W-1-left
			size := 0
			if j < n && g <= l || j > n && g <= pivot {
				size = l + 1 + pivot
			}
			if j > n && g <= r && pivot == 0 {
				size = max(size, 1+r)
			}
			if size > 0 {
				w := max(0, size-2-weighted(g, n-size))
				t := min(h, w)
				P[j] = max(P[j], q*t*(2*w-t+1)/(2*h))
			}
		}
		X = append(X, Candidate{0, j})
	}
	check(len(X) >= n-1)
	if left >= -n {
		for j, a := range P {
			if a > 0 {
				w := 0
				for {
					t := min(h, w)
					if q*t*(2*w-t+1)/(2*h) >= a {
						break
					}
					w++
				}
				P[j] = q * w
			}
		}
	}
	if cm < 1<<30 {
		for i, a := range X {
			X[i].price = P[a.j]
		}
		sort.Sort(X)
		sum := 0
		for _, a := range X[:h] {
			sum += a.price
		}
		if left >= -n {
			sum -= q * h * (h - 1) / 2
		}
		if sum > q*cm {
			return need
		}
	}
	best := 0
	var chosen [Cap]Gate
	var fees Vec
	for d, F := range z.weights {
		for j, v := range F {
			fees[j] += v
		}
		check(F[0] == 0)
		_ = d
	}
	queries++
	for t := 0; t < steps; t++ {
		iter++
		total := 0
		for d, V := range z.cfg {
			fee := &z.weights[d]
			value := V[0].cost
			ch := V[0]
			for _, c := range V[1:] {
				a := c.cost + fee[c.u] + fee[c.v]
				if a < value {
					value = a
					ch = c
				}
			}
			if z.lo == z.hi && d == len(z.cfg)-1 && left >= -n {
				c := z.lo
				l, r := left, W-1-left
				slack := (l+1+pivot)*(r-pivot+1) - A
				var minright Vec
				for j := 1; j < n-c; j++ {
					y := j + n
					if j > 1 && fee[minright[j-1]] <= fee[y] {
						y = minright[j-1]
					}
					minright[j] = y
				}
				value = 1 << 40
				for i := 1; i <= c+1; i++ {
					if l < 0 {
						value = 0
						ch = Gate{}
						break
					}
					right := pivot + slack/min(i, l+1)
					if right < 1 {
						continue
					}
					y, x := 0, 0
					if right < r+1 {
						y = minright[right]
					}
					if i <= c {
						x = i
					}
					v := fee[x] + fee[y]
					if v < value {
						value = v
						ch = Gate{x, y, 0}
					}
				}
			}
			total += value
			chosen[d] = ch
		}
		for i, a := range X {
			X[i].price = P[a.j] - fees[a.j]
		}
		sort.Sort(X)
		var use [Cap]bool
		if left >= -n {
			var paid, free [Cap]Candidate
			pp, ff := 0, 0
			for _, a := range X {
				if P[a.j] > 0 {
					paid[pp] = a
					pp++
				} else {
					free[ff] = a
					ff++
				}
			}
			b, mm := 1<<60, 0
			cost := 0
			for j := 0; j < min(h, ff); j++ {
				cost += free[j].price
			}
			for m := 0; m <= min(pp, h); m++ {
				if m > 0 {
					cost += paid[m-1].price - q*(m-1)
					if h-m < ff {
						cost -= free[h-m].price
					}
				}
				if h-m <= ff && cost < b {
					b = cost
					mm = m
				}
			}
			total += b
			for i, a := range paid[:mm] {
				X[i] = a
				use[a.j] = true
			}
			for i, a := range free[:h-mm] {
				X[mm+i] = a
				use[a.j] = true
			}
			copy(X[h:], paid[mm:pp])
			copy(X[h+pp-mm:], free[h-mm:ff])
		} else {
			for _, a := range X[:h] {
				total += a.price
				use[a.j] = true
			}
		}
		if total >= need {
			return total
		}
		best = max(best, total)
		G := 0
		for d, ch := range chosen[:len(z.cfg)] {
			for _, i := range []int{ch.u, ch.v} {
				if i != 0 && !use[i] {
					G++
				}
			}
			f := &z.weights[d]
			for _, a := range X[:h] {
				i := a.j
				if f[i] > 0 && i != ch.u && i != ch.v {
					G++
				}
			}
		}
		if G == 0 {
			return best
		}
		delta := min(n*q, max(1, 5*(need-total)/(4*G)))
		for d, ch := range chosen[:len(z.cfg)] {
			f := &z.weights[d]
			for _, i := range []int{ch.u, ch.v} {
				if i != 0 && !use[i] {
					f[i] += delta
					fees[i] += delta
				}
			}
			for _, a := range X[:h] {
				i := a.j
				if f[i] > 0 && i != ch.u && i != ch.v {
					w := min(delta, f[i])
					f[i] -= w
					fees[i] -= w
				}
			}
		}
	}
	return best
}

var failed int

func (y *Context) verify(lo, hi, d, D, W, a, b int) bool {
	check(0 <= lo && lo <= hi && hi <= bound(y.n, y.h, y.mode))
	if y.mode == 0 && (hi+1)*(y.n-hi)-1 < m(y.n)-D {
		return true
	}
	a0, b0 := a, b
	q, s := y.q, y.s
	if a*s > b*q {
		a, b = b, a
		q, s = s, q
	}
	steps := 14
	if hi-lo < 10 {
		steps = 30
	}
	if lo == hi {
		steps = 100
	}
	cost := y.data(lo, hi, q).solve(D, a, steps, W, -2*y.n, 0)
	if cost >= a {
		return true
	}
	if lo < hi {
		mid := (lo + hi) / 2
		return y.verify(lo, mid, d, D, W, a0, b0) && y.verify(mid+1, hi, d, D, W, a0, b0)
	}
	alt := y.data(lo, hi, s).solve(D, b, steps, W, -2*y.n, 0)
	if alt >= b {
		return true
	}
	A := m(y.n) - D
	if A > 0 {
		done := true
	options:
		for p := y.mode; p < next(y.mode) && p+lo < y.n; p++ {
			for left := lo + W - y.n; left <= lo; left++ {
				l := left + p + 1
				if min(l, W+1-l) < 1 || l*(W+1-l) < A {
					continue
				}
				if y.data(lo, hi, q).solve(D, a, 60, W, left, p) >= a {
					continue
				}
				if y.data(lo, hi, s).solve(D, b, 60, W, left, p) >= b {
					continue
				}
				done = false
				break options
			}
		}
		if done {
			return true
		}
	}
	fmt.Println("fail", y.n, y.h, d, D, "center", lo, "rate", q, "need", a/q, "cost", cost/q, "gap", (a-cost+q-1)/q, "mode", y.mode, "k", y.k, "W", W, "K3", capThree)
	return false
}
func main() {
	in := bufio.NewReader(os.Stdin)
	var y *Context
	var n, h, q, s, lo, hi, a, b, d, D, k, mode int
	var name string
	var W int
	tests, total := 0, 0
	for {
		_, e := fmt.Fscan(in, &name)
		if e != nil {
			check(e.Error() == "EOF" && y == nil)
			break
		}
		switch name {
		case "start":
			check(y == nil)
			_, e = fmt.Fscan(in, &n, &h, &q, &s, &lo, &hi, &k, &mode)
			check(e == nil)
			check(mode >= 0 && mode < 25)
			y = setup(n, h, q, s, mode)
			check(3 <= k && k <= h)
			y.k = k
			tests = 0
		case "box":
			check(y != nil)
			_, e = fmt.Fscan(in, &d, &D, &W, &a, &b, &cm, &capThree, &feeTwo)
			check(e == nil && lo <= d && d <= D && D <= hi)
			tests++
			if !y.verify(0, bound(n, h, mode), d, D, W, a, b) {
				failed++
			}
		case "end":
			check(y != nil)
			fmt.Println("board", n, h, "boxes", tests, "rules", len(y.tests), "failures", failed)
			total += tests
			y = nil
		default:
			panic("unexpected input")
		}
	}
	fmt.Println("boxes", total, "queries", queries, "iterations", iter, "failures", failed)
	if failed != 0 {
		os.Exit(1)
	}
	fmt.Println("Passed")
}
