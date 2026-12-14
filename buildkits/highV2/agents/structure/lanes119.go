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
	cfg                []Grid
	absent             Vec
	weights            []Vec
}

var E Vec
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
	first:= -min(L,h-2)
    if z.mode>0 {first=(z.mode+d-1)/d}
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
	absent        []Vec
	tests         map[[3]int]*Test
}

func next(mode int)int{
    for _,v:=range []int{1,4,8,12,16,24,500}{if mode<v{return v}}
    panic(mode)
}
func bound(n,h,p int)int{if p==0{return (n-1)/2};return n-h-p}
func setup(n, h, q, s, mode int) *Context {
	check(n >= 80 && n <= 119 && h >= 11 && h <= 61 && s == (n-1)/2-1 && s <= q && q <= 4000)
	y := &Context{n: n, h: h, q: q, s: s, mode: mode, absent: make([]Vec, n), tests: map[[3]int]*Test{}}
	for c := range y.absent {
		for j := 0; j < Cap; j++ {
			y.absent[c][j] = -1
		}
		for p := 0; p < n; p++ {
            if mode==0 && p!=c {continue}
            if mode>0 && (p<c+mode || p>=c+next(mode) || p>n-h){continue}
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
	z := &Test{k: y.k, n: y.n, h: y.h, q: q, lo: lo, hi: hi, mode:y.mode}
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
	z.weights = make([]Vec, len(z.cfg))
	y.tests[key] = z
	return z
}

var queries, iter int

type Candidate struct{ price, j int }
type Prices []Candidate

func (p Prices) Len() int      { return len(p) }
func (p Prices) Swap(i, j int) { p[i], p[j] = p[j], p[i] }
func (p Prices) Less(i, j int) bool {
	return p[i].price < p[j].price || p[i].price == p[j].price && p[i].j < p[j].j
}
func (z *Test) solve(D, need, steps int) int {
	n, h, q := z.n, z.h, z.q
	A := m(n) - D
	var P Vec
	X := make(Prices, 0, 2*n)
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
		X = append(X, Candidate{0, j})
	}
	check(len(X) >= n-1)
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
			total += value
			chosen[d] = ch
		}
		for i, a := range X {
			X[i].price = P[a.j] - fees[a.j]
		}
		sort.Sort(X)
		var use [Cap]bool
		for _, a := range X[:h] {
			total += a.price
			use[a.j] = true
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

func (y *Context) verify(lo, hi, d, D, a, b int) bool {
	check(0 <= lo && lo <= hi && hi<=bound(y.n,y.h,y.mode))
	if y.mode==0 && (hi+1)*(y.n-hi)-1 < m(y.n)-D {return true}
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
	cost := y.data(lo, hi, q).solve(D, a, steps)
	if cost >= a {
		return true
	}
	if lo < hi {
		mid := (lo + hi) / 2
		return y.verify(lo, mid, d, D, a0, b0) && y.verify(mid+1, hi, d, D, a0, b0)
	}
	alt := y.data(lo, hi, s).solve(D, b, steps)
	if alt >= b {
		return true
	}
	fmt.Println("fail", y.n, y.h, d, D, "center", lo, "rate", q, "need", a/q, "cost", cost/q, "gap", (a-cost+q-1)/q,"mode",y.mode,"k", y.k)
	return false
}
func main() {
	in := bufio.NewReader(os.Stdin)
	var y *Context
	var n, h, q, s, lo, hi, a, b, d, D, k, mode int
	var name string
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
			check(mode>=0 && mode<25)
            y = setup(n, h, q, s, mode)
			check(3 <= k && k <= h)
			y.k = k
			tests = 0
		case "box":
			check(y != nil)
			_, e = fmt.Fscan(in, &d, &D, &a, &b)
			check(e == nil && lo <= d && d <= D && D <= hi)
			tests++
			if !y.verify(0, bound(n,h,mode), d, D, a, b) {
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
