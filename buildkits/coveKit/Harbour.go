// Exterior unspanned pairs and candidate intervals for k=3. Simple integer bounds.
package main

import (
	"fmt"

	"math/bits"
	"os"
	"strconv"
	"time"
)

const X = 94

func bit(t bool) int {
	if t {
		return 1
	}
	return 0
}
func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}
func choose(x int) int  { return x * (x - 1) / 2 }
func star(n, h int) int { return h*(n-2) - choose(h) }
func f(k, v int) int {
	if v < k {
		return 0
	}
	if v < 2*k-2 {
		return choose(v - k + 2)
	}
	return (v+1)*(v+1)/4 - choose(k)
}
func span(v, k, a, b int) int {
	if a < 0 || b >= v || v < k || a > b {
		return 0
	}
	t := min(v-k+1, a+1)
	s := min(t, max(0, b-k+2))
	return (v-b)*s + (t-s)*(v-k+1) - choose(t) + choose(s)
}
func nongrid(n, h, c, p, d int) int {
	if d*(h-1) >= n {
		return 0
	}
	z := 0
	for r := 0; r <= p && r < d; r++ {
		if r == c%d {
			continue
		}
		k := span(1+(n-1-r)/d, h, (p-r)/d, (p-r+d-1)/d)
		z = max(z, k)
	}
	return z
}

var C [X][X]int
var width [X]int

func setup() {
	for a := 1; a < X; a++ {
		for b := 1; b < X; b++ {
			C[a][b] = C[a-1][b] + C[a][b-1] - C[a-1][b-1] + bit(gcd(a, b) == 1)
		}
		var D [12]int
		for b := 1; b <= a; b++ {
			if a%b == 0 {
				j, k := 0, b
				for q := 2; k > 1; q++ {
					for k%q == 0 {
						k /= q
						j++
					}
				}
				D[j]++
				width[a] = max(width[a], D[j])
			}
		}
	}
}
func pairs(l, r int) int  { return (C[l][l]+C[r][r]-bit(l > 0)-bit(r > 0))/2 + C[l][r] }
func inside(a, b int) int { return (C[a][a] + C[b][b] - 2*C[a][b]) / 2 }
func prep(n int) (A [X]int) {
	// Maximum price of a pair covered inside an ordinary interval missing c.
	for x := 0; x < n; x++ {
		for y := x + 1; y < n; y++ {
			var T [X + 1]int
			for z := 0; z < n; z++ {
				T[z+1] = T[z] + width[gcd(y-x, max(z-x, x-z))]
			}
			for l := 0; l <= x; l++ {
				for r := y; r < n; r++ {
					b := r - l + 1
					A[b] = max(A[b], T[l]+T[n]-T[r+1]-1)
				}
			}
		}
	}
	for b := n - 1; b > 0; b-- {
		A[b] = max(A[b], A[b+1])
	}
	return
}

func near(n, h int) int { return n - h + bit((n > 60 && h <= 28) || (n <= 60 && h <= 6)) }

type Panel [X][X]int
type Env [X]int

func strip(n, h, c, p, mode, hi, goal int) bool {
	N := n - 1
	r := N - c
	v := p - c
	L := star(n, h)
	T := L
	if mode == 1 {
		T = N - h + choose(h) + h/2
	}
	if mode == 2 {
		T = h
	}
	S := choose(N) + 3*(N/4) + N/6 + T
	miss := span(r, 1, v-1, v-1) - span(r, h, v-1, v-1)
	paid := (c+1)*(n-p) + miss
	if hi+min(L, S/2) > goal+paid {
		return false
	}
	for w := v; w <= N; w++ {
		x := min(c, (w-v)/2)
		x = max(x, w-r)
		count := (x + 1) * (w - v + 1 - x)
		if hi+min(L, (S-choose(w))/2)+count > goal+paid {
			return false
		}
	}
	return true
}

var lastPass bool

func race(n, h, c, p, lo, hi, goal int, tar *Env, mode int) int {
	m := near(n, h)
	if mode == 0 {
		return inner(n, h, c, p, lo, hi, goal, n, n, -1)
	}
	low := lo - (3*m - 4)
	if mode == 1 {
		low = lo - (2*m - 1)
	}
	if low <= 0 {
		return inner(n, h, c, p, lo, hi, goal, n, n, -1)
	}
	length := func(v int) int {
		b := n - 1
		for b >= h && tar[b] < v {
			b--
		}
		return b
	}
	l1 := length(low)
	val := inner(n, h, c, p, lo, hi, goal, l1, n, -1)
	return val
}
func inner(n, h, c, p, lo, hi, goal, lm, L, R int) int {
	inf := 1000000
	P := (p + 1) * (n - p)
	dmax := min(P, star(n, h)+hi-goal-1)
	if dmax < 0 {
		return -inf
	}

	var penalty, forced, weight, sub Panel
	cnt := 0
	for a := p; a >= 0; a-- {
		for b := p; b < n; b++ {
			z := b - a + 1
			fr := bit(z < 3 || a > c && (z < h || z > lm && (a < L || b > R)))
			forced[a][b] = fr
			cnt += fr
			sub[a][b] = 1 - fr + sub[a+1][b] + sub[a][b-1] - sub[a+1][b-1]
		}
	}
	if cnt > dmax {
		return -inf
	}
	// Through p: exterior width if [c,p] covered, else pair quota.
	q := n - 2
	for z := 0; z < n; z++ {
		if z < c || z > p {
			w := width[gcd(p-c, max(c-z, z-c))]
			weight[min(c, z)][max(p, z)] += w
			q -= w
		}
	}
	weight[c][p] += q
	// All possible spanned gaps across p. Each label requires an uncovered cell.
	for d := 2; d <= n-1-c; d++ {
		a := c + (p-c)/d*d
		b := a + d
		if a == p || b >= n || cnt+sub[a+1][b-1] > dmax {
			continue
		}
		for z := 0; z < a; z++ {
			if z == c-d || (z >= c && (z-c)%d == 0) {
				continue
			}
			weight[z][b]++
		}
		for z := b + 1; z < n; z++ {
			if z != b+d {
				weight[a][z]++
			}
		}
	}
	// Possible unspanned labels are connected to a missing inner cell.
	reserve, plain := 0, 0
	for a := 0; a <= p; a++ {
		for b := p; b < n; b++ {
			t := a > c+1 && b < n-1 && 2*(a-1) != c+b+1 && cnt+sub[a][b] <= dmax && (c+1)*(n-b-1) <= dmax
			penalty[a][b] = bit(t)
			if forced[a][b] != 0 {
				reserve += bit(t)
				plain++
			}
		}
	}
	// O is an increasing set of extension lengths. Take the largest sum over its rows.
	best := inf
	for _, k := range []int{0, 1, 2, 4, 8, 12, 16, 24, 32, 64} {
		var V [X + 1]int
		for a := 0; a <= p; a++ {
			peak, total := -inf, 0
			for b := p; b < n; b++ {
				peak = max(peak, V[b])
				V[b] = peak
			}
			peak = max(peak, V[n])
			V[n] = peak
			for b := n - 1; b >= p; b-- {
				if (a+1)*(n-b) > dmax {
					V[b] = -inf
					continue
				}
				total += 8*weight[a][b] + (1-forced[a][b])*(8*(penalty[a][b]-1)-k)
				V[b] += total
			}
		}
		s := V[n]
		for b := p; b < n; b++ {
			s = max(s, V[b])
		}
		cost := 8*(hi-goal+reserve-plain) + k*(dmax-plain) + s
		best = min(best, cost)
		if cost < 8 {
			return 0
		}
	}
	return best / 8
}

const maxh = 20

type matrix [X][X][X][maxh + 1]int32
type lookup [X][X]int32

var W, W0 matrix
var visit lookup

var tax int

func levy(x, y, g int) int {
	// A missing mixed cell pays for an unprotected primitive mixed pair.
	// A same-side cell is free to strike out completely.
	return tax*(bit(x >= 2 && g == 0)+bit(y >= 2 && g <= 2)) + min(uFixed-100, tax)*bit(x >= 1 && y >= 1 && g <= 1)
}

var uFixed int

func calc(N, key int) {
	u, z0 := key/1000, key%1000
	W = matrix{}
	W0 = matrix{}
	visit = lookup{}
	for g := 1; g <= N; g++ {
		var z [X]int
		for y := g; y <= N; y++ {
			z[y] = -100000000
			for x := 0; x+y <= N; x++ {
				raw := u*((x+1)*(y-g+1)-bit(g == 1)) - 100*pairs(x, y) - levy(x, y, g)
				z[y] = max(z[y], raw)
				visit[g][x+y] = max(visit[g][x+y], int32(raw))
			}
		}
		for w := g; w <= N; w++ {
			visit[g][w] = max(visit[g][w], visit[g][w-1])
		}
		for i := 1; i <= g; i++ {
			pref := -100000000
			for j := g; j <= N; j++ {
				pref = max(pref, z[j])
				var free, extra [maxh + 1]int
				for h := j - i + 2; h <= min(j, N-i+1, maxh); h++ {
					free[h] = free[h-1]
					extra[h] = extra[h-1]
					for a := j - h + 2; a <= i; a++ {
						b := a + h - 2
						free[h] += u - z0
						extra[h] += z0 * bit(gcd(a-1, b+1) > 1 && (a != 3 || b != 5))
					}
				}
				var A [X][maxh + 1]int
				for a := 1; a <= i; a++ {
					X := inside(a-1, i-1)
					ext := max(0, pref+z0*X)
					for b := j; b <= N; b++ {
						D := X + inside(j, b) + C[i-1][b] - C[i-1][j] - C[a-1][b] + C[a-1][j]
						ext = max(ext, z[b]+z0*D)
						cost := u*(i-a+1)*(b-j+1) + ext - z0*D
						t := min(j-a+1, b-i+1, maxh)
						A[b][t] = max(A[b][t], cost)
					}
				}
				for b := j; b <= N; b++ {
					best := 0
					for h := min(j, b-i+1, maxh); h >= 4; h-- {
						best = max(best, A[b][h])
						v := best - free[h]
						W[g][i][b][h] = max(W[g][i][b][h], int32(v))
						W0[g][i][b][h] = max(W0[g][i][b][h], int32(v-extra[h]))
					}
				}
			}
			for b := g; b <= N; b++ {
				for h := 4; h <= maxh; h++ {
					W[g][i][b][h] = max(W[g][i][b][h], W[g][i-1][b][h], W[g][i][b-1][h])
					W0[g][i][b][h] = max(W0[g][i][b][h], W0[g][i-1][b][h], W0[g][i][b-1][h])
				}
			}
		}
	}
}

type Main [X][X][X]int

var through Main

func build(u, z int) {
	calc(X-1, 1000*u+z)
	for g := 0; g < X; g++ {
		for l := 0; l < X; l++ {
			for r := g; r+l < X; r++ {
				b := u*span(l+r+1, 3, l, l+g) - 100*pairs(l, r) - levy(l, r, g)
				if l > 0 {
					b = max(b, through[g][l-1][r])
				}
				if r > g {
					b = max(b, through[g][l][r-1])
				}
				through[g][l][r] = max(0, b)
			}
		}
	}
}

type bill struct {
	mask uint64
	cost int
}

var primes = []int{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

func prepare(n, h, center, z int) []bill {
	N := n - 1
	prices := []bill{}
	w := func(v int) int { return center/v + (N-center)/v }
	var gen func(idx int, steps []int, mask uint64)
	gen = func(idx int, steps []int, mask uint64) {
		D, H := 0, 0
		for a := mask; a != 0; a &= a - 1 {
			d := bits.TrailingZeros64(a)
			D += pairs(center/d, (N-center)/d)
		}
		for i, v := range steps {
			for j := 0; j < i; j++ {
				for k := 0; k < j; k++ {
					H += w(steps[j]*v) * w(steps[k]*v)
				}
			}
		}
		if len(steps) > 0 {
			prices = append(prices, bill{mask, z * (H - D)})
		}
		for j := idx; j < len(primes) && primes[j]*(h-1) <= N; j++ {
			for v := primes[j]; v*(h-1) <= N; v *= primes[j] {
				m := mask
				for d := v; 2*d <= N; d += v {
					m |= 1 << d
				}
				gen(j+1, append(steps, v), m)
			}
		}
	}
	gen(0, nil, 0)
	return prices
}
func blocked(A []bill, fees *Env, e int) int {
	best := -1 << 24
	for _, v := range A {
		if v.mask>>e&1 != 0 {
			continue
		}
		k := v.cost
		for a := v.mask; a != 0; a &= a - 1 {
			k += fees[bits.TrailingZeros64(a)]
		}
		best = max(best, k)
	}
	return best
}
func offer(n, h, c, p, u, z int, list []bill) (minimum, pe, pe0 int, non, non4 int) {
	N := n - 1
	R := N - c
	v := p - c
	var A, O Env
	for d := 2; 2*d <= N; d++ {
		A[d] = u * nongrid(n, h, c, p, d)
		O[d] = span(R/d, h, v/d-1, (v+d-1)/d-1)
	}
	val := -1 << 24
	top := blocked(list, &A, 0)
	crit := -1 << 25
	for e := 0; e <= min(v, R/h); e++ {
		first, second, other, other4 := 0, 0, 0, 0
		var fees Env
		for d := 1; 2*d <= N; d++ {
			l, r := c/d, R/d
			g := (v + d - 1) / d
			if e > 0 {
				g = max(g, e/gcd(e, d))
			}
			I := through[g][l][r]
			V, V0 := I, I
			reg := span(l+r+1, 3, l, l+g)
			if d <= e && r >= h && r >= g {
				lim := v / d
				cap := I + u*span(r, h, lim-1, (v+d-1)/d-1)
				V = max(V, min(cap, int(W[g][lim][r][h])))
				V0 = max(V0, min(cap, int(W0[g][lim][r][h])))
				reg += O[d]
			}
			first += V0
			second += V
			if d > 1 {
				other += max(A[d]/u, reg)
				other4 += max(A[d]/u, reg-span(l+r+1, 3, l, l+g)+span(l+r+1, 4, l, l+g))
			}
			fees[d] = A[d] - V
		}
		non = max(non, other)
		non4 = max(non4, other4)
		if top+second >= crit && top+second > max(val, first) {
			second += blocked(list, &fees, e)
		} else {
			second += top
		}
		if max(first, second) > val {
			val = max(first, second)
			pe = e
			pe0 = bit(first >= second)
		}
	}
	minimum = u*(n+N/4) + (u-100)*choose(N-h) - val
	return
}
func limit(n, h, u, z, threshold int) [3]int {
	N := n - 1
	m := near(n, h)
	e1 := 3*(N/4) + N/6
	l := star(n, h)
	edge := 0
	for (edge+1)*(edge+1) <= N*N*(4*N-3) {
		edge++
	}
	var out [3]int
	for k, w := range []int{l, min((N+edge)/4, N-h+choose(h)+h/2), h} {
		a := threshold + (100-z)*(l-e1) - max(100-z, tax)*w + u*bit(k >= 1)
		out[k] = (a+100000*u-1)/u - 100000 + 1
		if k > 0 {
			out[k] = max(out[k], 2*m+1)
		}
	}
	return out
}

type Stats struct {
	hits        [3]int
	count, from int
	worst       [8]int
}
type Case struct {
	p, c, other int
	lower       [3]int
}

func trial(n, h, u, z int, tar *Env, input []Case) (out []Case, st Stats) {
	m := near(n, h)
	B := choose(n) + (n+3)/4 - 1
	if input == nil {
		for c := 0; c < n; c++ {
			for p := c; p < n; p++ {
				input = append(input, Case{c: c, p: p})
			}
		}
	}
	last := -1
	var list []bill
	out = make([]Case, 0)
	st.from = len(input)
	for _, entry := range input {
		c, p := entry.c, entry.p
		if c != last {
			list = prepare(n, h, c, z)
			last = c
		}
		threshold, e, g, other, other4 := offer(n, h, c, p, u, z, list)
		t := limit(n, h, u, z, threshold)

		bad := 0
		for j, hi := range []int{2 * m, 3*m - 2, 4*m - 4} {
			goal := B - (p+1)*(n-p) - other + bit(j >= 1)
			if j == 2 {
				goal = max(goal, B+1-(p+1)*(n-p)-other4-h)
			}
			lo := max(entry.lower[j], t[j])
			entry.lower[j] = lo
			if lo > hi || star(n, h)+hi <= goal {
				continue
			}
			if strip(n, h, c, p, j, hi, goal) {
				continue
			}
			v := 0
			if p == c {
				v = hi - lo + 1
			} else if !lastPass {
				v = 1
			} else {
				stride := 8
				if lastPass {
					stride = 2
				}
				for q := hi; q >= lo; q -= stride {
					k := race(n, h, c, p, max(lo, q-stride+1), q, goal, tar, j)
					v = max(v, k)
					if k > 0 || j == 0 || j == 2 && q-stride+1 <= 3*m-4 {
						break
					}
				}
			}
			if v > 0 && lastPass && j == 2 {
				q, details := bridge(n, h, c, p, 0, false)
				if lastPass {
					fmt.Println("TWO", n, h, c, p, q, details)
				}
				if q[3] == 0 {
					continue
				}
			}
			if v > 0 {
				if lastPass {
					fmt.Println("LEFT", n, h, c, p, lo, hi, e, g, j, v, goal)
				}
				st.hits[j]++
				if v > st.worst[0] {
					st.worst = [8]int{v, c, p, goal, lo, e, g, j}
				}
				bad++
			}
		}
		if bad > 0 {
			out = append(out, entry)
		}
	}
	st.count = len(out)
	return
}

var costTr [X][X][X]int
var pairAP [X][X][X]int
var feesAB [X][X][X]int
var pairsTr [X]int
var MM [X][X]int

type edge struct {
	x, y, l, r, w int
	fake          bool
}

var S [X][X]int

func prepareBridge(n, h, c, p int) []edge {
	var B []edge
	for d := 1; 2*d < n; d++ {
		l, r, g := c/d, (n-1-c)/d, (p-c+d-1)/d
		pairsTr[d] = span(l+r+1, 4, l, l+g)
		for i := 0; i < d; i++ {
			MM[d][i] = 0
			if i == c%d {
				MM[d][i] = span(r, h, (p-c)/d-1, g-1)
			} else if i <= p {
				MM[d][i] = span(1+(n-1-i)/d, h, (p-i)/d, (p-i+d-1)/d)
			}
		}
	}
	for x := 0; x < n; x++ {
		for y := x + 1; y < n; y++ {
			if x == c || y == c {
				continue
			}
			a, b := min(c, x), max(c, y)
			crooked := 2*(c+x+y-a-b) != a+b
			if y >= p || p == c {
				left, right := c, n
				if x < p {
					left = max(c, x)
				} else {
					right = x
				}
				if x == p || y == p {
					right = p
				}
				if y > p {
					right = min(right, y)
				}
				if x < p && y == p {
					right = p
				}
				B = append(B, edge{x, y, left, right, span(right-left-1, h, p-left-1, p-left-1), crooked})
			}
			for d := 1; 2*d < n; d++ {
				tr := pairsTr[d]
				if crooked && (x-c)%d == 0 && (y-c)%d == 0 {
					l, r := c/d, (n-1-c)/d
					tr -= span(l+r+1, 4, l+(a-c)/d, l+(max(b, p)-c+d-1)/d)
				}
				costTr[x][y][d] = tr
				pairAP[x][y][d] = 0
				if (y-x)%d == 0 {
					i := x % d
					if i == c%d {
						if x > c {
							pairAP[x][y][d] = span((n-1-c)/d, h, (min(x, p)-c)/d-1, (max(y, p)-c+d-1)/d-1)
						}
					} else if i <= p {
						pairAP[x][y][d] = span(1+(n-1-i)/d, h, (min(x, p)-i)/d, (max(y, p)-i+d-1)/d)
					}
				}
				pairAP[y][x][d] = pairAP[x][y][d]
			}
		}
	}
	for a := c; a <= p; a++ {
		for b := p; b <= n; b++ {
			S[a][b] = span(b-a-1, h, p-a-1, p-a-1)
		}
	}
	return B
}
func initBridge(n int) {
	for x := 0; x < n; x++ {
		for y := x + 1; y < n; y++ {
			for z := 0; z < n; z++ {
				feesAB[x][y][z+1] = feesAB[x][y][z] + width[gcd(y-x, max(z-x, x-z))]
			}
		}
	}
}
func fee(n, h, c, p, x, y, m, def int) int {
	if y < x {
		x, y = y, x
	}
	if x <= c {
		return m
	}
	a, b := min(x, p)-c, n-max(y, p)
	u := def + choose(h)
	if a*b <= u {
		return m
	}
	L, R := c+1+u/b, n-u/a
	return min(m, feesAB[x][y][n]-feesAB[x][y][R]+feesAB[x][y][L]-1)
}
func bridge(n, h, c, p, lim int, verbose bool) (stats [6]int, ex [10]int) {
	B := prepareBridge(n, h, c, p)
	m := n - h + bit((n > 60 && h <= 28) || (n <= 60 && h <= 6))
	hi := 4*m - 4
	cap := choose(n) + (n+3)/4
	root := star(n, h)
	var left [X]int
	for d := (n - 1) / 2; d >= 1; d-- {
		t := 0
		for r := 0; r < d; r++ {
			t = max(t, MM[d][r]+bit(c%d == r)*pairsTr[d])
		}
		left[d] = left[d+1] + t
	}
	for i, u := range B {
		l1 := left[2] + costTr[u.x][u.y][1] + MM[1][0] - u.w
		if h+root+hi+l1 <= cap {
			continue
		}
		for j := 0; j < i; j++ {
			v := B[j]
			if u.x == v.x || u.x == v.y || u.y == v.x || u.y == v.y {
				continue
			}
			stats[0]++
			val := min(costTr[u.x][u.y][1], costTr[v.x][v.y][1]) + MM[1][0] - u.w - v.w + S[max(u.l, v.l)][min(u.r, v.r)]
			if val+left[2]+h+root+hi <= cap {
				continue
			}
			stats[1]++
			for d := 2; 2*d < n; d++ {
				tr := min(costTr[u.x][u.y][d], costTr[v.x][v.y][d])
				r := u.x % d
				a := min(MM[d][r], pairAP[u.x][v.x][d]+pairAP[u.x][v.y][d]+bit((u.y-u.x)%d == 0)*(pairAP[u.y][v.x][d]+pairAP[u.y][v.y][d]))
				a += bit(r == c%d) * tr
				if u.y%d != r {
					r = u.y % d
					b := min(MM[d][r], pairAP[u.y][v.x][d]+pairAP[u.y][v.y][d]) + bit(r == c%d)*tr
					a = max(a, b)
				}
				val += max(tr, a)
				if val+left[d+1]+h+root+hi <= cap {
					break
				}
			}
			if val+h+root+hi <= cap {
				continue
			}
			stats[2]++
			U := hi
			for {
				D := val + h + root + U - cap - 1
				if D < 0 {
					break
				}
				a, b, d, e := fee(n, h, c, p, u.x, v.x, m, D), fee(n, h, c, p, u.x, v.y, m, D), fee(n, h, c, p, u.y, v.x, m, D), fee(n, h, c, p, u.y, v.y, m, D)
				T := min(a+b+d+e, min(a, b, d, e)+3*m-4)
				if T >= U {
					break
				}
				U = T
			}
			if U+root+val+h <= cap {
				continue
			}
			stats[3]++
			q := U + root + val + h - cap
			if q > stats[4] {
				stats[4] = q
				ex = [10]int{c, p, u.x, u.y, v.x, v.y, q, U, val, cap}
			}
			if verbose && stats[3] <= lim {
				fmt.Println("Open", n, h, c, p, u.x, u.y, v.x, v.y, q, U, val, cap)
			}
		}
	}
	return
}
func main() {
	setup()
	keys := []int{120100, 118082, 135065, 150050, 1120100, 1118082, 1135065, 1150050}
	var input [X][maxh + 1][]Case
	for i, key := range keys {
		lastPass = i == len(keys)-1
		u, z := key%1000000/1000, key%1000
		uFixed = u
		tax = 100 - z
		if key > 1000000 {
			tax = u
		}
		build(u, z)
		for _, arg := range os.Args[1:] {
			n, err := strconv.Atoi(arg)
			if err != nil || n < 22 || n >= X-1 {
				panic("size")
			}
			P := Env(prep(n))
			if lastPass {
				initBridge(n)
			}
			start := time.Now()
			tot := 0
			var peak [8]int
			for h := 4; h <= min(maxh, n/2+1); h++ {
				if input[n][h] != nil && len(input[n][h]) == 0 {
					continue
				}
				a, b := trial(n, h, u, z, &P, input[n][h])
				input[n][h] = a
				if b.worst[0] > peak[0] {
					peak = b.worst
				}
				tot += b.count
			}
			fmt.Println("Harbour", n, key, tot, peak, time.Since(start))
			if lastPass && tot != 0 {
				panic("unresolved positions")
			}
		}
	}
}
