// Exact integer bounds for k=3. Offsets in this program are one less
// than those in the article. All sets fit in the low 51 bits of a word.
package main

import (
	"math/bits"
	"slices"
)

const X = 52

type W = uint64
type vec = [X]int
type tab = [X]vec
type sets = [X]W
type graph = [X]W

var n, h, N, c, p, v, m, witness, B, H, lo int
var all W
var phi, omega, width vec
var tax2 [X][X][X]int
var tax, extra, gaps tab
var hull [X][X][X]W
var spans [X][X]W
var power []W
var missed = [X][X]int{
	22: {4: 10, 5: 8, 6: 4, 7: 4, 8: 1, 9: 2, 12: 1}, 23: {4: 10, 5: 8, 6: 4, 7: 4, 8: 3, 9: 2, 10: 1, 11: 1, 12: 2},
	24: {4: 5, 5: 3, 13: 1}, 25: {4: 11, 5: 9, 6: 3, 7: 3, 11: 1, 13: 1}, 26: {4: 7, 5: 5}, 27: {4: 5, 5: 3},
	29: {4: 1, 13: 1}, 31: {4: 5, 5: 3},
}

func bit(x int) W   { return W(1) << x }
func card(z W) int  { return bits.OnesCount64(z) }
func first(z W) int { return bits.TrailingZeros64(z) }
func last(z W) int  { return 63 - bits.LeadingZeros64(z) }
func rangeW(a, b int) W {
	if a > b {
		return 0
	}
	return bit(b+1) - bit(a)
}
func ind(t bool) int {
	if t {
		return 1
	}
	return 0
}
func abs(x int) int { return max(x, -x) }
func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return abs(a)
}
func choose(a int) int { return a * (a - 1) / 2 }
func star(a int) int   { return a*(n-2) - choose(a) }
func ap(z W) bool {
	if z == 0 {
		return false
	}
	z >>= first(z)
	return z == 1 || (z-1)&^(z<<first(z-1)) == 0
}
func median(x, y, z int) int { return x + y + z - min(x, y, z) - max(x, y, z) }
func store(x, y int, t W, G *graph) {
	if t != 0 {
		G[x] |= bit(y)
		G[y] |= bit(x)
	}
}
func emptyPair(a, b int) bool { return a < 0 || b >= n || a == c || b == c }
func allowed(x, y int, omit W) int {
	if x > y {
		x, y = y, x
	}
	g := y - x
	if h <= 5 && (g == 6 || g == 12 || g == 18) {
		for _, j := range []int{-6, 0, 2, 3, 4, 6, 12} {
			a := x + (g/6)*j
			if a < 0 || a >= n || omit&bit(a) != 0 {
				return 0
			}
		}
		return 1
	}
	if h == 6 && g == 12 {
		for _, j := range []int{-12, -6, 0, 2, 3, 4, 6, 8, 9, 10, 12, 18, 24} {
			a := x + j
			if a < 0 || a >= n || omit&bit(a) != 0 {
				return 0
			}
		}
		if omit&bit(x-4) == 0 || omit&bit(y+4) == 0 {
			return 1
		}
	}
	return 0
}
func c4(t int) int {
	z := 0
	for (z+1)*(z+1) <= t*t*(4*t-3) {
		z++
	}
	return (t + z) / 4
}
func code(t, q int) int {
	best := star(t)
	for j := 1; j <= t; j++ {
		best = min(best, (2*q+(N-t)*j*(j+1)+t*((j+1)*(j+1)/4))/(2*j))
	}
	return best
}
func edge(u int) int {
	if u > 3*m-2 {
		return h
	}
	a := code(h, choose(h)*max(1, N+m-u))
	if u >= m+3 {
		d := max(c, N-c, (n+1)/2)
		a = min(a, n-2+(h-1)*d, (n-2)*(d+1)/2)
		w := max(5, N+m-u)
		r := 0
		for i := 0; i <= h; i++ {
			s := c4(i)
			b := min(i*(N-h)+s, H)
			for j := 1; j <= i+1; j++ {
				b = min(b, (i*(i-1)+(N-h)*j*(j+1)+i*((j+1)*(j+1)/4))/(2*j))
			}
			r = max(r, min((h-i)*w, star(h-i))+b)
		}
		a = min(a, r)
	}
	if u > 2*m {
		a = min(a, c4(N), code(h, choose(h)))
		b := N / 2
		r := 0
		for i := 1; i <= N; i++ {
			j := i * (u - m) / u
			if 2*j*i*(u-m) > m*i*(i-1)+u*j*(j+1) {
				break
			}
			b = max(b, N-i+c4(i))
			r = i
		}
		a = min(a, b)
		if u >= 2*m+2 {
			a = min(a, h+min(r, h)*max(0, N-2-u+2*m))
		}
	}
	return max(a, 0)
}
func base(n0, h0 int) {
	n = n0
	h = h0
	N = n - 1
	all = bit(n) - 1
	B = choose(n) + (n+3)/4
	H = star(h)
	m = n - h + ind(h <= 5 || h == 6 && n >= 37)
	lo = n - missed[n][h]
	power = []W{0}
	for z := 2; z*(h-1) <= N; z++ {
		if omega[z] != 1 {
			continue
		}
		val := W(0)
		for d := z; 2*d < n; d += z {
			val |= bit(d)
		}
		for _, s := range power {
			power = append(power, s|val)
		}
	}
	slices.Sort(power)
	power = slices.Compact(power)
}
func geometry(n0 int) {
	n = n0
	N = n - 1
	all = bit(n) - 1
	for i := 1; i < n; i++ {
		z := i
		w := 0
		phi[i] = i
		for j := 2; j <= z; j++ {
			if z%j == 0 {
				w++
				phi[i] = phi[i] / j * (j - 1)
				for z%j == 0 {
					z /= j
				}
			}
		}
		omega[i] = w
		var dist vec
		for a := 1; a <= i; a++ {
			if i%a == 0 {
				q := a
				j := 0
				for k := 2; k <= q; k++ {
					for q%k == 0 {
						q /= k
						j++
					}
				}
				dist[j]++
				width[i] = max(width[i], dist[j])
			}
		}
	}
	for d := 1; d < n; d++ {
		var div []int
		for a := 2; a <= d; a++ {
			if d%a == 0 {
				div = append(div, a)
			}
		}
		for x := 0; x+d < n; x++ {
			tax[x][x+d] = 0
			tax[x+d][x] = 0
		}
		for mask := 0; mask < 1<<len(div); mask++ {
			var deg vec
			ok := true
			v := 0
			for j, a := range div {
				full := true
				for i, b := range div[:j] {
					if a%b == 0 && mask&(1<<i) == 0 {
						full = false
						break
					}
				}
				if mask&(1<<j) != 0 {
					if !full {
						ok = false
						break
					}
					v -= phi[a]
					for q := 2; q <= a; q++ {
						if phi[q] == q-1 && a%q == 0 {
							deg[a/q]++
						}
					}
				} else if full && omega[a] >= 2 {
					v += 2
				}
			}
			if !ok {
				continue
			}
			for x := 0; x+d < n; x++ {
				y := x + d
				t := v
				for b, k := range deg {
					if k > 0 {
						t += (2*k - 1) * (ind(x >= d/b) + ind(y+d/b < n))
					}
				}
				tax[x][y] = max(tax[x][y], t)
				tax[y][x] = tax[x][y]
			}
		}
	}
	for a := 0; a < n; a++ {
		for b := a; b < n; b++ {
			spans[a][b] = rangeW(a, b)
			if a == b {
				continue
			}
			for t := 0; t < n; t++ {
				z := W(0)
				g := gcd(b-a, t-a)
				for x := min(a, t); x <= max(b, t); x += g {
					z |= bit(x)
				}
				hull[a][b][t] = z
				hull[b][a][t] = z
			}
		}
	}
}
