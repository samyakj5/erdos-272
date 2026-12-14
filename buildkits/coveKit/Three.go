// Exhaustive 3-witness upper bound. Uses no bit-mask for board positions.
// Coordinates run from zero. A two-set is encoded as (x,y,y).
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"time"
)

const board = 94

type Triple struct{ x, y, z int }
type Slot struct{ x, y, quota int }

func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}
func abs(z int) int {
	if z < 0 {
		return -z
	}
	return z
}
func enc(x, y, z int) Triple {
	if x > y {
		x, y = y, x
	}
	if y > z {
		y, z = z, y
	}
	if x > y {
		x, y = y, x
	}
	return Triple{x, y, z}
}

var n, K, B, total int
var cap [board]int
var grid [board]uint64
var widths [board]int
var weight [board][board][board + 1]int
var seen [board][board][board]bool
var memo [board][board][board][48]int16
var sumCap [3][65536]int
var count [7]int64

func price(m uint64) int { return sumCap[0][m&65535] + sumCap[1][(m>>16)&65535] + sumCap[2][m>>32] }
func prepare() {
	K = (n - 1) / 2
	B = n*(n-1)/2 + (n+3)/4
	seen = [board][board][board]bool{}
	count = [7]int64{}
	grid = [board]uint64{}
	cap = [board]int{}
	total = 0
	for d := 1; d <= K; d++ {
		v := (n-1)/d + 2
		cap[d] = v*v/4 - 3
		total += cap[d]
		for j := d; j < n; j += d {
			grid[j] |= 1 << (d - 1)
		}
	}
	for i := 0; i < 3; i++ {
		for j := 1; j < 65536; j++ {
			sumCap[i][j] = sumCap[i][j&(j-1)] + cap[16*i+bits.TrailingZeros(uint(j))+1]
		}
	}
	for g := 1; g < n; g++ {
		var layer [8]int
		for d := 1; d <= g; d++ {
			if g%d == 0 {
				t, j := d, 0
				for p := 2; t > 1; p++ {
					for t%p == 0 {
						t /= p
						j++
					}
				}
				layer[j]++
				widths[g] = max(widths[g], layer[j])
			}
		}
	}
	for u := 0; u < n; u++ {
		for v := 0; v < n; v++ {
			if u == v {
				continue
			}
			for z := 0; z < n; z++ {
				weight[u][v][z+1] = weight[u][v][z] + widths[gcd(abs(u-v), abs(u-z))]
			}
		}
	}
}
func meets(a, b, d int, t Triple) bool {
	x := a <= t.x && t.x <= b && (t.x-a)%d == 0
	y := a <= t.y && t.y <= b && (t.y-a)%d == 0
	z := a <= t.z && t.z <= b && (t.z-a)%d == 0
	return (x || y || z) && (!(x && y && z) || t.y == t.z || t.y-t.x == t.z-t.y)
}

// Intersection upper bound at a single step, by covering grid intervals.
func layer(ts []Triple, d int) int {
	var w [2 * board]int
	for a := 0; a+2*d < n; a++ {
	cand:
		for b := a + 2*d; b < n; b += d {
			for _, t := range ts {
				if !meets(a, b, d, t) {
					continue cand
				}
			}
			w[a]++
			w[b+d]--
		}
	}
	best := 0
	for x := 0; x < n; x++ {
		if x >= d {
			w[x] += w[x-d]
		}
		best = max(best, w[x])
	}
	return best
}

// Return the single-witness step costs, or nil if the witness already suffices.
func possible(t Triple, allow int) *[48]int16 {
	v := &memo[t.x][t.y][t.z]
	if !seen[t.x][t.y][t.z] {
		seen[t.x][t.y][t.z] = true
		loss := 0
		for d := 1; d <= K; d++ {
			z := layer([]Triple{t}, d)
			v[d] = int16(z)
			loss += cap[d] - z
			if total-loss+7*n-25 <= B {
				v[0] = -1
				break
			}
		}
		if total-loss+7*n-25 > B {
			v[0] = int16(total - loss)
		}
	}
	if v[0] < 0 || int(v[0])+allow <= B {
		return nil
	}
	return v
}
func test(ts []Triple, g []Slot, last int, pair int) {
	count[0]++
	allowed := pair
	var m uint64
	for k, h := range g {
		gap := abs(h.x - h.y)
		if last >= 0 && k == 6 {
			gap = gcd(gap, abs(last-h.x))
		}
		m |= grid[gap]
		allowed += h.quota
	}
	if allowed+price(m) <= B {
		return
	}
	count[1]++
	// Bound each step first by the weakest individual witness.
	var vals [4]*[48]int16
	for i, t := range ts {
		v := possible(t, allowed)
		if v == nil {
			return
		}
		vals[i] = v
	}
	var lim [48]int
	z := allowed
	for b := m; b != 0; b &= b - 1 {
		d := bits.TrailingZeros64(b) + 1
		x := cap[d]
		for i := range ts {
			x = min(x, int(vals[i][d]))
		}
		lim[d] = x
		z += x
	}
	if z <= B {
		return
	}
	count[2]++
	for b := m; b != 0; b &= b - 1 {
		d := bits.TrailingZeros64(b) + 1
		w := 0
		for _, slot := range g {
			x, y := min(slot.x, slot.y), max(slot.x, slot.y)
			if (y-x)%d == 0 {
				w += (x/d + 1) * ((n-1-y)/d + 1)
				if y-x == d {
					w--
				}
				if w >= lim[d] {
					break
				}
			}
		}
		if w < lim[d] {
			z -= lim[d] - w
			lim[d] = w
			if z <= B {
				return
			}
		}
	}
	count[3]++
	for b := m; b != 0; b &= b - 1 {
		d := bits.TrailingZeros64(b) + 1
		x := min(lim[d], layer(ts, d))
		z -= lim[d] - x
		lim[d] = x
		if z <= B {
			return
		}
	}
	count[4]++
	var bins [7 * board]int
	for a := 0; a+2 < n; a++ {
	next:
		for b := a + 2; b < n; b++ {
			for _, t := range ts {
				if !meets(a, b, 1, t) {
					continue next
				}
			}
			fee := 0
			for _, slot := range g {
				x, y := slot.x, slot.y
				if a <= min(x, y) && max(x, y) <= b {
					w := &weight[x][y]
					fee += max(0, slot.quota-w[a]-w[n]+w[b+1])
				}
			}
			bins[fee]++
		}
	}
	l := 0
	for fee, num := range bins {
		l += num
		if z-lim[1]+min(l, lim[1])-fee > B {
			count[5]++
			if count[5] < 4 {
				fmt.Println("OPEN", n, ts)
			}
			return
		}
	}
}
func three(a, b, c, x, y, z int) {
	tx, ty, tz := enc(b, c, x), enc(a, c, y), enc(a, b, z)
	if possible(tx, 7*n-25) == nil || possible(ty, 7*n-25) == nil || possible(tz, 7*n-25) == nil {
		return
	}
	other, f, last := y, n-6, z
	if x == y {
		other, f, last = z, n-5, -1
	}
	test([]Triple{tx, ty, tz}, []Slot{{a, b, n - 2}, {a, c, n - 3}, {b, c, n - 3}, {a, x, n - 4}, {b, y, n - 4}, {c, z, n - 4}, {x, other, f}}, last, 0)
}
func main() {
	for _, arg := range os.Args[1:] {
		n, _ = strconv.Atoi(arg)
		if n < 22 || n >= board {
			panic("range")
		}
		t := time.Now()
		prepare()
		if total+5*n-15 > B {
			for b := 0; b < n; b++ {
				for c := b + 1; b+c < n; c++ {
					bc := Triple{b, c, c}
					if possible(bc, 5*n-15) == nil {
						continue
					}
					for a := 0; a < n; a++ {
						if a == b || a == c {
							continue
						}
						for y := 0; y < n; y++ {
							if y == a || y == b || y == c {
								continue
							}
							ta := enc(a, c, y)
							if possible(ta, 5*n-15) == nil {
								continue
							}
							for z := 0; z < n; z++ {
								if z == a || z == b || z == c {
									continue
								}
								test([]Triple{bc, ta, enc(a, b, z)}, []Slot{{a, b, n - 2}, {a, c, n - 3}, {b, c, n - 3}, {b, y, n - 4}, {c, z, n - 4}}, -1, 1)
							}
						}
					}
				}
			}
		}
		if total+6*n-20 > B {
			for a := 0; a < n; a++ {
				for b := a + 1; b < n; b++ {
					for c := b + 1; c < n; c++ {
						for x := c + 1; a+x < n; x++ {
							test([]Triple{{a, b, c}, {a, b, x}, {a, c, x}, {b, c, x}}, []Slot{{a, b, n - 2}, {a, c, n - 3}, {b, c, n - 3}, {a, x, n - 4}, {b, x, n - 4}, {c, x, n - 4}}, -1, 0)
						}
					}
				}
			}
		}
		if total+7*n-25 > B {
			for a := 0; a < n; a++ {
				for b := a + 1; a+b < n; b++ {
					for c := 0; c < n; c++ {
						if c == a || c == b {
							continue
						}
						for x := c + 1; x < n; x++ {
							if x == a || x == b {
								continue
							}
							if possible(enc(b, c, x), 7*n-25) == nil || possible(enc(a, c, x), 7*n-25) == nil {
								continue
							}
							for z := 0; z < n; z++ {
								if z != a && z != b && z != c && z != x {
									three(a, b, c, x, x, z)
								}
							}
						}
					}
				}
			}
		}
		if total+7*n-26 > B {
			for a := 0; a < n; a++ {
				for b := a + 1; b < n; b++ {
					for c := b + 1; a+c < n; c++ {
						for x := 0; x < n; x++ {
							if x == a || x == b || x == c {
								continue
							}
							if possible(enc(b, c, x), 7*n-26) == nil {
								continue
							}
							for y := 0; y < n; y++ {
								if y == a || y == b || y == c || y == x {
									continue
								}
								if possible(enc(a, c, y), 7*n-26) == nil {
									continue
								}
								for z := 0; z < n; z++ {
									if z != a && z != b && z != c && z != x && z != y {
										three(a, b, c, x, y, z)
									}
								}
							}
						}
					}
				}
			}
		}
		fmt.Println("Result", n, count, time.Since(t))
		if count[5] != 0 {
			panic("unresolved positions")
		}
	}
}
