// Small 3-uniform obstruction with empty total intersection.
// 0..n-1. Three actual short sets of size two/three or four triples on four points.
package main

import (
	"fmt"
	"math/bits"
	"os"
	"strconv"
	"time"
)

const maxN = 52

var n, bound, walls int
var sumcap [2][1 << 13]int
var capA, ex [maxN]int
var support [maxN]int
var st [12]int64
var worst int

type triple struct{ x, y, z int }

func newT(x, y, z int) triple {
	if x > y {
		x, y = y, x
	}
	if y > z {
		y, z = z, y
	}
	if x > y {
		x, y = y, x
	}
	return triple{x, y, z}
}

type group struct{ x, y int }

func cap(v int) int {
	if v < 3 {
		return 0
	}
	return ((v+1)*(v+1))/4 - 3
}
func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

var width [maxN]int
var sums [maxN][maxN][maxN + 1]int

func setup() {
	for v := 1; v <= n; v++ {
		var heights [8]int
		for d := 1; d <= v; d++ {
			if v%d == 0 {
				k := d
				h := 0
				for j := 2; k > 1; j++ {
					for k%j == 0 {
						k /= j
						h++
					}
				}
				heights[h]++
			}
		}
		for _, b := range heights {
			width[v] = max(width[v], b)
		}
	}
	for x := 0; x < n; x++ {
		for y := 0; y < n; y++ {
			if x != y {
				for z := 0; z < n; z++ {
					sums[x][y][z+1] = sums[x][y][z] + width[gcd(abs(z-x), abs(y-x))]
				}
			}
		}
	}
	bound = n*(n-1)/2 + (n+3)/4
	walls = (n - 1) / 2
	for i := 1; i < n; i++ {
		support[i] = 0
		ex[i] = 0
		for d := 2; d <= i; d++ {
			if i%d != 0 {
				continue
			}
			if d <= walls {
				support[i] |= 1 << (d - 2)
			}
			k := d
			p := 0
			for j := 2; j <= k; j++ {
				if k%j == 0 {
					p++
					for k%j == 0 {
						k /= j
					}
				}
			}
			ex[i] += p * 2
			if p >= 2 {
				ex[i]++
			}
		}
	}
	for d := 1; d <= 26; d++ {
		capA[d] = cap((n-1)/d + 1)
	}
	for h := 0; h < 2; h++ {
		for i := 1; i < len(sumcap[h]); i++ {
			sumcap[h][i] = sumcap[h][i&(i-1)] + capA[2+h*13+bits.TrailingZeros(uint(i))]
		}
	}
}
func price(z int) int { return sumcap[0][z&8191] + sumcap[1][z>>13] }
func abs(x int) int {
	if x < 0 {
		return -x
	}
	return x
}
func has(t triple, mask uint64) bool {
	a := (mask >> t.x) & 1
	b := (mask >> t.y) & 1
	c := (mask >> t.z) & 1
	return (a|b|c) > 0 && (a&b&c == 0 || t.y-t.x == t.z-t.y || t.y == t.z)
}
func index(x int) uint64               { return uint64(1) << x }
func contains(S uint64, x, y int) bool { return S&index(x) != 0 && S&index(y) != 0 }
func legal(S uint64, t *[4]triple) bool {
	return has(t[0], S) && has(t[1], S) && has(t[2], S) && has(t[3], S)
}
func ordinary(t *[4]triple) int {
	var ends [maxN + 1]int
	z, best, ending := 0, 0, 0
	for i := 0; i < n; i++ {
		z -= ending
		L, H := i+2, n-1
		for _, w := range t {
			if w.x >= i {
				L = max(L, w.x)
				if w.y != w.z && w.z-w.y != w.y-w.x {
					H = min(H, w.z-1)
				}
			} else if w.y >= i {
				L = max(L, w.y)
			} else {
				if w.z < i {
					return best
				}
				L = max(L, w.z)
			}
		}
		if L <= H {
			z += H - L + 1
			ends[L]++
			ends[H+1]--
		}
		best = max(best, z)
		ending += ends[i]
	}
	return best
}
func regular(t *[4]triple, d int) int {
	best := 0
	for r := 0; r < d; r++ {
		var a [2 * maxN]int
		for i := r; i+2*d < n; i += d {
			S := index(i) | index(i+d)
			for j := i + 2*d; j < n; j += d {
				S |= index(j)
				if legal(S, t) {
					a[i]++
					a[j+d]--
				}
			}
		}
		z := 0
		for i := r; i < n; i += d {
			z += a[i]
			best = max(best, z)
		}
	}
	return best
}

// Cheap ordinary loss for one missing triple through the shared interval pivot.
var one [maxN][maxN][maxN]int

func single(t triple) int {
	if one[t.x][t.y][t.z] > 0 {
		return one[t.x][t.y][t.z] - 1
	}
	v := ordinary(&[4]triple{t, t, t, t})
	one[t.x][t.y][t.z] = v + 1
	return v
}

type slot struct{ x, y, credit int }

// Maximize over downward closed sets of intervals with both endpoints
// expanded to a common ordinary pivot. Pay for each point protected, once.
// Only upper bounds. Profit assigned also to unused but legal intervals.
// Every closed interval hull contains a common integer p. At step d all
// admissible intervals through this p in their hull and in a single residue
// share one or two adjacent grid points.

func cliqueOrder(row []uint64) int {
	var cards [4096]uint64
	c := 0
	for _, v := range row {
		k := 0
		for ; k < c; k++ {
			if cards[k]&v == 0 {
				break
			}
		}
		if k == c {
			c++
		}
		cards[k] |= v
	}
	return c
}
func clique(t *[4]triple, p, mask int) int {
	a := []uint64{}
	for d := 2; d <= walls; d++ {
		if mask>>(d-2)&1 == 0 {
			continue
		}
		for r := 0; r < d; r++ {
			for i := r; i <= p; i += d {
				S := index(i) | index(i+d)
				for j := i + 2*d; j < n; j += d {
					S |= index(j)
					if j >= p && legal(S, t) {
						a = append(a, S)
					}
				}
			}
		}
	}
	v := cliqueOrder(a)
	for l, r := 0, len(a)-1; l < r; l, r = l+1, r-1 {
		a[l], a[r] = a[r], a[l]
	}
	v = min(v, cliqueOrder(a))
	return bound - v
}
func global(t *[4]triple, p, mask int) int {
	for _, h := range t {
		if h.x > p || h.z < p {
			return -1
		}
	}
	ans := 0
	for v := mask; v != 0; v &= v - 1 {
		d := 2 + bits.TrailingZeros(uint(v))
		var count [maxN]int
		best := 0
		for i := 0; i <= p; i++ {
			S := index(i) | index(i+d)
			for j := i + 2*d; j < n; j += d {
				S |= index(j)
				if j >= p && legal(S, t) {
					count[i%d]++
					best = max(best, count[i%d])
				}
			}
		}
		ans += best
	}
	return bound - ans
}

var tri [6]int

func envelope(t *[4]triple, g []group, ignore *[7]uint64, p, need, base, skip, bonus int) bool {
	var cell [maxN][maxN]int
	adj := 0
	for l, u := range g {
		if skip>>l&1 != 0 {
			if override != nil {
				adj += override[l]
				continue
			}
			adj += n - 2 - bits.OnesCount64(ignore[l])
			if l == 6 {
				adj -= bonus
			}
			continue
		}
		x, y := min(u.x, u.y), max(u.x, u.y)
		terr := 0
		for z := 0; z < n; z++ {
			if z == x || z == y || ignore[l]&index(z) != 0 {
				continue
			}
			w := width[gcd(y-x, abs(x-z))]
			terr += w
			a := min(x, z, p)
			b := max(y, z, p)
			cell[a][b] -= w
		}
		adj += terr
	}
	// legal ordinary cells
	for i := 0; i <= p; i++ {
		for j := max(i+2, p); j < n; j++ {
			if !forbid[i][j] && (must == 0 || must&(index(j+1)-index(i)) != 0) && legal((index(j+1)-index(i)), t) {
				cell[i][j]++
			}
		}
	}
	if must != 0 && forceX >= 0 {
		cell[forceX][forceY] += 10000
		adj -= 10000
	}
	// maximal end on each i is nondecreasing; end below p = empty.
	var v [maxN]int
	for i := 0; i <= p; i++ {
		bonus, m := 0, 0
		for j := p; j < n; j++ {
			m = max(m, v[j])
			bonus += cell[i][j]
			v[j] = m + bonus
		}
	}
	val := 0
	for j := p; j < n; j++ {
		val = max(val, v[j])
	}
	lastValue = val + adj
	return val+adj > need+base
}

var kind int

func layouts(t *[4]triple, v [6]int) ([]group, [7]uint64, int) {
	a, b, c, x, y, z := v[0], v[1], v[2], v[3], v[4], v[5]
	hub := index(a) | index(b) | index(c)
	var f = [7]uint64{0, index(b), index(a), index(b) | index(c), index(a) | index(c), index(a) | index(b), hub}
	if kind == 4 {
		return []group{{a, b}, {a, c}, {b, c}, {a, x}, {b, x}, {c, x}}, f, 0
	}
	if kind == 2 {
		f[3] = f[4]
		f[4] = f[5]
		return []group{{a, b}, {a, c}, {b, c}, {b, y}, {c, z}}, f, 0
	}
	H := hull(x, y, z)
	cap := 1
	if H&hub == 0 && possible(t, H) {
		cap = max(1, n-3-bits.OnesCount64(H))
	}
	loss := n - 5 - cap
	u := y
	if x == y {
		u = z
	}
	return []group{{a, b}, {a, c}, {b, c}, {a, x}, {b, y}, {c, z}, {x, u}}, f, loss
}
func rounds() int {
	if kind == 2 {
		return 1
	}
	return 3
}
func permitted(t *[4]triple, p, need int) bool {
	v := tri
	for i := 0; i < rounds(); i++ {
		a, b, c, x, y, z := v[0], v[1], v[2], v[3], v[4], v[5]
		g, f, loss := layouts(t, v)
		if !envelope(t, g[:], &f, p, need, 0, 64, loss) {
			return false
		}
		if !envelope(t, g[:], &f, p, need, 0, 0, loss) {
			return false
		}
		// Find unactivatable groups. Their interval slots can never be used, so replace with exact capacities.
		var skip int
		for l, u := range g {
			if !legal(index(1+max(p, u.x, u.y))-index(min(p, u.x, u.y)), t) {
				found := false
				for m := 0; m <= min(p, u.x, u.y) && !found; m++ {
					for q := max(p, u.x, u.y, m+2); q < n; q++ {
						if legal(index(q+1)-index(m), t) {
							found = true
							break
						}
					}
				}
				if !found {
					skip |= 1 << l
				}
			}
		}
		for _, k := range []int{skip, skip | 64, skip | 65, skip | 66, skip | 68, skip | 72, skip | 80, skip | 96} {
			if !envelope(t, g[:], &f, p, need, 0, k, loss) {
				return false
			}
		}
		v = [6]int{b, c, a, y, z, x}
	}
	return true
}

var forbid [maxN][maxN]bool
var lastValue int

func hull(x, y, z int) uint64 {
	d := gcd(abs(y-x), abs(z-x))
	var H uint64
	for j := min(x, y, z); j <= max(x, y, z); j += d {
		H |= index(j)
	}
	return H
}
func possible(t *[4]triple, H uint64) bool {
	for _, w := range t {
		if w.y-w.x != w.z-w.y && w.y != w.z {
			if H&(index(w.x)|index(w.y)|index(w.z)) == index(w.x)|index(w.y)|index(w.z) {
				return false
			}
		}
	}
	return true
}
func hazard(u group, deny, hit uint64, t *[4]triple) int {
	if hit&(index(u.x)|index(u.y)) != 0 {
		return 1000
	}
	sum := 0
	for v := hit &^ deny; v != 0; v &= v - 1 {
		j := bits.TrailingZeros64(v)
		H := hull(u.x, u.y, j)
		m := 1
		if H&deny == 0 && possible(t, H) {
			m = max(1, n-bits.OnesCount64(H|deny))
		}
		sum += m
		if sum >= n {
			return n
		}
		deny |= index(j)
	}
	return sum
}

type row struct {
	x, y int
	s    uint64
}

var must uint64
var forceX, forceY int
var override *[7]int

func boundClique(all []row, F uint64) int {
	var other []uint64
	var counts [maxN][maxN]int
	var steps [maxN]int
	for _, r := range all {
		if r.x < 0 && r.s&F != 0 {
			other = append(other, r.s)
			d := -r.x
			h := bits.TrailingZeros64(r.s) % d
			counts[d][h]++
			steps[d] = max(steps[d], counts[d][h])
		}
	}
	ub := cliqueOrder(other)
	for i, j := 0, len(other)-1; i < j; i, j = i+1, j-1 {
		other[i], other[j] = other[j], other[i]
	}
	ub = min(ub, cliqueOrder(other))
	w := 0
	for _, v := range steps {
		w += v
	}
	return min(w, ub)
}
func forcedTest(t *[4]triple, p int, r row, all []row) bool {
	must = r.s
	forceX, forceY = r.x, r.y
	defer func() { must = 0; override = nil }()
	need := bound - boundClique(all, must)
	v := tri
	for step := 0; step < rounds(); step++ {
		a, b, c, x, y, z := v[0], v[1], v[2], v[3], v[4], v[5]
		g, f, loss := layouts(t, v)
		var q [7]int
		use := 0
		for l, u := range g {
			q[l] = n - 2 - bits.OnesCount64(f[l])
			if l == 6 {
				q[l] -= loss
			}
			h := hazard(u, f[l], r.s, t)
			if q[l] > h {
				use |= 1 << l
				q[l] = h
			}
		}
		override = &q
		for _, pat := range []int{0, 64, 65, 66, 68, 72, 80, 96, 127} {
			if !envelope(t, g[:], &f, p, need, 0, pat|use, loss) {
				return false
			}
		}
		for pat := 0; pat < 1<<len(g); pat++ {
			if pat&use != 0 {
				continue
			}
			if !envelope(t, g[:], &f, p, need, 0, pat|use, loss) {
				return false
			}
		}
		v = [6]int{b, c, a, y, z, x}
	}
	return true
}
func refine(t *[4]triple, p, mask int) bool {
	forbid = [maxN][maxN]bool{}
	defer func() { forbid = [maxN][maxN]bool{} }()
	var all []row
	for d := 1; d <= walls; d++ {
		if d > 1 && mask>>(d-2)&1 == 0 {
			continue
		}
		for r := 0; r < d; r++ {
			for i := r; i <= p; i += d {
				S := index(i) | index(i+d)
				for j := i + 2*d; j < n; j += d {
					S |= index(j)
					if j >= p && legal(S, t) {
						if d > 1 {
							all = append(all, row{-d, -1, S})
						} else {
							all = append(all, row{i, j, S})
						}
					}
				}
			}
		}
	}
	for pass := 0; pass < 12; pass++ {
		var other []uint64
		for _, r := range all {
			if r.x < 0 {
				other = append(other, r.s)
			}
		}
		ub := cliqueOrder(other)
		for i, j := 0, len(other)-1; i < j; i, j = i+1, j-1 {
			other[i], other[j] = other[j], other[i]
		}
		ub = min(ub, cliqueOrder(other))
		need := bound - ub
		if !permitted(t, p, need) {
			return false
		}
		lost := make([]bool, len(all))
		v := tri
		for step := 0; step < rounds(); step++ {
			a, b, c, x, y, z := v[0], v[1], v[2], v[3], v[4], v[5]
			g, f, loss := layouts(t, v)
			for l, u := range g {
				best := 1000
				for _, pat := range []int{0, 64, 65, 66, 68, 72, 80, 96} {
					envelope(t, g[:], &f, p, 0, 0, pat|1<<l, loss)
					quota := n - 2 - bits.OnesCount64(f[l])
					if l == 6 {
						quota -= loss
					}
					best = min(best, lastValue-quota)
				}
				if best+n-2-bits.OnesCount64(f[l]) <= need {
					return false
				}
				if best < need {
					for i, r := range all {
						if !lost[i] && best+hazard(u, f[l], r.s, t) <= need {
							lost[i] = true
						}
					}
				}
			}
			v = [6]int{b, c, a, y, z, x}
		}
		any := false
		for _, b := range lost {
			if b {
				any = true
				break
			}
		}
		if !any {
			for i, r := range all {
				if !forcedTest(t, p, r, all) {
					lost[i] = true
				}
			}
		}
		fresh := all[:0]
		for i, r := range all {
			if !lost[i] {
				fresh = append(fresh, r)
			} else if r.x >= 0 {
				forbid[r.x][r.y] = true
			}
		}
		if len(fresh) == len(all) {
			return true
		}
		all = fresh
	}
	return true
}

func test(t [4]triple, g []group, base, mask int, ignore *[7]uint64) {
	st[0]++
	z := price(mask)
	need := bound - base - z
	if need >= capA[1] {
		return
	}
	st[1]++
	if single(t[0]) <= need || single(t[1]) <= need || single(t[2]) <= need || single(t[3]) <= need {
		return
	}
	st[2]++
	if kind >= 5 {
		var gross int
		X, Y, Z := t[0], t[1], t[2]
		i, j, k := &saved[X.x][X.y][X.z], &saved[Y.x][Y.y][Y.z], &saved[Z.x][Z.y][Z.z]
		for v := mask; v != 0; v &= v - 1 {
			d := bits.TrailingZeros(uint(v)) + 2
			gross += int(min(i[d], j[d], k[d]))
		}
		if gross+int(min(i[1], j[1], k[1]))+base <= bound {
			return
		}
	}
	// grid upper bound by counting all intervals meeting one of the supporting pairs
	for v := mask; v != 0; v &= v - 1 {
		d := 2 + bits.TrailingZeros(uint(v))
		cap := capA[d]
		w := 0
		for _, p := range g {
			x, y := p.x, p.y
			if y < x {
				x, y = y, x
			}
			if (y-x)%d == 0 {
				w += (x/d + 1) * ((n-1-y)/d + 1)
				if y-x == d {
					w--
				}
				if w >= cap {
					break
				}
			}
		}
		need += max(0, cap-w)
		if need >= capA[1] {
			return
		}
	}
	st[3]++
	// Exact bound on eligible intervals at each step (no cross-step compatibility needed)
	A := ordinary(&t)
	if A <= need {
		return
	}
	st[4]++
	need = bound - base - z
	for v := mask; v != 0; v &= v - 1 {
		d := 2 + bits.TrailingZeros(uint(v))
		need += capA[d] - regular(&t, d)
		if A <= need {
			return
		}
	}
	st[5]++
	// For every group, even before exclusions: an occupied ordinary interval of size L
	// containing a pair in that group costs at least L-2-ex(gap) in its crooked count.
	var bins [400]int
	var losses [maxN][maxN]int
	for i := 0; i < n; i++ {
		S := index(i)
		for j := i + 1; j < n; j++ {
			S |= index(j)
			if j <= i+1 || !legal(S, &t) {
				continue
			}
			fee := 0
			for l, p := range g {
				if contains(S, p.x, p.y) {
					q := &sums[p.x][p.y]
					fee += max(0, n-2-exempt[l]-q[i]-q[n]+q[j+1])
				}
			}
			bins[fee]++
			losses[i][j] = fee + 1
		}
	}
	l := 0
	possible := false
	for fee, num := range bins {
		l += num
		if min(A, l) > need+fee {
			possible = true
			break
		}
	}
	if !possible {
		return
	}
	st[6]++
	for p := 0; p < n; p++ {
		var val [400]int
		for i := 0; i <= p; i++ {
			for j := p; j < n; j++ {
				if fee := losses[i][j]; fee > 0 {
					val[fee-1]++
				}
			}
		}
		l = 0
		for fee, num := range val {
			l += num
			if l > need+fee {
				minv := global(&t, p, mask)
				if minv < 0 || !permitted(&t, p, minv) {
					break
				}
				st[7]++
				v := clique(&t, p, mask)
				if v > minv && !permitted(&t, p, v) {
					break
				}
				st[8]++
				if !refine(&t, p, mask) {
					break
				}
				st[9]++
				if st[9] < 301 {
					fmt.Println("left", n, tri, p, v, minv)
				}
				if l-need-fee > worst {
					worst = l - need - fee
					fmt.Println("gap", n, worst, t, base, p, A, need, fee, l, st)
				}
				return
			}
		}
	}
}

var exempt = [7]int{0, 1, 1, 2, 2, 2, 4}
var tally [maxN][maxN][maxN]int
var saved [maxN][maxN][maxN][27]int16

func enough(t triple, base int) bool {
	k := &tally[t.x][t.y][t.z]
	if *k == 0 {
		a := [4]triple{t, t, t, t}
		w := &saved[t.x][t.y][t.z]
		for d := 1; d <= walls; d++ {
			v := regular(&a, d)
			w[d] = int16(v)
			*k += v
			if d == 1 {
				one[t.x][t.y][t.z] = v + 1
			}
		}
	}
	return *k+base > bound
}
func small() {
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			for c := b + 1; c < n; c++ {
				// a,b,c are pairwise shared points. x opposite a, y opposite b, z opposite c.
				if a+c > n-1 {
					continue
				}
				ab, ac, bc := support[b-a], support[c-a], support[c-b]
				used := index(a) | index(b) | index(c)
				for x := 0; x < n; x++ {
					if used&index(x) != 0 {
						continue
					}
					tx := newT(b, c, x)
					if !enough(tx, 7*n-26) {
						continue
					}
					ax := support[abs(a-x)]
					for y := 0; y < n; y++ {
						if y == x || used&index(y) != 0 {
							continue
						}
						ty := newT(a, c, y)
						if !enough(ty, 7*n-26) {
							continue
						}
						mask := ab | ac | bc | ax | support[abs(b-y)]
						for z := 0; z < n; z++ {
							if z == x || z == y || used&index(z) != 0 {
								continue
							}
							tz := newT(a, b, z)
							if !enough(tz, 7*n-26) {
								continue
							}
							// Seven groups. Last group necessarily contains x,y,z; use x,y as supporting pair.
							tri = [6]int{a, b, c, x, y, z}
							test([4]triple{tx, ty, tz, tx}, []group{{a, b}, {a, c}, {b, c}, {a, x}, {b, y}, {c, z}, {x, y}}, 7*n-26,
								mask|support[abs(c-z)]|support[gcd(abs(x-y), abs(x-z))], &[7]uint64{0, index(b), index(a), index(b) | index(c), index(a) | index(c), index(a) | index(b), used})
						}
					}
				}
			}
		}
	}
}
func other() {
	kind = 4
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			for c := b + 1; c < n; c++ {
				for d := c + 1; d < n; d++ {
					if a+d > n-1 {
						break
					}
					t := [4]triple{{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}}
					tri = [6]int{a, b, c, d, d, d}
					g, f, _ := layouts(&t, tri)
					test(t, g, 6*n-20, support[b-a]|support[c-a]|support[c-b]|support[d-a]|support[d-b]|support[d-c], &f)
				}
			}
		}
	}
	kind = 2
	bound--
	for b := 0; b < n; b++ {
		for c := b + 1; c < n; c++ {
			if b+c > n-1 {
				break
			}
			for a := 0; a < n; a++ {
				if a == b || a == c {
					continue
				}
				if !enough(triple{b, c, c}, 5*n-16) {
					continue
				}
				used := index(a) | index(b) | index(c)
				m := support[abs(a-b)] | support[abs(a-c)] | support[c-b]
				for y := 0; y < n; y++ {
					if used&index(y) != 0 {
						continue
					}
					for z := 0; z < n; z++ {
						if used&index(z) != 0 {
							continue
						}
						tri = [6]int{a, b, c, -1, y, z}
						t := [4]triple{{b, c, c}, newT(a, c, y), newT(a, b, z), {b, c, c}}
						g, f, _ := layouts(&t, tri)
						test(t, g, 5*n-16, m|support[abs(b-y)]|support[abs(c-z)], &f)
					}
				}
			}
		}
	}
	bound++
	kind = 5
	exempt[6] = 3
	for a := 0; a < n; a++ {
		for b := a + 1; b < n; b++ {
			if a+b > n-1 {
				break
			}
			for c := 0; c < n; c++ {
				if c == a || c == b {
					continue
				}
				for d := c + 1; d < n; d++ {
					if d == a || d == b || !enough(newT(b, c, d), 7*n-25) || !enough(newT(a, c, d), 7*n-25) {
						continue
					}
					used := index(a) | index(b) | index(c) | index(d)
					for z := 0; z < n; z++ {
						if used&index(z) != 0 {
							continue
						}
						if !enough(newT(a, b, z), 7*n-25) {
							continue
						}
						tri = [6]int{a, b, c, d, d, z}
						t := [4]triple{newT(b, c, d), newT(a, c, d), newT(a, b, z), newT(b, c, d)}
						g, f, _ := layouts(&t, tri)
						test(t, g, 7*n-25, support[b-a]|support[abs(a-c)]|support[abs(b-c)]|support[abs(a-d)]|support[abs(b-d)]|support[abs(c-z)]|support[abs(d-z)], &f)
					}
				}
			}
		}
	}
	kind = 6
	exempt[6] = 4
}
func main() {
	for _, f := range os.Args[1:] {
		n, _ = strconv.Atoi(f)
		if n < 21 || n > 51 {
			panic("range")
		}
		setup()
		tally = [maxN][maxN][maxN]int{}
		st = [12]int64{}
		one = [maxN][maxN][maxN]int{}
		worst = 0
		t := time.Now()
		other()
		kind = 6
		fmt.Println("aux", n, worst, st, time.Since(t))
		small()
		fmt.Println("result", n, worst, st, time.Since(t))
		if worst != 0 || st[9] != 0 {
			panic("unresolved positions")
		}
	}
}
