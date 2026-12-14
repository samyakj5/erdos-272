package main

import "slices"

// Every candidate of a fixed step lies in a single residue class.
// base counts the largest class before imposing a test row.
type level struct {
	through, positive []W
	other             [][]W
	base, avoid       int
}
type pair struct{ x, y int }

var cells [X]level
var costs tab
var stepBase, sep, ordArea, exFull int
var reg graph
var grid []pair
var nearCore W
var profileReady bool
var apRows [][]W
var ptab [X][X][X]int
var edgeMax [4 * X]int

func registerStep(d int, k *level) {
	lim := min(len(k.through), k.base-k.avoid)
	if lim <= 0 {
		return
	}
	var list []pair
	for i := c % d; i < n; i += d {
		if i == c {
			continue
		}
		for j := i + d; j < n; j += d {
			if j == c || gcd(i-c, j-c) != d {
				continue
			}
			list = append(list, pair{i, j})
		}
	}
	// Register exterior labels first. Any matching gives a valid bound.
	slices.SortStableFunc(list, func(x, y pair) int {
		return max(c-y.x, y.y-c) - max(c-x.x, x.y-c)
	})
	P := make([]int, len(k.through))
	seen := make([]int, len(P))
	var aug func(int, int) bool
	aug = func(t, mark int) bool {
		e := list[t-1]
		z := bit(e.x) | bit(e.y)
		for i, w := range k.through {
			if z&w != z || seen[i] == mark {
				continue
			}
			seen[i] = mark
			if P[i] == 0 || aug(P[i], mark) {
				P[i] = t
				return true
			}
		}
		return false
	}
	for i, e := range list {
		if aug(i+1, i+1) {
			grid = append(grid, e)
			store(e.x, e.y, 1, &reg)
			lim--
			if lim == 0 {
				break
			}
		}
	}
}
func sepMax() int {
	best := 0
	for e := 0; e <= min(v, (N-c)/h); e++ {
		var extra vec
		sum := 0
		for d := 2; 2*d < n; d++ {
			q := &cells[d]
			k := 0
			if d <= e {
				k = len(q.positive)
			}
			for _, w := range q.through {
				if e == 0 || last(w)-c >= d*(e/gcd(e, d)) {
					k++
				}
			}
			sum += k
			extra[d] = q.avoid - k
		}
		for _, m := range power {
			if m&bit(e) != 0 {
				continue
			}
			g := sum
			for z := m; z != 0; z &= z - 1 {
				g += extra[first(z)]
			}
			best = max(best, g)
		}
	}
	return stepBase - best
}
func lower(n, h, c, p int) {
	stepBase = 0
	grid = nil
	reg = graph{}
	for d := 2; 2*d < n; d++ {
		g := level{}
		for k := 0; k < d; k++ {
			var L []W
			for i := k; i <= p && i+2*d < n; i += d {
				w := bit(i) | bit(i+d)
				for j := i + 2*d; j < n; j += d {
					w |= bit(j)
					if j < p {
						continue
					}
					if w&bit(c) != 0 {
						g.through = append(g.through, w)
					} else if j-i >= (h-1)*d {
						if k == c%d {
							g.positive = append(g.positive, w)
						} else {
							L = append(L, w)
						}
					}
				}
			}
			if len(L) > 0 {
				g.other = append(g.other, L)
				g.avoid = max(g.avoid, len(L))
			}
		}
		g.base = max(g.avoid, len(g.through)+len(g.positive))
		cells[d] = g
		stepBase += g.base
		registerStep(d, &g)
	}
	sep = sepMax()
}

// Minimum number of missing nonordinary candidates, counting against the
// best residue at each step. The tested set need not be a progression.
func loss(z W) int {
	t := stepBase
	for d := 2; 2*d < n; d++ {
		g := &cells[d]
		top := 0
		for _, m := range g.through {
			if ap(z & m) {
				top++
			}
		}
		for _, m := range g.positive {
			if ap(z & m) {
				top++
			}
		}
		for _, row := range g.other {
			if len(row) <= top {
				continue
			}
			a := 0
			for _, m := range row {
				if ap(z & m) {
					a++
				}
			}
			top = max(top, a)
		}
		t -= top
	}
	return t
}
func activated(c0, p0 int) {
	c = c0
	p = p0
	v = p - c
	costs = tab{}
	nearCore = bit(c)
	for i := 0; i <= p; i++ {
		for j := p; j < n; j++ {
			costs[i+1][j+1] = costs[i+1][j] + costs[i][j+1] - costs[i][j] + ind(j-i >= 2 && (i <= c || j-i+1 >= h))
		}
	}
	ordArea = costs[p+1][n]
	for x := 0; x < n; x++ {
		for y := x + 1; y < n; y++ {
			extra[x][y] = allowed(x, y, bit(c))
			for z := 0; z < n; z++ {
				ptab[x][y][z+1] = ptab[x][y][z] + width[gcd(x-y, x-z)]
			}
		}
	}
	lower(n, h, c, p)
	initExceptions()
	for u := lo; u <= 4*m-4; u++ {
		edgeMax[u] = edge(u)
	}
	profileReady = false
	jointReady = false
	apRows = make([][]W, n)
}

// The largest possible neighborhood avoiding both c and x, restricted
// to a mask of labels, lies in a c,x-free run of an integer progression.
func tracks(x int) []W {
	if apRows[x] != nil {
		return apRows[x]
	}
	var out []W
	for d := 1; d < n; d++ {
		for a := 0; a < d; a++ {
			z := W(0)
			for y := a; y < n; y += d {
				if y == c || y == x {
					if z != 0 {
						out = append(out, z)
					}
					z = 0
				} else {
					z |= bit(y)
				}
			}
			if z != 0 {
				out = append(out, z)
			}
		}
	}
	var best []W
outer:
	for _, z := range out {
		for _, w := range best {
			if z&^w == 0 {
				continue outer
			}
		}
		best = append(best, z)
	}
	apRows[x] = best
	return best
}
func apDegree(x int, a W) int {
	best := 0
	k := card(a)
	if k < 2 {
		return k
	}
	for _, w := range tracks(x) {
		best = max(best, card(w&a))
		if best == k {
			break
		}
	}
	return best
}

type rect struct{ a, A, b, B int }

// Cancellations are counted relative to the union I of all ordinary
// intervals through c. If I is nonempty it begins at L. If I is empty
// use t=-1. The union of all ordinary members is [L,R], or R<0.
type Figure struct {
	started, checked       bool
	covers                 []cover
	free                   bool
	L, R, t                int
	I, J                   W
	a, r, w, k, exc, score int
}

func area(a, A, b, B int) int {
	if A < a || B < b {
		return 0
	}
	return costs[A+1][B+1] - costs[a][B+1] - costs[A+1][b] + costs[a][b]
}
func (g *Figure) cells(a, A, b, B int) int {
	a = max(a, g.L)
	B = min(B, g.R)
	if a > A || B < b {
		return 0
	}
	if g.t == g.R || a > c {
		return area(a, A, b, B)
	}
	return area(a, min(A, c), b, min(B, g.t)) + area(max(a, c+1), A, b, B)
}
func figure(l, r, t int) Figure {
	var f Figure
	f.L = l
	f.R = r
	f.t = t
	f.J = rangeW(l, r)
	if t >= 0 {
		f.I = rangeW(l, t)
	}
	f.w = N - max(0, card(f.I)-1)
	f.score = f.cells(0, p, p, N)
	f.a = B - stepBase - f.score
	f.r = star(min(f.w, h))
	for _, q := range grid {
		if f.I&(bit(q.x)|bit(q.y)) != (bit(q.x) | bit(q.y)) {
			f.k++
		}
	}
	return f
}
func (g *Figure) admits(z W) bool {
	if g.R < 0 || g.free && g.t < 0 {
		return true
	}
	if z&g.J == 0 || g.t >= 0 && z&g.I == 0 || !g.free && g.t < g.R && z&rangeW(c+1, g.R) == 0 {
		return false
	}
	end := g.R
	if g.free {
		end = g.t
	}
	for _, w := range []W{rangeW(g.L, p), rangeW(p, end), rangeW(c, g.t)} {
		if w&z != 0 && !ap(w&z) {
			return false
		}
	}
	return true
}

type toll struct {
	r [4]rect
	z int
}

func (t *toll) add(a, A, b, B int) {
	if a <= A && b <= B {
		t.r[t.z] = rect{a, A, b, B}
		t.z++
	}
}
func charge(z W) toll {
	var t toll
	// Empty cells lie between the two points adjacent to the pivot.
	if z&bit(p) == 0 {
		t.add(last(z&rangeW(0, p))+1, p, p, first(z&rangeW(p, N))-1)
	}
	if ap(z) {
		return t
	}
	a := first(z)
	z &= z - 1
	b := first(z)
	z &= z - 1
	at := 0
	for z != 0 {
		e := first(z)
		z &= z - 1
		if b-a != e-b {
			t.add(at, min(p, a), max(p, e), N)
			at = min(p, a) + 1
		}
		a, b = b, e
	}
	return t
}
func (g *Figure) price(t *toll) int {
	z := 0
	for _, q := range t.r[:t.z] {
		z += g.cells(q.a, q.A, q.b, q.B)
	}
	return z
}
func (g *Figure) permitted(z W, t *toll, fee, ord, total int) bool {
	if fee > feeCap || fee > total || !g.admits(z) {
		return false
	}
	d := g.price(t)
	if selected != nil {
		if z != selected.S && !ap(z&selected.S) {
			return false
		}
		q := selected.t
		d += selected.ord
		for _, i := range t.r[:t.z] {
			for _, j := range q.r[:q.z] {
				d -= g.cells(max(i.a, j.a), min(i.A, j.A), max(i.b, j.b), min(i.B, j.B))
			}
		}
	}
	return d <= ord && d+fee <= total && (selected == nil || jointlyPermitted(z))
}

type exception struct {
	z, a W
	kind int
}

var exceptions []exception

func initExceptions() {
	exceptions = nil
	for d := -N; d <= N; d++ {
		if d == 0 {
			continue
		}
		for _, q := range [][]int{{0, 1, 2, -2}, {0, 1, 2, 4}, {0, 1, 2, 3, 4, 6}} {
			z := W(0)
			for _, i := range q {
				j := c + i*d
				if j < 0 || j > N {
					z = 0
					break
				}
				z |= bit(j)
			}
			if z != 0 && first(z) <= p && last(z) >= p {
				exceptions = append(exceptions, exception{z, bit(c+d) | bit(c+q[len(q)-1]*d), ind(q[len(q)-1] > 0) * d})
			}
		}
	}
	exFull = 0
	var memo [2 * X]bool
	for _, q := range exceptions {

		if q.kind == 0 || !memo[N+q.kind] {
			exFull++
		}
		memo[N+q.kind] = true
	}
}
func (g *Figure) costE() int {
	var memo [2 * X]bool
	t := 0
	for _, q := range exceptions {
		if q.a&^g.I == 0 || !g.admits(q.z) {
			continue
		}
		if q.kind == 0 || !memo[N+q.kind] {
			t++
		}
		memo[N+q.kind] = true
	}
	return t
}
