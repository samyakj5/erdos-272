package main

type choice struct {
	x, y, A, B, U, V int
	rows             []W
	cost             int
}

var match [X][X]choice
var group []int
var groupEnd vec
var jointReady bool

func initMatch() {
	if jointReady {
		return
	}
	jointReady = true
	var words int
	group = nil
	for d := 2; 2*d < n; d++ {
		g := cells[d]
		if q := len(g.through) + len(g.positive); q > 0 {
			words += (q + 63) / 64
			group = append(group, words)
		}
		for _, row := range g.other {
			words += (len(row) + 63) / 64
			group = append(group, words)
		}
		groupEnd[d] = len(group)
	}
	for x := 0; x < n; x++ {
		if x == c {
			continue
		}
		for y := x; y < n; y++ {
			if y == c || y < p && p != c {
				continue
			}
			t := &forced[x][y]
			z := t.z
			q := choice{x: x, y: y, A: -1, B: N + 1, U: c + 1, V: N}
			if !ap(z) {
				q.A = min(c, x)
				q.B = max(p, y)
			}
			if z&bit(p) != 0 && p != c || c == p {
				q.U = p + 1
			} else {
				q.U = 1 + max(c, last(z&rangeW(0, p)))
				q.V = first(z&rangeW(p, N)) - 1
			}
			q.rows = make([]W, words)
			pos := 0
			for d := 2; 2*d < n; d++ {
				k := cells[d]
				for _, a := range k.through {
					if ap(a & z) {
						q.rows[pos/64] |= bit(pos % 64)
					}
					pos++
				}
				for _, a := range k.positive {
					if ap(a & z) {
						q.rows[pos/64] |= bit(pos % 64)
					}
					pos++
				}
				pos = (pos + 63) &^ 63
				for _, row := range k.other {
					for _, a := range row {
						if ap(a & z) {
							q.rows[pos/64] |= bit(pos % 64)
						}
						pos++
					}
					pos = (pos + 63) &^ 63
				}
			}
			if pos/64 != words {
				panic("offset")
			}
			match[x][y] = q
		}
	}
}

// Total incompatible nonunit intervals at best fixed residue for
// a pair or triple of mandatory short rows.
func simultaneous(a, b, k *choice) int {
	i, j, t := 0, 0, stepBase
	for d := 2; 2*d < n; d++ {
		best := 0
		for ; i < groupEnd[d]; i++ {
			v := 0
			for ; j < group[i]; j++ {
				z := a.rows[j] & b.rows[j]
				if k != nil {
					z &= k.rows[j]
				}
				v += card(z)
			}
			best = max(best, v)
		}
		t -= best
	}
	if t > feeCap {
		return 4 * n * n
	}
	return max(t, sep)
}
func (g *Figure) lost(a, b *choice) int {
	return g.cells(0, min(a.A, b.A), max(a.B, b.B), N) + g.cells(max(a.U, b.U), p, p, min(a.V, b.V))
}
func (g *Figure) joint(a, b, k *choice) int {
	t := a.cost + b.cost - g.lost(a, b)
	if k != nil {
		t += k.cost - g.lost(a, k) - g.lost(b, k)
		t += g.cells(0, min(a.A, b.A, k.A), max(a.B, b.B, k.B), N) + g.cells(max(a.U, b.U, k.U), p, p, min(a.V, b.V, k.V))
	}
	return t
}
func (a *Prices) block(i, j, x, y int) int {
	a0, a1, b0, b1 := a.V[i][x], a.V[i][y], a.V[j][x], a.V[j][y]
	t := min(a0+a1+b0+b1, 3*m-4+min(a0, a1, b0, b1))
	u := a.quote(i, y, bit(x))
	v := a.quote(j, x, bit(i))
	t = min(t, a0+u+v+a.quote(j, y, bit(i)|bit(x)))
	w := a.quote(i, x, bit(y))
	r := a.quote(j, y, bit(i))
	t = min(t, a1+w+r+a.quote(j, x, bit(i)|bit(y)))
	t = min(t, b0+a.quote(j, y, bit(x))+a.quote(i, x, bit(j))+a.quote(i, y, bit(j)|bit(x)))
	t = min(t, b1+a.quote(j, x, bit(y))+a.quote(i, y, bit(j))+a.quote(i, x, bit(j)|bit(y)))
	return t
}
func (a *Prices) triangle(i, j, k int) int {
	x := a.quote(i, j, bit(k))
	y := a.quote(i, k, bit(j))
	z := a.quote(j, k, bit(i))
	return x + y + z + min(a.V[i][j]-x, a.V[i][k]-y, a.V[j][k]-z)
}

type line = [4 * X]int

func (a *Prices) joint(g *Figure, floor, high int, d *line) int {
	initMatch()
	var A, B []*choice
	for x := 0; x < n; x++ {
		if a.pair&bit(x) != 0 {
			v := &match[x][x]
			v.cost = g.lost(v, v)
			B = append(B, v)
		}
		for row := a.link[x] &^ rangeW(0, x); row != 0; row &= row - 1 {
			y := first(row)
			v := &match[x][y]
			v.cost = g.lost(v, v)
			A = append(A, v)
		}
	}
	var need, minimum line
	w := -1
	for j := 0; j <= high; j++ {
		if j >= floor && d[j] >= sep {
			w = max(w, d[j])
		}
		need[j] = w
		minimum[j] = n * n * 4
	}
	cap := 0
	add := func(u int, i, j, k *choice) {
		u = min(high, u)
		if u < floor {
			return
		}
		t := g.joint(i, j, k)
		if t+sep > need[u] || t+sep >= minimum[u] {
			return
		}
		t += simultaneous(i, j, k)
		if t > need[u] || t >= minimum[u] {
			return
		}
		minimum[u] = t
		cap = max(cap, u)
	}
	for ix, t := range A {
		x, y := t.x, t.y
		for _, r := range B {
			z := r.x
			if z == x || z == y {
				continue
			}
			u := min(a.V[x][z]+a.quote(y, z, bit(x)), a.V[y][z]+a.quote(x, z, bit(y)))
			add(u, t, r, nil)
		}
		for mask := a.link[x] & a.link[y] &^ rangeW(0, y); mask != 0; mask &= mask - 1 {
			z := first(mask)
			add(a.triangle(x, y, z), t, &match[x][z], &match[y][z])
		}
		for _, r := range A[:ix] {
			i, j := r.x, r.y
			if i == x || i == y || j == x || j == y {
				continue
			}
			u := min(high, a.V[i][x]+a.V[i][y]+a.V[j][x]+a.V[j][y])
			if u < floor || need[u] < sep+max(t.cost, r.cost) {
				continue
			}
			add(a.block(i, j, x, y), t, r, nil)
		}
	}
	low := high + 1
	q := 4 * n * n
	for u := high; u >= floor; u-- {
		q = min(q, minimum[u])
		if q <= d[u] {
			low = u
		} else {
			d[u] = -1
		}
	}
	if cap < low {
		return high + 1
	}
	return low
}
