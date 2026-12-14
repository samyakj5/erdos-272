package main

type price struct {
	x, y, lo, hi int
	omit         [4]W
	fee          [4]int
}
type support []price

func makePrice(a *Prices, g *Figure, x, y int, omit [4]W) price {
	if y < x {
		x, y = y, x
	}
	u := price{x: x, y: y, lo: n, hi: -1, omit: omit}
	for k, z := range omit {
		u.fee[k] = a.quote(x, y, z)
		if z == 0 {
			u.fee[k] = a.V[x][y]
		}
	}
	if y <= p && g.R >= 0 {
		u.lo = g.L
		u.hi = p
	}
	if x >= p && g.R >= 0 {
		u.lo = p
		u.hi = g.R
	}
	if x >= c && y <= g.t {
		u.lo = min(u.lo, c)
		u.hi = max(u.hi, g.t)
	}
	return u
}
func (h *price) bound(i, j int, fee *[4]int) {
	*fee = h.fee
	if h.x < i || h.y > j {
		return
	}
	i = min(h.lo, i)
	j = max(h.hi, j)
	s := ptab[h.x][h.y][n] - ptab[h.x][h.y][j+1] + ptab[h.x][h.y][i] - ind(c < i || c > j)
	out := all &^ rangeW(i, j)
	for k := 0; k < 4; k++ {
		fee[k] = min(fee[k], s-card(h.omit[k]&out))
	}
}
func (P support) bound(i, j int) int {
	var q, tot [4]int
	for r := range P {
		P[r].bound(i, j, &q)
		for k := 0; k < 4; k++ {
			tot[k] += q[k]
		}
	}
	return min(tot[0], tot[1], tot[2], tot[3])
}
func (a *Prices) parts(g *Figure, t, r, k *choice) support {
	x, y, i, j := t.x, t.y, r.x, r.y
	makep := func(x, y int, v [4]W) price {
		return makePrice(a, g, x, y, v)
	}
	if i == j {
		return support{makep(x, i, [4]W{0, bit(y)}), makep(y, i, [4]W{bit(x)})}
	}
	if k != nil {
		z := r.y
		return support{makep(x, y, [4]W{0, bit(z), bit(z)}),
			makep(x, z, [4]W{bit(y), 0, bit(y)}), makep(y, z, [4]W{bit(x), bit(x), 0})}
	}
	return support{makep(x, i, [4]W{0, bit(j), bit(y), bit(y) | bit(j)}),
		makep(x, j, [4]W{bit(i), 0, bit(i) | bit(y), bit(y)}),
		makep(y, i, [4]W{bit(x), bit(x) | bit(j), 0, bit(j)}),
		makep(y, j, [4]W{bit(x) | bit(i), bit(x), bit(i), 0})}
}
func (t *choice) rejects(i, j int) bool {
	return t != nil && (i <= t.A && j >= t.B || i >= t.U && j <= t.V)
}

// Every actual ordinary interval yields upper bounds for every first-hit
// class. A cell which would force too small a total must be absent.
func (a *Prices) tests(g *Figure, t, r, k *choice, cap, floor, total int, seen *line) {
	if cap < floor || g.joint(t, r, k)+sep > total || simultaneous(t, r, k) > sep {
		return
	}
	P := a.parts(g, t, r, k)
	var bad line
	left, right, through := 0, 0, 0
	for i := 0; i <= p; i++ {
		for j := p; j < n; j++ {
			if g.cells(i, i, j, j) == 0 {
				continue
			}
			if t.rejects(i, j) || r.rejects(i, j) || k.rejects(i, j) {
				bad[0]++
				continue
			}
			z := min(cap, P.bound(i, j))
			bad[z]++
			if i == g.L {
				left = max(left, z)
			}
			if j == g.R {
				right = max(right, z)
			}
			if i <= c && j == g.t {
				through = max(through, z)
			}
		}
	}
	if g.R >= 0 {
		cap = min(cap, left, right)
	}
	if g.t >= 0 {
		cap = min(cap, through)
	}
	taken := sep
	for u := 1; u <= cap; u++ {
		taken += bad[u-1]
		if u >= floor {
			seen[u] = min(seen[u], taken)
		}
	}
}
func (a *Prices) barriers(g *Figure, floor, high, total int, state *line) {
	var seen line
	for u := floor; u <= high; u++ {
		seen[u] = 4 * n * n
	}
	var edges []*choice
	for x := 0; x < n; x++ {
		for G := a.link[x] &^ rangeW(0, x); G != 0; G &= G - 1 {
			y := first(G)
			t := &match[x][y]
			for z := a.pair &^ (bit(x) | bit(y)); z != 0; z &= z - 1 {
				j := first(z)
				a.tests(g, t, &match[j][j], nil, min(high, 2*m-1), floor, total, &seen)
			}
			for z := a.link[x] & a.link[y] &^ rangeW(0, y); z != 0; z &= z - 1 {
				j := first(z)
				a.tests(g, t, &match[x][j], &match[y][j], min(high, a.triangle(x, y, j)), floor, total, &seen)
			}
			for _, r := range edges {
				i, j := r.x, r.y
				if i == x || i == y || j == x || j == y {
					continue
				}
				a.tests(g, t, r, nil, min(high, a.block(i, j, x, y)), floor, total, &seen)
			}
			edges = append(edges, t)
		}
	}
	for u := floor; u <= high; u++ {
		if seen[u] > state[u] {
			state[u] = -1
		}
	}
}
