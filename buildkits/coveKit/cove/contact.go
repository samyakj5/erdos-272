package main

// Refinement of the contact lemma. The pivot is strictly to the right
// of c. Missing pivot cells are counted on the actual ordinary rectangle.
// The unit of every entry below is one half-row.
func (a *Prices) contact(g *Figure, ord int, erase bool) int {
	if p == c {
		panic("contact")
	}
	var weight, eligible, charged, forced tab
	for i := 0; i <= p; i++ {
		for j := p; j < n; j++ {
			eligible[i][j] = g.cells(i, i, j, j)
			forced[i][j] = ind(g.cells(0, i, j, N) > ord ||
				(i >= c && j <= g.t) || (i >= g.L && j == p && g.R >= 0) || (i == p && j <= g.R))
		}
	}
	// Rows through the pivot.
	mark := (a.full[p] | a.stroke[p]) &^ g.I
	if erase {
		mark &^= reg[p]
	}
	rp := min(2*(n-2), n-2+tax[c][p]+card(mark))
	if g.t >= 0 {
		rp = min(rp, 2*(ptab[c][p][n]-ptab[c][p][g.t+1]+ptab[c][p][g.L]))
	}

	// Unspanned gap a,b. A paid label is its open interval. A
	// registered pair may instead be paid for by the nonunit deficit.
	for x := c + 1; x < p; x++ {
		for y := p + 1; y < n; y++ {
			if y <= g.t || 2*x == c+y || erase && reg[x]&bit(y) != 0 {
				continue
			}
			debt := g.cells(x+1, p, p, y-1) + g.cells(0, c, y, N)
			if debt > ord || (g.R >= 0 && x < g.L && y > g.R) {
				continue
			}
			if eligible[x+1][y-1] > 0 {
				charged[x+1][y-1] = 1
			} else {
				rp += 2
			}
		}
	}
	// Gap x,y of step d spanned with the centre, including x=c.
	for d := 2; d <= N-c; d++ {
		x := c + (p-c)/d*d
		y := x + d
		if x == p || y > N {
			continue
		}
		bare := g.cells(x+1, p, p, y-1)
		if bare > ord || (g.R >= 0 && x < g.L && y > g.R) {
			continue
		}
		for z := 0; z < n; z++ {
			if z >= x && z <= y || z == c-d || z == y+d || z >= c && z < x && (z-c)%d == 0 {
				continue
			}
			i, j, v := z, y, y
			if z > y {
				i, j = x, z
				if x > c {
					v = x
				}
			}
			if forced[i][j] != 0 || bare+g.cells(0, i, j, N) > ord {
				continue
			}
			// If the indicated pair is unspanned, singleton extra
			// positions must have appeared in the mark or edge list.
			bill := 2
			if x == c || gcd(v-c, z-c) <= d {
				if erase && reg[v]&bit(z) != 0 {
					continue
				}
				if a.full[v]&bit(z) == 0 && (x != c || a.stroke[v]&bit(z) == 0) {
					bill = 1
				}
			}
			weight[i][j] += bill
		}
	}

	// Pay for a suffix of cells on each row, with weakly increasing
	// start columns. Four coefficient units equal one half-row.
	const inf = 1000000
	best := inf
	for _, k := range []int{0, 1, 2, 4, 6, 8, 12, 16, 24, 32, 64} {
		var V [X + 1]int
		for i := 0; i <= p; i++ {
			peak, total := -inf, 0
			for j := p; j <= n; j++ {
				peak = max(peak, V[j])
				V[j] = peak
			}
			for j := N; j >= p; j-- {
				if forced[i][j] != 0 {
					V[j] = -inf
					continue
				}
				total += 4*weight[i][j] - (k+8*(1-charged[i][j]))*eligible[i][j]
				V[j] += total
			}
		}
		w := V[n]
		for j := p; j < n; j++ {
			w = max(w, V[j])
		}
		best = min(best, w+k*ord)
	}
	return 4*rp + best
}
func (a *Prices) gap(g *Figure, lo, hi int, state *line) {
	if c == p {
		return
	}
	cache := map[int]int{}
	for u := hi; u >= lo; u-- {
		if state[u] < sep {
			continue
		}
		ord := state[u] - sep
		b, ok := cache[ord]
		if !ok {
			b = min(a.contact(g, ord, false)-8*sep, a.contact(g, ord, true))
			cache[ord] = b
		}
		q := ind(a.pair != 0 && u <= 2*m-1)
		if b < 8*(g.a-q+1-u) {
			state[u] = -1
		}
	}
}
