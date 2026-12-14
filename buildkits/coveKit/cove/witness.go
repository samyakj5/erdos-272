package main

// A shortest avoiding row has exactly h positions and spans the
// pivot. On each half of the ordinary extent its trace is an AP.
type cover struct {
	S        W
	fee, ord int
	t        toll
}

func pieces(L, R int) []W {
	out := []W{0}
	for i := L; i <= R; i++ {
		if i == c {
			continue
		}
		out = append(out, bit(i))
		for d := 1; i+d <= R; d++ {
			z := bit(i)
			for j := i + d; j <= R && j != c && card(z) < h; j += d {
				z |= bit(j)
				out = append(out, z)
			}
		}
	}
	return out
}
func ways(a, b int) int {
	if a < b || b < 0 {
		return 0
	}
	r := 1
	for i := 1; i <= b; i++ {
		r = r * (a + 1 - i) / i
	}
	return r
}
func (g *Figure) prepare() {
	if g.started {
		return
	}
	g.started = true
	if g.R < 0 {
		return
	}
	Y := all &^ g.J &^ bit(c)
	L1, R1 := pieces(g.L, p), pieces(p+1, g.R)
	total := 0
	for _, x := range L1 {
		for _, y := range R1 {
			total += ways(card(Y), h-card(x)-card(y))
			if total > 4000000 {
				return
			}
		}
	}
	g.checked = true
	var complete func(W, W, int, int)
	complete = func(s, avail W, left, ord int) {
		if left == 0 {
			if first(s) <= p && last(s) >= p {
				g.covers = append(g.covers, cover{s, loss(s), ord, charge(s & g.J)})
			}
			return
		}
		for avail != 0 && card(avail) >= left {
			z := avail & -avail
			avail &^= z
			complete(s|z, avail, left-1, ord)
		}
	}
	for _, x := range L1 {
		for _, y := range R1 {
			s := x | y
			j := h - card(s)
			if j < 0 || j > card(Y) || !g.admits(s) {
				continue
			}
			t := charge(s)
			complete(s, Y, j, g.price(&t))
		}
	}
}

// Keep only allocations whose first hits may be taken on a cover of
// cardinality h. Upper bounds on edge counts may also use this cover.
func (a *Prices) covers(g *Figure, low, high, total int, state *line, normal bool) {
	g.prepare()
	if !g.checked {
		return
	}
	var opt line
	for i := low; i <= high; i++ {
		opt[i] = -1
	}
	x := star(g.w)
	K := max(sep, g.k)
	missing := 0
	for i := low; i <= high; i++ {
		if state[i] >= sep {
			missing++
		}
	}
	for _, Y := range g.covers {
		if selected != nil && selected.S != Y.S {
			continue
		}
		z := Y.S
		if Y.fee > sep || Y.ord+sep > total {
			continue
		}
		chosen := *a
		var outside, erased graph
		for i := 0; i < n; i++ {
			if z&bit(i) == 0 {
				chosen.stroke[i] &= z
			}
			outside[i] = chosen.stroke[i]
			if g.I&bit(i) != 0 {
				outside[i] &^= g.I
			}
			erased[i] = outside[i] &^ reg[i]
		}
		b := chosen.T(chosen.stroke, normal)
		tout, tcl := chosen.T(outside, normal), chosen.T(erased, normal)
		e, o := chosen.bills(g, normal, false, z)
		ec, oc := chosen.bills(g, normal, true, z)
		for u := low; u <= high; u++ {
			if state[u] < sep+Y.ord || opt[u] >= state[u] {
				continue
			}
			t := min(b, edgeMax[u])
			q := ind(a.pair&z != 0 && u <= 2*m-1)
			need := g.a - q + 1 - u
			if need+sep > g.r || 2*need+sep > x+g.exc+min(t, tout)-K || 2*need > x+g.exc+min(t, tcl)-g.k {
				continue
			}
			d := min(state[u], H-need, x+exFull+t-K-2*need, min(e+t, o)/2-need, min(ec+t, oc)-2*need)
			if d < sep+Y.ord {
				continue
			}
			opt[u] = max(opt[u], d)
			if opt[u] == state[u] {
				missing--
			}
		}
		if missing == 0 {
			return
		}
	}
	for u := low; u <= high; u++ {
		state[u] = opt[u]
	}
}

var eligibleRows [X]level
var feeSlack int

func setLimit(Y *cover) {
	selected = Y
	feeSlack = sep
	for d := 2; 2*d < n; d++ {
		orig := &cells[d]
		q := level{}
		for _, z := range orig.through {
			if ap(z & Y.S) {
				q.through = append(q.through, z)
			}
		}
		for _, z := range orig.positive {
			if ap(z & Y.S) {
				q.through = append(q.through, z)
			}
		}
		q.base = len(q.through)
		for _, row := range orig.other {
			sub := []W{}
			for _, z := range row {
				if ap(z & Y.S) {
					sub = append(sub, z)
				}
			}
			if len(sub) > 0 {
				q.other = append(q.other, sub)
				q.base = max(q.base, len(sub))
			}
		}
		feeSlack -= orig.base - q.base
		eligibleRows[d] = q
	}
	if feeSlack != sep-Y.fee {
		panic("inconsistent fee")
	}
}
func jointlyPermitted(z W) bool {
	t := feeSlack
	for d := 2; 2*d < n; d++ {
		q := &eligibleRows[d]
		top := 0
		for _, w := range q.through {
			if ap(w & z) {
				top++
			}
		}
		for _, row := range q.other {
			if len(row) <= top {
				continue
			}
			s := 0
			for _, w := range row {
				if ap(w & z) {
					s++
				}
			}
			top = max(top, s)
		}
		t -= q.base - top
		if t < 0 {
			return false
		}
	}
	return true
}
