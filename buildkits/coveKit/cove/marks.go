package main

import "slices"

type cand struct {
	z, core  W
	tip, fee int
	ord      toll
}

var forced [X][X]cand
var Bmark, Cmark []cand

func candidate(z, core W, j int) cand {
	return cand{z, core, j, loss(z), charge(z)}
}
func initRecords() {
	if profileReady {
		return
	}
	profileReady = true
	Bmark = Bmark[:0]
	Cmark = Cmark[:0]
	for x := 0; x < n; x++ {
		if x == c {
			continue
		}
		for y := x; y < n; y++ {
			if y == c || y < p && c < p {
				continue
			}
			z := bit(c) | bit(x) | bit(y)
			forced[x][y] = candidate(z, 0, 0)
		}
	}
	// Every possible progression plus an extra point, with prescribed
	// minimum length. For a rooted row pre-store its possible anchors.
	for d := 1; 2*d < n; d++ {
		for a := 0; a+2*d < n; a++ {
			core := bit(a) | bit(a+d)
			for b := a + 2*d; b < n; b += d {
				core |= bit(b)
				rooted := core&bit(c) != 0
				if !rooted && card(core) < h-1 {
					continue
				}
				rem := all &^ core &^ bit(c)
				if b < p {
					rem &= rangeW(p, N)
				}
				if a > p {
					rem &= rangeW(0, p)
				}
				for z := rem; z != 0; z &= z - 1 {
					t := first(z)
					w := core | bit(t)
					if ap(w) {
						continue
					}
					if rooted {
						ok := W(0)
						for r := core &^ bit(c); r != 0; r &= r - 1 {
							x := first(r)
							if hull[c][x][t]&^w != 0 {
								ok |= bit(x)
							}
						}
						if ok != 0 {
							Bmark = append(Bmark, candidate(w, ok, t))
						}
					} else {
						Cmark = append(Cmark, candidate(w, core, t))
					}
				}
			}
		}
	}
}

type Prices struct {
	full, cheap, link, stroke graph
	pair, other               W
	labels                    [X]sets
	span, V                   tab
	maxV, triangleTotal       int
}

func (a *Prices) make(g *Figure, ord, total int) {
	*a = Prices{}
	for x := 0; x < n; x++ {
		if x == c {
			continue
		}
		for y := x; y < n; y++ {
			if y < p && c < p {
				continue
			}
			if y == c {
				continue
			}
			t := &forced[x][y]
			if !g.permitted(t.z, &t.ord, t.fee, ord, total) {
				continue
			}
			if x == y {
				a.pair |= bit(x)
				continue
			}
			store(x, y, 1, &a.link)
			if !ap(t.z) {
				store(x, y, 1, &a.stroke)
				a.triangleTotal++
			}
		}
	}
	for j := range Bmark {
		t := &Bmark[j]
		if g.permitted(t.z, &t.ord, t.fee, ord, total) {
			for z := t.core; z != 0; z &= z - 1 {
				a.full[first(z)] |= bit(t.tip)
			}
		}
	}
	for j := range Cmark {
		t := &Cmark[j]
		if !g.permitted(t.z, &t.ord, t.fee, ord, total) {
			continue
		}
		for z := t.core; z != 0; z &= z - 1 {
			x := first(z)
			for q := z & (z - 1); q != 0; q &= q - 1 {
				y := first(q)
				if hull[x][y][t.tip]&^t.z != 0 {
					a.labels[x][y] |= bit(t.tip)
				} else {
					a.span[x][y]++
				}
			}
		}
	}
	for x := 0; x < n; x++ {
		if x == c {
			continue
		}
		for y := x + 1; y < n; y++ {
			if y == c {
				continue
			}
			val := min(a.quote(x, y, 0), g.width(x, y, ord))
			a.V[x][y] = val
			a.V[y][x] = val
			a.maxV = max(a.maxV, val)
		}
	}
}
func (g *Figure) width(x, y, d int) int {
	if g.R < 0 || x < g.L || y > g.R {
		return m
	}
	u, l := min(x, p), max(p, y)
	A, B := n, -1
	if y <= p && (!g.free || g.t >= 0) {
		A = g.L
		B = p
	}
	if x >= p && !g.free {
		A = p
		B = g.R
	}
	if x >= c && y <= g.t {
		A = min(A, c)
		B = max(B, g.t)
	}
	if g.cells(0, u, l, N) > d {
		for i := g.L; i < A; i++ {
			if g.cells(0, min(u, i), l, N) > d {
				A = i
				break
			}
		}
		for j := g.R; j > B; j-- {
			if g.cells(0, u, max(l, j), N) > d {
				B = j
				break
			}
		}
	}
	if B == -1 {
		return m
	}
	return ptab[x][y][n] - ptab[x][y][B+1] + ptab[x][y][A] - ind(c < A || c > B)
}
func (a *Prices) quote(x, y int, omit W) int {
	if y < x {
		x, y = y, x
	}
	q := card(omit)
	w := card(a.labels[x][y] &^ omit)
	d := n - h + extra[x][y] - q
	if extra[x][y] > 0 && omit != 0 {
		d = min(d, n-h-q+allowed(x, y, omit|bit(c)))
	}
	res := min(d, (n-3-q+tax[x][y]+w)/2, (n-h+1-q+tax2[n][y-x][h]+w+a.span[x][y])/2)
	if omit != 0 {
		res = min(res, a.V[x][y])
	}
	return res
}
func (a *Prices) cap() int {
	// If two edges are disjoint take the two largest cross sums.
	// If all meet, use the three pairs in a triangle; handle a pair separately.
	top := 0
	for x := 0; x < n; x++ {
		for z := a.link[x] &^ rangeW(0, x); z != 0; z &= z - 1 {
			y := first(z)
			firstTwo, secondTwo := 0, 0
			for b := 0; b < n; b++ {
				if b == c || b == x || b == y {
					continue
				}
				t := a.V[x][b] + a.V[y][b]
				if t > firstTwo {
					secondTwo = firstTwo
					firstTwo = t
				} else {
					secondTwo = max(secondTwo, t)
				}
				if (a.link[x]&a.link[y])&bit(b) != 0 {
					top = max(top, t+a.V[x][y])
				}
				if a.pair&bit(b) != 0 {
					top = max(top, t)
				}
			}
			top = max(top, firstTwo+secondTwo)
		}
	}
	return min(top, 4*m-4)
}
func (a *Prices) T(G graph, normal bool) int {
	total, nn, best := 0, 0, 0
	for x := 0; x < n; x++ {
		if x != c {
			t := card(G[x])
			total += t
			if normal {
				z := apDegree(x, G[x])
				nn += z
				best = max(best, t-z)
			}
		}
	}
	if normal {
		total = min(total, nn+best)
	}
	return total / 2
}
func rate(q []int, r bool) int {
	Q := append([]int(nil), q...)
	slices.Sort(Q)
	Q = Q[len(Q)-h:]
	t := 0
	for i, a := range Q {
		M := n - 2 - i
		v := M + min(M, a)
		if r {
			v -= v & 1
		}
		t += v
	}
	return t
}
func (a *Prices) root(g *Figure, normal, clean bool) (one, degree int) {
	if selected != nil {
		return a.bills(g, normal, clean, selected.S)
	}
	return a.bills(g, normal, clean, all)
}
func (a *Prices) bills(g *Figure, normal, clean bool, pool W) (one, degree int) {
	var scores, bills, penalty vec
	for x := 0; x < n; x++ {
		if x == c || pool&bit(x) == 0 {
			continue
		}
		del := W(0)
		if clean {
			if g.I&bit(x) != 0 {
				del = g.I
			}
			del |= reg[x]
		}
		j := a.full[x] &^ del
		q := a.stroke[x] &^ j &^ del
		bills[x] = tax[c][x] + card(j)
		score := card(q)
		if normal {
			score = apDegree(x, q)
		}
		scores[x] = bills[x] + score
		penalty[x] = card(q) - score
	}
	one = rate(bills[:n], false)
	degree = rate(scores[:n], !clean)
	for i, v := range penalty {
		if v > 0 {
			scores[i] += v
			degree = max(degree, rate(scores[:n], !clean))
			scores[i] -= v
		}
	}
	return
}
func (a *Prices) Tlimit(U int, normal bool) int {
	var whole, far int
	r := rangeW(p, N) &^ bit(c)
	if c == p {
		r = all &^ bit(c)
	}
	for x := 0; x < n; x++ {
		if x != c {
			for y := x + 1; y < n; y++ {
				if y != c {
					v := U - a.V[x][y]
					t := card(a.stroke[x] & a.stroke[y])
					if v >= 2 {
						t = min(t, max(1, N-v))
					}
					whole += t
					if r&bit(x) != 0 && r&bit(y) != 0 {
						far += t
					}
				}
			}
		}
	}
	bound := code(card(r), far)
	for j := 1; j < n; j++ {
		bound = min(bound, (2*whole+N*j*(j+1))/(4*j))
	}
	return min(bound, edgeMax[U])
}
