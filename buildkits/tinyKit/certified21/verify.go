package main

// Verify a clique upper bound for families of arbitrary subsets of [21].
// Uses no search or floating-point operations.
import (
	"compress/gzip"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
)

const N = 21
const M = 1 << N
const L = M / 64

type Mask [L]uint64

var near [64]Mask
var incl [64]uint64
var meet [M]bool
var hull [M]int
var roots, tail []int

func check(x bool) {
	if !x {
		panic("check failed")
	}
}
func rev(i int) int { return int(bits.Reverse64(uint64(i)) >> (64 - N)) }
func setup() {
	// Enumerate all positive length arithmetic progressions, including singletons.
	var progressions []int
	for a := 0; a < N; a++ {
		for d := 1; d <= N; d++ {
			i := 0
			for b := a; b < N; b += d {
				i |= 1 << b
				if !meet[i] {
					meet[i] = true
					progressions = append(progressions, i)
				}
			}
		}
	}
	for i := 1; i < M; i++ {
		if bits.OnesCount(uint(i)) > 4 || meet[i] {
			continue
		}
		h := M - 1
		for _, u := range progressions {
			if u&i == i {
				h &= u
			}
		}
		check(h != i)
		hull[i] = h
	}
	for b := 0; b < 64; b++ {
		for j := 0; j < 64; j++ {
			if j&b == b {
				incl[b] |= 1 << j
			}
		}
		for i := 0; i < L; i++ {
			var z uint64
			for j := 0; j < 64; j++ {
				if meet[(i<<6)|(b&j)] {
					z |= 1 << j
				}
			}
			near[b][i] = z
		}
	}
	for i, p := range []*[]int{&roots, &tail} {
		b, e := os.ReadFile([]string{"roots21.json", "tail21.json"}[i])
		check(e == nil && json.Unmarshal(b, p) == nil)
		var covered [M]bool
		for _, v := range *p {
			check(!covered[v])
			covered[v] = true
			covered[rev(v)] = true
		}
		for v := 0; v < M; v++ {
			r := bits.OnesCount(uint(v))
			check(covered[v] == ((i == 0 && r <= 3) || (i == 1 && r == 4)))
		}
	}
	check(len(roots) == 792 && len(tail) == 3015 && roots[166] == 132097)
	for q, x := range roots {
		check((q < 122) == (bits.OnesCount(uint(x)) < 3))
	}
}
func (m *Mask) remove(x int)   { m[x>>6] &^= uint64(1) << (x & 63) }
func (m *Mask) has(x int) bool { return (m[x>>6]>>(x&63))&1 == 1 }
func (m *Mask) intersectOr(a *Mask, x int) {
	u := &near[x&63]
	v := x >> 6
	for i, r := range a {
		m[i] |= r & u[i&v]
	}
}

type Input struct {
	b []byte
	p int
}

func (r *Input) next() int {
	for r.p < len(r.b) && r.b[r.p] <= 32 {
		r.p++
	}
	if r.p >= len(r.b) {
		return -1
	}
	c := int(r.b[r.p])
	r.p++
	if c >= 65 {
		if c == 'E' {
			check(string(r.b[r.p:r.p+2]) == "ND")
			r.p += 2
		}
		return -c
	}
	check(c >= 48 && c <= 57)
	z := c - 48
	for r.p < len(r.b) && r.b[r.p] > 32 {
		d := int(r.b[r.p]) - 48
		check(d >= 0 && d <= 9 && z < M)
		r.p++
		z = 10*z + d
	}
	check(z < M)
	return z
}
func (r *Input) val() int { z := r.next(); check(z >= 0); return z }
func (r *Input) require(v int) {
	x := r.next()
	if x != v {
		panic(fmt.Sprint("want ", v, " got ", x, " at ", r.p))
	}
}

type Class struct {
	i int
	y []int
}
type Tester struct {
	Input
	cost, nodes int
	left        [7]Mask
	a           []*Mask
	pool        []int
}

func (t *Tester) read(w int) []Class {
	check(w >= 0 && w < 64*217)
	v := make([]Class, w)
	for j := range v {
		i := t.val()
		check(i == 0 || hull[i] != 0)
		d := t.val()
		if d > len(t.pool) {
			t.pool = make([]int, d+16000)
		}
		y := t.pool[:d]
		t.pool = t.pool[d:]
		for h := range y {
			y[h] = t.val()
		}
		v[j] = Class{i, y}
	}
	t.cost += w
	return v
}

// Unsatisfied entries only. The low bitplanes store a binary counter biased by 2^b - m.
func (t *Tester) charge(j int, v uint64, b int) {
	if b == 0 {
		t.left[0][j] &^= v
		return
	}
	for d := 1; d <= b && v != 0; d++ {
		p := &t.left[d][j]
		w := *p
		*p = w ^ v
		v &= w
	}
	t.left[0][j] &^= v
}
func (t *Tester) finish(a *Mask, k, m int, cls []Class) {
	check(k >= 0 && m >= 1 && m <= 64 && len(cls) < (k+1)*m)
	b := bits.Len(uint(m - 1))
	u := &t.left[0]
	*u = *a
	for d := 1; d <= b; d++ {
		if ((1<<b)-m)&(1<<(d-1)) != 0 {
			t.left[d] = *a
		} else {
			clear(t.left[d][:])
		}
	}
	for _, c := range cls {
		i, y := c.i, c.y
		h := hull[i]
		// Base contains every mask including i but missing part of its AP hull.
		// Keep just those base elements adjacent to none of the added points.
		if i != 0 {
			hp, lo := h>>6, incl[h&63]
			ip, hi := i>>6, incl[i&63]
			for j := ip; j < L; j = (j + 1) | ip {
				z := u[j] & hi
				if z == 0 {
					continue
				}
				if j&hp == hp {
					z &^= lo
					if z == 0 {
						continue
					}
				}
				for _, v := range y {
					z &^= near[v&63][j&(v>>6)]
					if z == 0 {
						break
					}
				}
				if z != 0 {
					t.charge(j, z, b)
				}
			}
		}
		// An added point survives iff no later insertion removes it. Pay it only once.
		for r, x := range y {
			if !u.has(x) {
				continue
			}
			ok := true
			for _, v := range y[r+1:] {
				if x == v || meet[x&v] {
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			base := i != 0 && x&i == i && x&h != h
			if base {
				for _, v := range y {
					if meet[v&x] {
						base = false
						break
					}
				}
			}
			if !base {
				t.charge(x>>6, 1<<(x&63), b)
			}
		}
	}
	for j, z := range u {
		if z != 0 {
			panic(fmt.Sprint("uncovered ", j*64+bits.TrailingZeros64(z), " k=", k, " m=", m))
		}
	}
}
func (t *Tester) mask(k int) *Mask {
	check(k >= 0 && k <= 216)
	for len(t.a) <= 216-k {
		t.a = append(t.a, new(Mask))
	}
	a := t.a[216-k]
	clear(a[:])
	return a
}
func (t *Tester) drop(a *Mask, k int, sp bool) int {
	g := 1
	x := t.next()
	if x == -'G' {
		g = t.val()
		check(g > 0)
		x = t.val()
	}
	child := t.mask(k - 1)
	for r := 0; r < g; r++ {
		if r != 0 {
			x = t.val()
		}
		check(x >= 0 && a.has(x))
		a.remove(x)
		child.intersectOr(a, x)
	}
	if sp {
		t.require(-'T')
		t.spine(child, k-1)
	} else {
		t.tree(child, k-1)
	}
	return g
}
func (t *Tester) spine(a *Mask, k int) {
	t.nodes++
	n := t.val()
	m := t.val()
	v := t.read(t.val())
	for n > 0 {
		n -= t.drop(a, k, true)
	}
	check(n == 0)
	t.finish(a, k, m, v)
}
func (t *Tester) tree(a *Mask, k int) {
	t.nodes++
	t.require(-'S')
	n := t.val()
	for n > 0 {
		n -= t.drop(a, k, false)
	}
	check(n == 0)
	pos := t.p
	v := t.next()
	if v == -'T' {
		t.spine(a, k)
		return
	}
	if v == -'F' {
		m := t.val()
		t.finish(a, k, m, t.read(t.val()))
		return
	}
	t.p = pos
	t.finish(a, k, 1, t.read(k))
}
func job(q int, name string) {
	start := time.Now()
	var t Tester
	defer func() {
		if p := recover(); p != nil {
			fmt.Println("FAILED", q, name, t.p, p)
			return
		}
	}()
	f, e := os.Open(name)
	check(e == nil)
	defer f.Close()
	var r io.Reader = f
	if strings.HasSuffix(name, ".gz") {
		g, e := gzip.NewReader(f)
		check(e == nil)
		defer g.Close()
		r = g
	}
	t.b, e = io.ReadAll(r)
	check(e == nil)
	s := roots
	if q < 0 {
		s = tail
	}
	t.require(-'S')
	t.require(len(s))
	for _, z := range s {
		t.require(z)
	}
	var avail Mask
	for i := range avail {
		avail[i] = ^uint64(0)
	}
	if q >= 0 {
		check(q < len(s) && q != 166)
		for _, x := range s[:q] {
			avail.remove(x)
			avail.remove(rev(x))
		}
		x := s[q]
		t.require(x)
		avail.remove(x)
		a := t.mask(215)
		a.intersectOr(&avail, x)
		t.tree(a, 215)
		t.require(-'E')
		t.require(-1)
	} else {
		for _, x := range roots {
			avail.remove(x)
			avail.remove(rev(x))
		}
		for j := 0; ; {
			p := t.next()
			if p == -1 {
				break
			}
			check(p == -'R' || p == -'Q')
			u := t.val()
			x := t.val()
			check(u >= j && u <= len(s))
			for ; j < u; j++ {
				avail.remove(s[j])
				avail.remove(rev(s[j]))
			}
			if u < len(s) {
				check(x == s[u])
				avail.remove(x)
				a := t.mask(215)
				a.intersectOr(&avail, x)
				if p == -'Q' {
					m := t.val()
					t.finish(a, 215, m, t.read(t.val()))
				} else {
					t.require(-'T')
					t.spine(a, 215)
				}
				avail.remove(rev(x))
			} else {
				check(x == 0)
				if p == -'Q' {
					m := t.val()
					t.finish(&avail, 216, m, t.read(t.val()))
				} else {
					t.require(-'T')
					t.spine(&avail, 216)
				}
			}
			fmt.Println("TAIL", u, q)
			j++
		}
	}
	fmt.Printf("VERIFIED %d %d %d %d %.4f %x %s\n", q, t.nodes, t.cost, len(t.b), time.Since(start).Seconds(), sha256.Sum256(t.b), name)
}
func main() {
	setup()
	var wg sync.WaitGroup
	w, e := strconv.Atoi(os.Args[1])
	check(e == nil && w > 0)
	ch := make(chan string)
	for i := 0; i < w; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for l := range ch {
				v := strings.Fields(l)
				q, e := strconv.Atoi(v[0])
				check(e == nil)
				job(q, v[1])
			}
		}()
	}
	b, e := io.ReadAll(os.Stdin)
	check(e == nil)
	for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
		ch <- l
	}
	close(ch)
	wg.Wait()
}
