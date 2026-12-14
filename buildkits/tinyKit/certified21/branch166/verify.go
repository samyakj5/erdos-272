package main

import (
	"bufio"
	"compress/gzip"
	"encoding/json"
	"fmt"
	"io"
	"math/bits"
	"os"
	"time"
)

const N = 21
const M = 1 << N
const root = 132097
const index = 166
const target = 216

func must(ok bool) {
	if !ok {
		panic("invalid certificate")
	}
}
func ap(x int) bool {
	if x == 0 {
		return false
	}
	if x&(x-1) == 0 {
		return true
	}
	d := bits.TrailingZeros(uint(x&(x-1))) - bits.TrailingZeros(uint(x))
	return (x&(x-1))&^(x<<d) == 0
}
func span(x int) int {
	must(x > 0 && x < M && bits.OnesCount(uint(x)) == 3 && !ap(x))
	i := bits.TrailingZeros(uint(x))
	j := bits.TrailingZeros(uint(x & (x - 1)))
	k := bits.Len(uint(x)) - 1
	g, h := j-i, k-j
	for h > 0 {
		g, h = h, g%h
	}
	y := 0
	for ; i <= k; i += g {
		y |= 1 << i
	}
	return y
}
func reflect(x int) int { return int(bits.Reverse64(uint64(x)) >> (64 - N)) }

var blocked [M]bool
var sums [M]int32
var regular [M]bool
var branches, classes int

func read(f *bufio.Reader, a ...any) {
	n, err := fmt.Fscan(f, a...)
	must(err == nil && n == len(a))
}
func verify(f *bufio.Reader, A []int, depth int) {
	branches++
	var op string
	var d, w, m int
	read(f, &op, &d, &w, &m)
	must(op == "T" && d >= 0 && d <= M && w >= 1 && w <= 4 && m >= 0 && m < w*(target-depth))
	classes += m
	clear(sums[:])
	added := map[int]int{}
	for j := 0; j < m; j++ {
		var t, h int
		read(f, &t, &h)
		must(h >= 0 && h <= M)
		if t != 0 {
			sums[t]++
			sums[span(t)]--
		}
		l := make([]int, h)
		for i := range l {
			read(f, &l[i])
			x := l[i]
			must(x > 0 && x < M)
			if t != 0 {
				must(x&t == t && x&span(t) == span(t))
			}
			for _, y := range l[:i] {
				must(y != x && !regular[y&x])
			}
			added[x]++
		}
	}
	for b := 1; b < M; b *= 2 {
		for j := 0; j < M; j += 2 * b {
			for i := j; i < j+b; i++ {
				sums[i+b] += sums[i]
			}
		}
	}
	for x, v := range added {
		sums[x] += int32(v)
	}
	weak := map[int]bool{}
	for _, x := range A {
		if sums[x] < int32(w) {
			weak[x] = true
		}
	}
	skipped := map[int]bool{}
	for j := 0; j < d; j++ {
		var y int
		read(f, &y)
		must(y > 0 && y < M && !skipped[y])
		skipped[y] = true
		delete(weak, y)
		B := make([]int, 0, len(A))
		eligible := false
		for _, x := range A {
			if x == y {
				eligible = true
			}
			if !skipped[x] && regular[x&y] {
				B = append(B, x)
			}
		}
		must(eligible)
		verify(f, B, depth+1)
	}
	if len(weak) > 0 {
		for x := range weak {
			fmt.Println("missing", x, depth)
			break
		}
		panic("uncovered")
	}
}

func schedule() []int {
	deg := map[int]int{}
	pending := []int{}
	for x := 0; x < M; x++ {
		d := bits.OnesCount(uint(x))
		if d > 3 {
			continue
		}
		q := (1 << d) - 1
		if d == 3 && !ap(x) {
			q--
		}
		deg[x] = 10000*d + q*(1<<(N-d))
		if ap(x) {
			deg[x]--
		}
		pending = append(pending, x)
	}
	var order []int
	for len(pending) > 0 {
		x := pending[0]
		for _, y := range pending {
			if deg[y] < deg[x] {
				x = y
			}
		}
		order = append(order, x)
		mirror := reflect(x)
		next := pending[:0]
		for _, y := range pending {
			if y == x || y == mirror {
				continue
			}
			if ap(y & x) {
				deg[y]--
			}
			if x != mirror && ap(y&mirror) {
				deg[y]--
			}
			next = append(next, y)
		}
		pending = next
	}
	return order
}
func main() {
	start := time.Now()
	b, e := os.ReadFile("roots21.json")
	must(e == nil)
	var R []int
	must(json.Unmarshal(b, &R) == nil && R[index] == root)
	for j, x := range schedule()[:index+1] {
		must(R[j] == x)
	}
	for _, x := range R[:index] {
		must(x >= 0 && x < M && bits.OnesCount(uint(x)) <= 3 && x != root && reflect(x) != root)
		blocked[x] = true
		blocked[reflect(x)] = true
	}
	for x := 0; x < M; x++ {
		regular[x] = ap(x)
	}
	var done [N][N]bool
	for _, file := range os.Args[1:] {
		fd, err := os.Open(file)
		must(err == nil)
		gz, err := gzip.NewReader(fd)
		must(err == nil)
		f := bufio.NewReaderSize(gz, 1<<18)
		var tag string
		var c, p, q int
		read(f, &tag, &c, &p, &q)
		must(tag == "ROOT" && c >= 0 && c < N && root>>c&1 != 0 && 0 <= p && p <= q && q <= 17)
		A := []int{}
		for x := 1; x < M; x++ {
			if x == root || blocked[x] || !regular[x&root] || x < 1<<p || x&((2<<q)-1) == 0 {
				continue
			}
			s := bits.OnesCount(uint(x))
			if s >= 4 || s == 3 && x>>c&1 != 0 {
				A = append(A, x)
			}
		}
		verify(f, A, 0)
		_, err = fmt.Fscan(f, &tag)
		must(err == io.EOF)
		must(gz.Close() == nil && fd.Close() == nil)
		for x := p; x <= q; x++ {
			done[c][x] = true
		}
		fmt.Println(file, c, p, q, len(A), branches, classes, time.Since(start))
	}
	for _, c := range []int{0, 10, 17} {
		for p := 0; p <= 17; p++ {
			must(done[c][p])
		}
	}
	fmt.Println("Covered", branches, classes)
}
