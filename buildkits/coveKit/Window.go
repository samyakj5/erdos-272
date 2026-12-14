// Primitive-pair counts and the width-only bounds used in the short-witness argument.
// The board range 22..299 has at most 298 positions besides an anchor.
package main

import "fmt"

const N = 298

var C [N + 1][N + 1]int

func gcd(x, y int) int {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}
func yes(p bool) int {
	if p {
		return 1
	}
	return 0
}
func prim(l, r int) int { return (C[l][l]+C[r][r]-yes(l > 0)-yes(r > 0))/2 + C[l][r] }
func seg(a, b int) int  { return (C[a][a] + C[b][b] - 2*C[a][b]) / 2 }
func main() {
	for i := 1; i <= N; i++ {
		for j := 1; j <= N; j++ {
			C[i][j] = C[i-1][j] + C[i][j-1] - C[i-1][j-1] + yes(gcd(i, j) == 1)
		}
	}
	for l := 0; l <= N; l++ {
		for r := 0; r+l <= N; r++ {
			p := prim(l, r)
			raw := (l+1)*(r+1) - 1 - yes(l > 0) - yes(r > 0)
			if p < (l+r+1)*(l+r+1)/4-1 || p < raw-yes(l >= 2 && r >= 2) {
				panic("rooted pair count")
			}
			if 105*raw-100*p > 330 || 105*((l+1)*r-1)-100*p > 25 {
				panic("idle bound")
			}
		}
	}
	var pi [N + 1]int
	for i := 2; i <= N; i++ {
		pi[i] = pi[i-1] + 1
		for q := 2; q*q <= i; q++ {
			if i%q == 0 {
				pi[i]--
				break
			}
		}
	}
	best, wide, tries := 0, 0, 0
	for p := 1; p <= N; p++ {
		var Z [N + 1]int
		for v := p; v <= N; v++ {
			Z[v] = -100000000
			for l := 0; l+v <= N; l++ {
				Z[v] = max(Z[v], 105*((l+1)*(v-p+1)-yes(p == 1))-100*prim(l, v))
			}
		}
		prefix := -100000000
		for q := p; q <= N; q++ {
			prefix = max(prefix, Z[q])
			for a := 1; a <= p; a++ {
				X := seg(a-1, p-1)
				ext := max(0, prefix+100*X)
				for b := q; b <= N; b++ {
					K := X + seg(q, b) + C[p-1][b] - C[p-1][q] - C[a-1][b] + C[a-1][q]
					ext = max(ext, Z[b]+100*K)
					cost := 105*(p-a+1)*(b-q+1) - 100*K + ext
					best = max(best, cost-100*pi[b/2])
					wide = max(wide, cost-100*pi[max(100, b)/2])
					tries++
				}
			}
		}
	}
	if best != 1520 || wide != 1140 || tries != 335246275 {
		panic(fmt.Sprint(best, wide, tries))
	}
	fmt.Println("Verified primitive and interval window estimates to", N, "on", tries, "windows, normalized maximum", best)
}
