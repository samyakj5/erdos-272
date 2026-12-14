package main

import "fmt"

const N = 700

var P, V, X, Y [N + 1][N + 1]int
var Q, R [N + 1]int

func bit(a bool) int {
	if a {
		return 1
	}
	return 0
}
func gcd(x, y int) int {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}
func seg(a, b int) int  { return (P[a][a] + P[b][b] - 2*P[a][b]) / 2 }
func prim(l, r int) int { return (P[l][l]+P[r][r]-bit(l > 0)-bit(r > 0))/2 + P[l][r] }
func setup(n int) {
	for x := 1; x <= n; x++ {
		for y := 1; y <= n; y++ {
			P[x][y] = P[x-1][y] + P[x][y-1] - P[x-1][y-1] + bit(gcd(x, y) == 1)
		}
	}
	for t := 1; t <= n; t++ {
		Q[t] = n * n
		R[t] = n * n
		for i := 0; i+t <= n; i++ {
			R[t] = min(R[t], seg(i, i+t))
		}
		for i := 0; i <= t; i++ {
			Q[t] = min(Q[t], prim(i, t-i))
		}
	}
	for t := 1; t <= n; t++ {
		block := 1
		for a := 0; a+t <= n; a++ {
			if a > 0 && ((a&(a-1)) == 0 || a <= 160 && a%16 == 0) {
				block = a
				for i := 0; i+a <= n; i++ {
					u := n * n
					for j := 0; j+t <= n; j++ {
						if j < i+a && i < j+t {
							continue
						}
						k := P[i+a][j+t] + P[i][j] - P[i+a][j] - P[i][j+t]
						if k < u {
							u = k
						}
					}
					V[a][i] = u
				}
			} else if a > 0 {
				b := a - block
				for i := 0; i+a <= n; i++ {
					V[a][i] = max(V[b][i]+V[block][i+b], V[block][i]+V[b][i+block])
				}
			}
			bx := n * n
			by := n * n
			for i := 0; i+a+t <= n; i++ {
				bx = min(bx, V[a][i], V[a][i+t])
				by = min(by, seg(i, i+a+t)-seg(i, i+a))
			}
			X[a][t] = bx
			Y[a][t] = by
		}
	}
}
func check(n, u int) {
	b := 0
	ar := [5]int{}
	for a := 0; a <= n; a++ {
		first := -1000000000
		U, L := 0, 0
		for j := n - a; j >= 0; j-- {
			w := j + 1
			for l := 0; l+w+a <= n; l++ {
				h := u*(l+1)*w - 100*Q[l+w+a]
				if h > first {
					first = h
					U = w
					L = l
				}
			}
			if j == 0 && -100*R[a] > first {
				first = -100 * R[a]
				U = 0
				L = 0
			}
			for t := 0; a+j+t <= n; t++ {
				cost := first + u*(a+1)*(j+t+1) - 100*(max(X[a][t], X[t][a])+Y[j][t])
				if cost > b {
					b = cost
					ar = [5]int{a, j, t, U, L}
				}
			}
		}
	}
	fmt.Println(n, u, b, ar)
}
func main() {
	for _, n := range []int{24, 36, 48, 72, 96, 128, 160, 200, 250, 315, 400, 500, 600, 700} {
		setup(n)
		for _, u := range []int{120} {
			check(n, u)
		}
	}
}
