package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
)

const N = 122

var C [N + 1][N + 1]int

func gcd(i, j int) int {
	for j > 0 {
		i, j = j, i%j
	}
	return i
}
func bit(t bool) int {
	if t {
		return 1
	}
	return 0
}
func pairs(i, j int) int  { return (C[i][i]+C[j][j]-bit(i > 0)-bit(j > 0))/2 + C[i][j] }
func inside(a, b int) int { return (C[a][a] + C[b][b] - 2*C[a][b]) / 2 }
func main() {
	for i := 1; i <= N; i++ {
		for j := 1; j <= N; j++ {
			C[i][j] = C[i-1][j] + C[i][j-1] - C[i-1][j-1] + bit(gcd(i, j) == 1)
		}
	}
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	width, err := strconv.Atoi(os.Args[1])
	if err != nil || width < 20 || width > N {
		panic("bad width")
	}
	for _, arg := range os.Args[2:] {
		key, err := strconv.Atoi(arg)
		u := key / 1000
		z0 := key % 1000
		if err != nil || u < 100 || z0 > 100 || u+z0 < 200 {
			panic("bad scale")
		}
		var idle, reach [N + 1]int
		for i := 0; i <= width; i++ {
			for j := 0; j+i <= width; j++ {
				raw := u*((i+1)*(j+1)-1-bit(i > 0)-bit(j > 0)) - 100*pairs(i, j)
				yes := u*((i+1)*j-1) - 100*pairs(i, j)
				idle[i+j] = max(idle[i+j], raw)
				reach[i+j] = max(reach[i+j], yes)
			}
		}
		var W, W0 [N + 1][N + 2]int
		for i := 1; i <= width; i++ {
			var z [N + 1]int
			for y := i; y <= width; y++ {
				z[y] = -100000000
				for x := 0; x+y <= width; x++ {
					z[y] = max(z[y], u*((x+1)*(y-i+1)-bit(i == 1))-100*pairs(x, y))
				}
			}
			prefix := -100000000
			for j := i; j <= width; j++ {
				prefix = max(prefix, z[j])
				var A [N + 1][N + 2]int32
				for a := 1; a <= i; a++ {
					X := inside(a-1, i-1)
					ext := max(0, prefix+z0*X)
					for b := j; b <= width; b++ {
						K := X + inside(j, b) + C[i-1][b] - C[i-1][j] - C[a-1][b] + C[a-1][j]
						ext = max(ext, z[b]+z0*K)
						cost := u*(i-a+1)*(b-j+1) - z0*K + ext
						h := min(j-a+1, b-i+1)
						A[b][h] = max(A[b][h], int32(cost))
					}
				}
				mx := min(j, width-i+1)
				var free, extra [N + 1]int
				for h := j - i + 2; h <= mx; h++ {
					free[h] = free[h-1]
					extra[h] = extra[h-1]
					for a := j - h + 2; a <= i; a++ {
						b := a + h - 2
						free[h] += u - z0
						extra[h] += z0 * bit(gcd(a-1, b+1) > 1 && (a != 3 || b != 5))
					}
				}
				for b := j; b <= width; b++ {
					var best int32
					for h := min(j, b-i+1); h >= 3; h-- {
						best = max(best, A[b][h])
						W[b][h] = max(W[b][h], int(best)-free[h])
						W0[b][h] = max(W0[b][h], int(best)-free[h]-extra[h])
					}
				}
			}
		}
		for b := 1; b <= width; b++ {
			idle[b] = max(idle[b], idle[b-1])
			reach[b] = max(reach[b], reach[b-1])
			for h := b; h >= 1; h-- {
				W[b][h] = max(W[b][h], W[b-1][h])
				W0[b][h] = max(W0[b][h], W0[b-1][h])
			}
			for _, a := range []*[N + 1][N + 2]int{&W, &W0} {
				fmt.Fprint(out, key, " ", b, " ", idle[b], " ", reach[b])
				for h := 1; h <= b; h++ {
					fmt.Fprint(out, " ", a[b][h])
				}
				fmt.Fprintln(out)
			}
		}
	}
}
