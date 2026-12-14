// Evaluate the extreme-cell upper bounds with arbitrary weights and precision.
// Optional start limit N=298, cap ≤N for all row widths.
package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
)

const N = 298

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
		u, err := strconv.Atoi(arg)
		if err != nil || u < 100 {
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
		var W [N + 1][N + 2]int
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
				for a := 1; a <= i; a++ {
					X := inside(a-1, i-1)
					ext := max(0, prefix+100*X)
					for b := j; b <= width; b++ {
						K := X + inside(j, b) + C[i-1][b] - C[i-1][j] - C[a-1][b] + C[a-1][j]
						ext = max(ext, z[b]+100*K)
						cost := u*(i-a+1)*(b-j+1) - 100*K + ext
						h := min(j-a+1, b-i+1)
						W[b][h] = max(W[b][h], cost)
					}
				}
			}
		}
		for b := 1; b <= width; b++ {
			idle[b] = max(idle[b], idle[b-1])
			reach[b] = max(reach[b], reach[b-1])
			for h := b; h >= 1; h-- {
				W[b][h] = max(W[b][h], W[b-1][h], W[b][h+1])
			}
			fmt.Fprint(out, u, " ", b, " ", idle[b], " ", reach[b])
			for h := 1; h <= b; h++ {
				fmt.Fprint(out, " ", W[b][h])
			}
			fmt.Fprintln(out)
		}
	}
}
