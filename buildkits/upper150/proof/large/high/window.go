// Independent calculation of eq:pairs-window for widths up to 315.
// go run window.go
package main

import "fmt"

const m = 315

var P [m + 1][m + 1]int
var Z [m + 1]int

func seg(x, y int) int { // (x,y]
	return (P[x][x] + P[y][y] - 2*P[x][y]) / 2
}
func gcd(x, y int) int {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}
func bit(a bool) int {
	if a {
		return 1
	}
	return 0
}
func main() {
	for x := 1; x <= m; x++ {
		for y := 1; y <= m; y++ {
			P[x][y] = P[x][y-1] + P[x-1][y] - P[x-1][y-1] + bit(gcd(x, y) == 1)
		}
	}
	for _, pair := range [][2]int{{24, 3980}, {36, 6780}, {48, 8020}, {72, 11820}, {96, 16080}, {128, 19020}, {160, 23720}, {200, 27680}, {250, 29580}, {315, 31480}} {
		w, cap := pair[0], pair[1]
		best := 0
		for i := 1; i <= w; i++ {
			for y := i; y <= w; y++ {
				z := -100000000
				for x := 0; x+y <= w; x++ {
					primitive := seg(0, x) + seg(0, y) + P[x][y]
					z = max(z, 120*((x+1)*(y-i+1)-bit(i == 1))-100*primitive)
				}
				Z[y] = z
			}
			prefix := -100000000
			for j := i; j <= w; j++ {
				prefix = max(prefix, Z[j])
				for p := 0; p < i; p++ { // p=alpha-1
					left := seg(p, i-1)
					top := max(0, prefix+100*left)
					for b := j; b <= w; b++ {
						cross := P[i-1][b] - P[p][b] - P[i-1][j] + P[p][j]
						active := left + cross + seg(j, b)
						top = max(top, Z[b]+100*active)
						best = max(best, 120*(i-p)*(b-j+1)-100*active+top)
					}
				}
			}
		}
		fmt.Println(w, best, "<=", cap)
		if best > cap {
			panic("insufficient bound")
		}
	}
}
