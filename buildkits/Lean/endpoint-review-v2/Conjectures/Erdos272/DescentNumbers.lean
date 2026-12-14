module

public import Conjectures.Erdos272.DescentBand

/-! The numerical argument for the high-witness branch from 1000. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant
open ReserveGrid

variable {A R U h n D : ℕ}

set_option maxHeartbeats 4000000 in
theorem numeric1000 (hn : 1000 ≤ n) (hh : 2*n < 25*h) (hl : 4*h < 3*n)
    (hA : 4000*A + 1000*D ≤ 1664*n^2)
    (hR : R + (n-1-h).choose 2 ≤ (n-1).choose 2)
    (hU : 4*U*h*(h-2) ≤ 3*n*D + 4*n*(235*n^2/10000))
    (hU' : 2*U*h*(h-2) ≤ n^3 + 2*n*(235*n^2/10000))
    (hp : 20*R+21*A ≤ 20*(n-1).choose 2 + descentTotal ((n-1)/(h-1))*n)
    (hp' : 2*n ≤ 3*h → 20*R+21*A ≤ 20*(n-1).choose 2 + descentTotal 0*n) :
    A+R+U+h ≤ n.choose 2 + 1 + (n-1)/4 := by
  have hn' : 0 < n := by omega
  have hp0 : 0 < h-1 := by omega
  have weight (b s : ℕ) (hb : b*n ≤ 1000*h*s) (hs : s ≤ h-2) :
      b*n ≤ 1000*h*(h-2) := hb.trans (Nat.mul_le_mul_left _ hs)
  by_cases hc : 2*n ≤ 3*h
  · have hu : 10000*h ≤ 7500*n := by omega
    exact band1000 (p := 0) (q := 443289) (t := 1047) (a := 2480)
      (v := descentTotal 0) (u := 7500) hn (by decide +kernel) hu hR (hp' hc)
      (absolute1000 hn' (weight 443289 665 (by omega) (by omega)) hU')
      (gap (by omega))
  by_cases hu0 : 10000*h ≤ 891*n
  · exact band1000 (p := 3000) (q := 3320) (t := 2543) (a := 9089)
      (v := descentTotal 12) (u := 891) hn (by decide +kernel) hu0 hR
      (cost1000 (k := 12) hp0 (by omega) hp)
      (deficit1000 hn' (weight 6320 79 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu1 : 10000*h ≤ 951*n
  · exact band1000 (p := 3000) (q := 4840) (t := 2543) (a := 9029)
      (v := descentTotal 11) (u := 951) hn (by decide +kernel) hu1 hR
      (cost1000 (k := 11) hp0 (by omega) hp)
      (deficit1000 hn' (weight 7840 88 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu2 : 10000*h ≤ 1003*n
  · exact band1000 (p := 3000) (q := 5939) (t := 2543) (a := 8977)
      (v := descentTotal 10) (u := 1003) hn (by decide +kernel) hu2 hR
      (cost1000 (k := 10) hp0 (by omega) hp)
      (deficit1000 hn' (weight 8939 94 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu3 : 10000*h ≤ 1036*n
  · exact band1000 (p := 3000) (q := 6929) (t := 2543) (a := 8944)
      (v := descentTotal 10) (u := 1036) hn (by decide +kernel) hu3 hR
      (cost1000 (k := 10) hp0 (by omega) hp)
      (deficit1000 hn' (weight 9929 99 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu4 : 10000*h ≤ 1078*n
  · exact band1000 (p := 3000) (q := 7567) (t := 2543) (a := 8902)
      (v := descentTotal 9) (u := 1078) hn (by decide +kernel) hu4 hR
      (cost1000 (k := 9) hp0 (by omega) hp)
      (deficit1000 hn' (weight 10567 102 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu5 : 10000*h ≤ 1108*n
  · exact band1000 (p := 3000) (q := 8426) (t := 2543) (a := 8872)
      (v := descentTotal 9) (u := 1108) hn (by decide +kernel) hu5 hR
      (cost1000 (k := 9) hp0 (by omega) hp)
      (deficit1000 hn' (weight 11426 106 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu6 : 10000*h ≤ 1130*n
  · exact band1000 (p := 3000) (q := 9077) (t := 2543) (a := 8850)
      (v := descentTotal 9) (u := 1130) hn (by decide +kernel) hu6 hR
      (cost1000 (k := 9) hp0 (by omega) hp)
      (deficit1000 hn' (weight 12077 109 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu7 : 10000*h ≤ 1177*n
  · exact band1000 (p := 3000) (q := 9656) (t := 2543) (a := 8803)
      (v := descentTotal 8) (u := 1177) hn (by decide +kernel) hu7 hR
      (cost1000 (k := 8) hp0 (by omega) hp)
      (deficit1000 hn' (weight 12656 112 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu8 : 10000*h ≤ 1212*n
  · exact band1000 (p := 3000) (q := 10653) (t := 2543) (a := 8768)
      (v := descentTotal 8) (u := 1212) hn (by decide +kernel) hu8 hR
      (cost1000 (k := 8) hp0 (by omega) hp)
      (deficit1000 hn' (weight 13653 116 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu9 : 10000*h ≤ 1243*n
  · exact band1000 (p := 3000) (q := 11544) (t := 2543) (a := 8737)
      (v := descentTotal 8) (u := 1243) hn (by decide +kernel) hu9 hR
      (cost1000 (k := 8) hp0 (by omega) hp)
      (deficit1000 hn' (weight 14544 120 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu10 : 10000*h ≤ 1268*n
  · exact band1000 (p := 3000) (q := 12288) (t := 2543) (a := 8712)
      (v := descentTotal 8) (u := 1268) hn (by decide +kernel) hu10 hR
      (cost1000 (k := 8) hp0 (by omega) hp)
      (deficit1000 hn' (weight 15288 123 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu11 : 10000*h ≤ 1322*n
  · exact band1000 (p := 3000) (q := 12850) (t := 2543) (a := 8658)
      (v := descentTotal 7) (u := 1322) hn (by decide +kernel) hu11 hR
      (cost1000 (k := 7) hp0 (by omega) hp)
      (deficit1000 hn' (weight 15850 125 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu12 : 10000*h ≤ 1374*n
  · exact band1000 (p := 3000) (q := 14318) (t := 2543) (a := 8606)
      (v := descentTotal 7) (u := 1374) hn (by decide +kernel) hu12 hR
      (cost1000 (k := 7) hp0 (by omega) hp)
      (deficit1000 hn' (weight 17318 131 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu13 : 10000*h ≤ 1420*n
  · exact band1000 (p := 3000) (q := 15686) (t := 2543) (a := 8560)
      (v := descentTotal 7) (u := 1420) hn (by decide +kernel) hu13 hR
      (cost1000 (k := 7) hp0 (by omega) hp)
      (deficit1000 hn' (weight 18686 136 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu14 : 10000*h ≤ 1464*n
  · exact band1000 (p := 3000) (q := 17022) (t := 2543) (a := 8516)
      (v := descentTotal 7) (u := 1464) hn (by decide +kernel) hu14 hR
      (cost1000 (k := 7) hp0 (by omega) hp)
      (deficit1000 hn' (weight 20022 141 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu15 : 10000*h ≤ 1550*n
  · exact band1000 (p := 3000) (q := 18228) (t := 2543) (a := 8430)
      (v := descentTotal 6) (u := 1550) hn (by decide +kernel) hu15 hR
      (cost1000 (k := 6) hp0 (by omega) hp)
      (deficit1000 hn' (weight 21228 145 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu16 : 10000*h ≤ 1637*n
  · exact band1000 (p := 3000) (q := 20870) (t := 2543) (a := 8343)
      (v := descentTotal 6) (u := 1637) hn (by decide +kernel) hu16 hR
      (cost1000 (k := 6) hp0 (by omega) hp)
      (deficit1000 hn' (weight 23870 154 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu17 : 10000*h ≤ 1720*n
  · exact band1000 (p := 3000) (q := 23519) (t := 2543) (a := 8260)
      (v := descentTotal 6) (u := 1720) hn (by decide +kernel) hu17 hR
      (cost1000 (k := 6) hp0 (by omega) hp)
      (deficit1000 hn' (weight 26519 162 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu18 : 10000*h ≤ 1870*n
  · exact band1000 (p := 3000) (q := 26412) (t := 2543) (a := 8110)
      (v := descentTotal 5) (u := 1870) hn (by decide +kernel) hu18 hR
      (cost1000 (k := 5) hp0 (by omega) hp)
      (deficit1000 hn' (weight 29412 171 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu19 : 10000*h ≤ 2026*n
  · exact band1000 (p := 3000) (q := 31782) (t := 2543) (a := 7954)
      (v := descentTotal 5) (u := 2026) hn (by decide +kernel) hu19 hR
      (cost1000 (k := 5) hp0 (by omega) hp)
      (deficit1000 hn' (weight 34782 186 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu20 : 10000*h ≤ 2279*n
  · exact band1000 (p := 3000) (q := 37722) (t := 2543) (a := 7701)
      (v := descentTotal 4) (u := 2279) hn (by decide +kernel) hu20 hR
      (cost1000 (k := 4) hp0 (by omega) hp)
      (deficit1000 hn' (weight 40722 201 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu21 : 10000*h ≤ 2545*n
  · exact band1000 (p := 3000) (q := 48505) (t := 2543) (a := 7435)
      (v := descentTotal 4) (u := 2545) hn (by decide +kernel) hu21 hR
      (cost1000 (k := 4) hp0 (by omega) hp)
      (deficit1000 hn' (weight 51505 226 (by omega) (by omega)) hA hU)
      (gap (by omega))
  by_cases hu22 : 10000*h ≤ 3080*n
  · exact band1000 (p := 0) (q := 64388) (t := 1047) (a := 6900)
      (v := descentTotal 3) (u := 3080) hn (by decide +kernel) hu22 hR
      (cost1000 (k := 3) hp0 (by omega) hp)
      (absolute1000 hn' (weight 64388 253 (by omega) (by omega)) hU')
      (gap (by omega))
  by_cases hu23 : 10000*h ≤ 3893*n
  · exact band1000 (p := 0) (q := 94556) (t := 1047) (a := 6087)
      (v := descentTotal 3) (u := 3893) hn (by decide +kernel) hu23 hR
      (cost1000 (k := 3) hp0 (by omega) hp)
      (absolute1000 hn' (weight 94556 307 (by omega) (by omega)) hU')
      (gap (by omega))
  by_cases hu24 : 10000*h ≤ 5036*n
  · exact band1000 (p := 0) (q := 151048) (t := 1047) (a := 4944)
      (v := descentTotal 2) (u := 5036) hn (by decide +kernel) hu24 hR
      (cost1000 (k := 2) hp0 (by omega) hp)
      (absolute1000 hn' (weight 151048 388 (by omega) (by omega)) hU')
      (gap (by omega))
  by_cases hu25 : 10000*h ≤ 6203*n
  · exact band1000 (p := 0) (q := 252807) (t := 1047) (a := 3777)
      (v := descentTotal 1) (u := 6203) hn (by decide +kernel) hu25 hR
      (cost1000 (k := 1) hp0 (by omega) hp)
      (absolute1000 hn' (weight 252807 502 (by omega) (by omega)) hU')
      (gap (by omega))
  by_cases hu26 : 10000*h ≤ 6594*n
  · exact band1000 (p := 0) (q := 383965) (t := 1047) (a := 3386)
      (v := descentTotal 1) (u := 6594) hn (by decide +kernel) hu26 hR
      (cost1000 (k := 1) hp0 (by omega) hp)
      (absolute1000 hn' (weight 383965 619 (by omega) (by omega)) hU')
      (gap (by omega))
  have hu27 : 10000*h ≤ 6667*n := by omega
  exact band1000 (p := 0) (q := 433885) (t := 1047) (a := 3313)
    (v := descentTotal 1) (u := 6667) hn (by decide +kernel) hu27 hR
    (cost1000 (k := 1) hp0 (by omega) hp)
    (absolute1000 hn' (weight 433885 658 (by omega) (by omega)) hU')
    (gap (by omega))

end Dominant
end
end Conjectures.Erdos272
