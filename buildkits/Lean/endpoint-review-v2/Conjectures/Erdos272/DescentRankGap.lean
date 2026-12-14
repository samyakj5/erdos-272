module

public import Conjectures.Erdos272.DescentRank

/-! Two terms per progression step in the presence of a finer progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Rank
open scoped Classical
variable {S : Block} {x y z : ℤ} {r d i : ℕ}

def cell (S : Block) (x : ℤ) (r i : ℕ) :=
  S ∩ Ioc (x+(↑(i*r):ℤ)) (x+(↑((i+1)*r):ℤ))

theorem join_term (hd : joins S x y d) (hdv : d ∣ i) (hle : i ≤ (y-x).natAbs)
    (hxy : x < y) : x+(i:ℤ) ∈ S := by
  obtain ⟨P,hP,h,hx,hy⟩ := hd
  apply hP
  apply h.fills hx hy (by omega) (by omega)
  simpa only [add_sub_cancel_left,Int.natCast_dvd_natCast] using hdv

theorem cell_count (hxy : x < y) (hr : joins S x y r) (hd : joins S x y d) (hlt : d < r)
    (hi : (i+1)*r ≤ (y-x).natAbs) : 2 ≤ (cell S x r i).card := by
  let j := (i*r/d+1)*d
  have hp := join_pos hd
  have h1 : i*r < j := by
    dsimp [j]
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add hp
  have h2 : j < (i+1)*r := by
    dsimp [j]
    simp only [add_mul,one_mul]
    have := Nat.div_mul_le_self (i*r) d
    omega
  have hu : x+(j:ℤ) ∈ cell S x r i :=
    mem_inter.mpr ⟨join_term hd (dvd_mul_left ..) (by omega) hxy,mem_Ioc.mpr (by omega)⟩
  have hv : x+(↑((i+1)*r):ℤ) ∈ cell S x r i :=
    mem_inter.mpr ⟨join_term hr (dvd_mul_left ..) hi hxy,mem_Ioc.mpr (by omega)⟩
  exact one_lt_card.mpr ⟨_,hu,_,hv,by omega⟩

theorem cell_disjoint {j : ℕ} (h : z ∈ cell S x r i) (h' : z ∈ cell S x r j) : i = j := by
  have hi := mem_Ioc.mp (mem_inter.mp h).2
  have hj := mem_Ioc.mp (mem_inter.mp h').2
  rcases lt_trichotomy i j with he|he|he
  · have := Nat.mul_le_mul_right r (show i+1 ≤ j by omega)
    omega
  · exact he
  have := Nat.mul_le_mul_right r (show j+1 ≤ i by omega)
  omega

theorem rank_bound (hxy : x < y) (hr : joins S x y r) (hd : joins S x y d)
    (hlt : d < r) : 2*((y-x).natAbs/r) ≤ rank S x y := by
  have hcell (i : ℕ) (hi : i ∈ range ((y-x).natAbs/r)) :
      (i+1)*r ≤ (y-x).natAbs :=
    (Nat.le_div_iff_mul_le (join_pos hr)).mp (mem_range.mp hi)
  have hc : (range ((y-x).natAbs/r)).card*2 ≤ (insert y (between S x y)).card := by
    apply count_pack (fun i => cell S x r i)
    · intro i hi z hz
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      rw [mem_Ioc] at hz'
      have := hcell i hi
      rw [mem_insert,between,mem_inter,mem_Ioo]
      by_cases he : z = y
      · exact .inl he
      exact .inr ⟨hz,by omega⟩
    · exact fun _ _ _ _ _ h h' => cell_disjoint h h'
    exact fun i hi => cell_count hxy hr hd hlt (hcell i hi)
  rw [card_range,mul_comm] at hc
  exact hc.trans (card_insert_le ..)

end PairRay.Rank
end
end Conjectures.Erdos272
