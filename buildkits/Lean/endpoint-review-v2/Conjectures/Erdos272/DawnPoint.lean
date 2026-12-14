module

public import Conjectures.Erdos272.DawnScale

/-! Bound point masses both by exposed pairs and by the cost of a second witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Dawn
open Holes WorstPoint PairRay.DescentArm
open scoped Classical
variable {n N M k K H t Δ u α β L : ℕ} {A F G : Family} {a x c v : ℤ} {B Y : Block}

def limit (N M k H t : ℕ) :=
  up ((k-2)*(H*(2*M+1+2*base899 t)+2*excess899 t-H^2)*unit) (N^2)

theorem limit_point (w : Witness F n c B) (r : Second F c v Y)
    (hg : G ⊆ F) (hx : x ∈ board n) (he : x ≠ c)
    (hG : ∀ S ∈ G, ¬ AP S) (ht : 2 ≤ t) (ht' : t ≤ 8)
    (hH : Y.card ≤ H) (hK : H ≤ N) (hN : 0 < N) (hn : N ≤ n) (hm : n ≤ M) (hb : n ≤ 899) :
    2*mass G (rowWeight k t) x*unit ≤ limit N M k H t*n^2 := by
  obtain ⟨T,hT,hx',hT'⟩ := r.rest x he
  have hsub := (through_sub G x).trans hg
  have hi := (discount899 hb ht ht').hit (w.good.sub hsub) (w.inside.sub hsub)
    (W:=board n) (fun _ hs => w.inside (hsub hs)) Subset.rfl (star_through G x) hx
    hx' (fun _ hs => w.good.hits hT (hsub hs) (w.good.ne w.many hT))
    (hT'.trans hH) (by rw [card_board]; omega)
  rw [card_board] at hi
  have hw (S : Block) (hs : S ∈ through G x) : rowWeight k t S ≤ (k-2)*clipped t S := by
    have hv := through_sub G x hs
    have hf := card_pos.mpr (fringe_ne (w.good.ne w.many (hg hv)) (hG S hv))
    have hp : 1 ≤ clipped t S := by unfold clipped; omega
    unfold rowWeight
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hv := sum_le_sum hw
  rw [← mul_sum] at hv
  have hh : 2*massSum (through G x) t ≤ H*(2*M+1+2*base899 t)+2*excess899 t-H^2 := by
    apply Nat.le_sub_of_add_le
    exact hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hc : 2*mass G (rowWeight k t) x*unit ≤
      (k-2)*(H*(2*M+1+2*base899 t)+2*excess899 t-H^2)*unit := by
    apply Nat.mul_le_mul_right
    unfold mass massSum at *
    nlinarith only [hv,Nat.mul_le_mul_left (k-2) hh]
  exact hc.trans ((up_ge (by positivity : 0 < N^2)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))

def saving (u t L : ℕ) := (unit+2*t*u)^2-L^2

theorem exposed_full (hx : x ∈ exterior n A) : (exposed n A x).card = n^2 := by
  have he : exposed n A x = (board n) ×ˢ board n := by
    apply filter_true_of_mem
    intro p _ I hi hz
    exact ((mem_sdiff.mp hx).2 (mem_region.mpr ⟨I,hi,hz⟩)).elim
  rw [he,card_product,card_board,sq]

theorem point (l : Data n k A G a)
    (hv : PairRay.RankPrime.total n k*unit ≤ u*n^2)
    (ht : t < k) (hx : x ∈ board n)
    (hh : x ≠ c → 2*mass G (rowWeight k t) x*unit ≤ L*n^2) :
    (2*mass G (rowWeight k t) x*unit)^2 +
      (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) ≤
      ((exposed n A x).card*unit + 2*t*u*n^2)^2 := by
  have h₁ := PairRay.RankPrime.admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) ht hx
  have h₂ : 2*mass G (rowWeight k t) x*unit ≤ (exposed n A x).card*unit+2*t*u*n^2 := by
    nlinarith only [Nat.mul_le_mul_right unit h₁,Nat.mul_le_mul_left (2*t) hv]
  by_cases he : x ∈ (exterior n A).erase c ∧ L^2 ≤ (unit+2*t*u)^2
  · rw [ite_eq_left he.1,exposed_full (mem_erase.mp he.1).2]
    have hp := Nat.pow_le_pow_left (hh (mem_erase.mp he.1).1) 2
    have hu' : saving u t L + L^2 = (unit+2*t*u)^2 := Nat.sub_add_cancel he.2
    nlinarith only [hp,congrArg (fun b => b*n^4) hu']
  have he' : (if x ∈ (exterior n A).erase c then saving u t L*n^4 else 0) = 0 := by
    split
    next hm =>
      rw [saving,Nat.sub_eq_zero_of_le (le_of_not_ge (fun h => he ⟨hm,h⟩)),zero_mul]
    rfl
  rw [he',add_zero]
  exact Nat.pow_le_pow_left h₂ 2

end ShortBound.Dawn
end
end Conjectures.Erdos272
