module

public import Conjectures.Erdos272.AcornNear

/-! A two-label estimate for the uppermost witness sizes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
variable {n h b s : ℕ} {S T : Block} {G A : Family} {a : ℤ}

theorem total_mass (hi : Inside n G) (W : Block → ℕ) :
    ∑ x ∈ board n, mass G W x = ∑ S ∈ G, S.card * W S := by
  calc
    _ = ∑ x ∈ board n, ∑ S ∈ G, if x ∈ S then W S else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun S hs => ?_)
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hi hs),sum_const,smul_eq_mul]

theorem counted_twice (l : Data n h A G a) (hh : 3 ≤ h) :
    4*h*(h-3)*G.card ≤ n^3 + 4*n*(PairRay.Descent.total n) + 2*h*(h-3)*(near G 1).card := by
  have hG : Inside n G := l.inside.sub subset_union_left
  have ht (x : ℤ) (hx : x ∈ board n) := PairRay.Descent.admit l.good l.inside subset_union_right
    (fun _ hi => (l.atlas.line hi).ap) subset_union_left (fun _ hs => l.big hs)
    (show 2 < h from hh) hx
  have hb := sum_le_sum (s:=board n) ht
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_board,total_mass hG] at hb
  have hu := sum_le_sum (s:=board n) (fun x _ => exposed_le n A x)
  rw [sum_const,smul_eq_mul,card_board] at hu
  have hw (S : Block) (hs : S ∈ G) :
      2*h*(h-3) ≤ S.card * rowWeight h 2 S + (if f S ≤ 1 then h*(h-3) else 0) := by
    have h1 := l.big hs
    have h2 := l.fringe (by omega) hs
    rw [rowWeight]
    by_cases hc : f S ≤ 1
    · rw [ite_eq_left hc,show clipped 2 S = 1 by unfold clipped;unfold f at *;omega]
      have he : h*(h-3) ≤ S.card*(h-(1+1)) := Nat.mul_le_mul h1 (by omega)
      linarith only [he]
    rw [ite_eq_right hc,show clipped 2 S = 2 by unfold clipped;unfold f at *;omega]
    linarith only [Nat.mul_le_mul_right (h-3) h1]
  have hw' := sum_le_sum hw
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hw'
  unfold near
  linarith only [hw',hb,hu]

theorem priced_twice (l : Data n h A G a) (hn : 0 < n) (hh : 3 ≤ h)
    (hu : PairRay.Descent.total n * 1000000 ≤ s*n^2) (hb : b*n ≤ 2000*h*(h-3))
    {t : ℕ} (hz : 1000*b*(near G 1).card + (1000000+4*s)*n^2 ≤ 1000*t*n^2) :
    2*b*G.card ≤ t*n^2 := by
  have hc := counted_twice l hh
  have hsub : near G 1 ⊆ G := filter_subset ..
  have hs := card_le_card hsub
  have he := Nat.mul_le_mul_right (2*G.card - (near G 1).card) hb
  have h0 : (2*G.card - (near G 1).card)+(near G 1).card = 2*G.card :=
    Nat.sub_add_cancel (by omega)
  have h1 := congrArg (fun v => b*n*v) h0
  have h2 := congrArg (fun v => h*(h-3)*v) h0
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [hc,he,h1,h2,Nat.mul_le_mul_left n hu,Nat.mul_le_mul_left n hz]

end WorstPoint
end
end Conjectures.Erdos272

