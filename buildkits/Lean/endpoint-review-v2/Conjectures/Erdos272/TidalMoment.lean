module

public import Conjectures.Erdos272.TidalBonus
public import Conjectures.Erdos272.CrestMoment

/-! Strengthen the shifted moment by counting common ordered pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Crest
open Tidal
open Holes
open scoped Classical
variable {δ n N M D α β Δ k t X u L : ℕ} {A G : Family} {a c : ℤ}

theorem tidal_excess (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ c → 2*mass G (adaptive (k+δ) t) x*unit ≤ L*n^2)
    (hD : n ≤ D) (hf : D*square N Δ u t L α β X*(k*D-(k-1)^2) ≤ 4*M*M*(k*D)) :
    (∑ S ∈ G, adaptive (k+δ) t S)*unit ≤ M*n^2 := by
  have hm := Tidal.bounded (l.good.sub subset_union_left) (l.inside.sub subset_union_left)
    (fun _ hs => l.big hs) (by omega : 0 < k) (Nat.mul_le_mul_left k (show n-1 ≤ D by omega)) (adaptive (k+δ) t)
  have hh := sum_le_sum (s:=board n) (fun x hx => Tidal.point l hv ht hx (hc x hx))
  have hh' : (board n).filter (· ∈ (exterior n A).erase c) = (exterior n A).erase c := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr ((erase_subset ..).trans sdiff_subset)
  rw [sum_add_distrib,← sum_filter,hh',sum_const,smul_eq_mul] at hh
  have hw := Nat.le_of_add_le_add_right
    (hh.trans (shifted l.atlas hb hN hn hu L u t X c))
  have he : (∑ x ∈ board n, (2*mass G (adaptive (k+δ) t) x*unit)^2) =
      4*unit^2*(∑ x ∈ board n, (mass G (adaptive (k+δ) t) x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he] at hw
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(k*D) by
    have hk : 0 < k := by omega
    have hD' : 0 < D := by omega
    positivity)
  have hh₁ := (Nat.mul_le_mul_right (k*D-(k-1)^2)
    (Nat.mul_le_mul_right (square N Δ u t L α β X) hD)).trans hf
  nlinarith only [Nat.mul_le_mul_right (k*D-(k-1)^2) hw,Nat.mul_le_mul_left (4*unit^2) hm,
    Nat.mul_le_mul_right (n^4) hh₁]

end ShortBound.Crest


end
end Conjectures.Erdos272
