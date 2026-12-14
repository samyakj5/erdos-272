module

public import Conjectures.Erdos272.QuaySpot

/-! A cumulative quota for all near rows through a common core point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Quay
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Atoll (Valid labels quota zone excess amount allowance)
variable {lo hi : ℕ}
private theorem pay (hr : Valid Δ lo hi u) (hb : Pine.Band n A lo hi) (h : Atlas n A a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (hs : s ∈ range t) :
    (∑ j ∈ range (n/(k-t)), Atoll.labels n k (j+1) A a s)*unit ≤ quota N M k Δ lo hi u s*n^2 := by
  by_cases hs₀ : s=0
  · simp [quota,Atoll.labels,hs₀]
  have ht' := mem_range.mp hs
  have h₁ : range (n/(k-s-1)) ⊆ range (n/(k-t)) :=
    range_mono (Nat.div_le_div_left (by omega) (by omega))
  have h₂ := sum_subset (f:=fun j => Atoll.labels n k (j+1) A a s) h₁ (by
    intro j hj hj'
    have : n/(k-s-1) < j+1 := by simp at hj'; omega
    simp [Atoll.labels,this])
  rw [← h₂,quota,ite_eq_right hs₀]
  have he (j : ℕ) (hj : j ∈ range (n/(k-s-1))) :
      Atoll.labels n k (j+1) A a s*unit ≤
        (Holes.allowed n A ((k-s-2)*(j+1))).card*unit + Atoll.extra N M k s (j+1) Δ lo hi u*n := by
    have hd : j+1 ≤ n/(k-s-1) := mem_range.mp hj
    have hh : (k-s-2)*(j+1) ≤ n := (Nat.mul_le_mul_right _ (by omega : k-s-2 ≤ k-s-1)).trans
      ((mul_comm ..).le.trans ((Nat.le_div_iff_mul_le (by omega)).mp hd))
    rw [Atoll.labels,ite_eq_right (by omega)]
    exact excess h hN hn hM hu hb hr hh
  have hi' := sum_le_sum he
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_mul] at hi'
  apply hi'.trans
  rw [add_mul]
  apply Nat.add_le_add (amount hb h hu (by omega) (by omega) hn hM _)
  rw [sq,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))
  rw [running_eq]
  exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))


def coreDue (N M k Δ α β u s : ℕ) :=
  quota N M k Δ α β u s +
  if s=0 then 0 else Atoll.allowance N M (Spur.extent k s 1) (Spur.extent k s 1) Δ α β

def coreCost (N M k t Δ α β u : ℕ) :=
  running (coreDue N M k Δ α β u) t

theorem through_core (hr : Valid Δ lo hi u) (hb : Pine.Band n A lo hi) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (hc : ∀ S ∈ G, c ∈ core S) :
    running (fun s => (near G s).card) t*unit ≤ coreCost N M k t Δ lo hi u*n^2 := by
  rw [coreCost,running_eq,running_eq,sum_mul,sum_mul]
  apply sum_le_sum
  intro s hs
  have hst := mem_range.mp hs
  have hl : 3*s+2 ≤ k := by omega
  let J := n/(k-s-1)
  have hb' (j : ℕ) := Atoll.make (s:=s) (d:=j+1) l hl (by omega)
  apply (Nat.mul_le_mul_right unit (l.range_cover hl)).trans
  by_cases he : s=0
  · have hz (j : ℕ) (_ : j ∈ range J) : (atStep G s (j+1)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have := (hb' j).positive hS
      have := (hb' j).count hS
      omega
    rw [sum_eq_zero hz,zero_mul]
    exact Nat.zero_le _
  let L := Spur.extent k s 1
  have hL : 0 < L := by unfold L Spur.extent; omega
  have hh (j : ℕ) (hj : j ∈ range J) :
      (atStep G s (j+1)).card ≤ Atoll.labels n k (j+1) A a s +
        (Holes.allowed n A (L*(j+1))).card := by
    have hf : atStep G s (j+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
    have hi : j+1 ≤ n/(k-s-1) := mem_range.mp hj
    rw [Atoll.labels,ite_eq_right (by omega)]
    exact spots (by omega) l (hb' j) hf (fun S hS => hc S (hf hS))
  have hp : range J ⊆ range (n/(k-t)) := range_mono (Nat.div_le_div_left (by omega) (by omega))
  apply (Nat.mul_le_mul_right unit (sum_le_sum hh)).trans
  rw [sum_add_distrib,add_mul,coreDue,ite_eq_right he,add_mul]
  apply Nat.add_le_add
  · exact (Nat.mul_le_mul_right _ (sum_le_sum_of_subset hp)).trans
      (pay hr hb l.atlas hu hN hn hM hk ht hs)
  exact (Nat.mul_le_mul_right _ (remaining hL J)).trans
    (amount hb l.atlas hu hL (by omega) hn hM L)

end ShortBound.Quay

end
end Conjectures.Erdos272
