module

public import Conjectures.Erdos272.SpurSteps

/-! Sum the joint loss bounds across the available core steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Spur
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Hit (Base)
def quota (N M k Δ hi s : ℕ) :=
  if s=0 then 0 else Pine.allowance N M (k-2*s-3) (k-s-1) Δ hi

def cost (N M k H t Δ lo hi u : ℕ) :=
  running (quota N M k Δ hi) t +
    up (running (fun j => stack N M k H Δ lo hi u (j+1) t) (M/(k-t))) N

private theorem pay (hb : Pine.Band n A lo hi) (h : Atlas n A a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (hs : s ∈ range t) :
    (∑ j ∈ range (n/(k-t)), Crest.labels n k (j+1) A s)*unit ≤ quota N M k Δ hi s*n^2 := by
  by_cases hs₀ : s=0
  · simp [quota,Crest.labels,hs₀]
  have ht' := mem_range.mp hs
  have h₁ : range (n/(k-s-1)) ⊆ range (n/(k-t)) :=
    range_mono (Nat.div_le_div_left (by omega) (by omega))
  have h₂ := sum_subset (f:=fun j => Crest.labels n k (j+1) A s) h₁ (by
    intro j hj hj'
    have : n/(k-s-1) < j+1 := by simp at hj'; omega
    simp [Crest.labels,this])
  rw [← h₂,quota,ite_eq_right hs₀]
  have he : (∑ j ∈ range (n/(k-s-1)), Crest.labels n k (j+1) A s) =
      ∑ j ∈ range (n/(k-s-1)), (Holes.allowed n A ((k-2*s-3)*(j+1))).card := by
    apply sum_congr rfl
    intro j hj
    have : j+1 ≤ n/(k-s-1) := mem_range.mp hj
    exact ite_eq_right (by omega)
  rw [he]
  exact Pine.amount hb h hu (by omega) hN hn hM _

theorem direct (hroom : Valid Δ lo hi u) (haveN : 500 ≤ N)
    (hb : Pine.Band n A lo hi) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (ht : 3*t ≤ k+1) (hk : 6 ≤ k) :
    running (fun s => (near G s).card) t*unit ≤ cost N M k H t Δ lo hi u*n^2 := by
  let J := n/(k-t)
  have count (s : ℕ) (hs : s ∈ range t) :
      (near G s).card ≤ ∑ j ∈ range J, (atStep G s (j+1)).card := by
    have := mem_range.mp hs
    exact (l.range_cover (by omega)).trans (sum_le_sum_of_subset
      (range_mono (Nat.div_le_div_left (by omega) (by omega))))
  have htower (j : ℕ) (_ : j ∈ range J) := tower hroom haveN hb l hH hD hn hM
    (Nat.succ_pos j) hu ht
  have hquota (s : ℕ) (hs : s ∈ range t) := pay hb l.atlas hu
    (by omega : 150 ≤ N) hn hM hk ht hs
  rw [running_eq]
  apply (Nat.mul_le_mul_right unit (sum_le_sum count)).trans
  rw [sum_comm,sum_mul]
  have hstep := sum_le_sum htower
  simp only [running_eq] at hstep
  apply hstep.trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,cost,add_mul]
  apply Nat.add_le_add
  · rw [sum_comm, running_eq]
    simpa only [← sum_mul] using sum_le_sum hquota
  rw [sq,← mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))
  rw [running_eq]
  exact sum_le_sum_of_subset (range_mono (Nat.div_le_div_right hM))

end ShortBound.Spur
end
end Conjectures.Erdos272
