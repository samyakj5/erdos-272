module

public import Conjectures.Erdos272.GulfSum
public import Conjectures.Erdos272.GulfQuota

/-! Sum the joint loss bounds across the available core steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Gulf
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Hit (Base)
open Atoll (Valid allowance zone amount)
open Atoll.GulfRate (quota excess)
open Surf.GulfRate (price discount total)

def budget (N M k Δ lo hi u s : ℕ) :=
  min (quota N M k Δ lo hi u s) (min
    (Atoll.allowance N M (k-2*s-3) (k-s-1) Δ lo hi)
    (up (M/(k-s-1)*unit) N))

def cost (N M k H t Δ lo hi u : ℕ) :=
  running (budget N M k Δ lo hi u) t +
    up (running (price N M k H t Δ lo hi u) (M/(k-t)) - discount N M k H t Δ lo hi u) N

private theorem prior (hr : Valid Δ lo hi u) (hb : Pine.Band n A lo hi) (h : Atlas n A a)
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
        (Holes.allowed n A ((k-s-2)*(j+1))).card*unit + Atoll.GulfRate.extra N M k s (j+1) Δ lo hi u*n := by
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

theorem pay (hr : Valid Δ lo hi u) (hb : Pine.Band n A lo hi) (h : Atlas n A a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (hs : s ∈ range t) :
    (∑ j ∈ range (n/(k-t)), Atoll.labels n k (j+1) A a s)*unit ≤ budget N M k Δ lo hi u s*n^2 := by
  rw [budget,min_mul_of_nonneg _ _ (Nat.zero_le _),min_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine le_min (prior hr hb h hu hN hn hM hk ht hs) ?_
  by_cases hs₀ : s=0
  · simp [hs₀,Atoll.labels]
  have ht' := mem_range.mp hs
  have h₁ : range (n/(k-s-1)) ⊆ range (n/(k-t)) :=
    range_mono (Nat.div_le_div_left (by omega) (by omega))
  have h₂ := sum_subset (f:=fun j => Atoll.labels n k (j+1) A a s) h₁ (by
    intro j hj hj'
    have : n/(k-s-1) < j+1 := by simp at hj'; omega
    simp [Atoll.labels,this])
  rw [← h₂]
  have hs' (j : ℕ) (_ : j ∈ range (n/(k-s-1))) :
      Atoll.labels n k (j+1) A a s ≤ (Holes.allowed n A ((k-2*s-3)*(j+1))).card := by
    unfold Atoll.labels
    split
    · omega
    exact card_le_card Atoll.zone_sub
  apply (Nat.mul_le_mul_right unit (sum_le_sum hs')).trans
  apply le_min (amount hb h hu (by omega) (by omega) hn hM _)
  have h₃ (j : ℕ) (_ : j ∈ range (n/(k-s-1))) :
      (Holes.allowed n A ((k-2*s-3)*(j+1))).card ≤ n :=
    (card_le_card (filter_subset ..)).trans_eq (card_board n)
  have h₄ := sum_le_sum h₃
  rw [sum_const,card_range,smul_eq_mul] at h₄
  apply (Nat.mul_le_mul_right unit h₄).trans
  rw [mul_right_comm,sq,← mul_assoc]
  exact Nat.mul_le_mul_right n ((Nat.mul_le_mul_right unit (Nat.div_le_div_right hM)).trans
    ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)))

theorem direct (hroom : Valid Δ lo hi u) (haveN : 300 ≤ N)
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
  have hquota (s : ℕ) (hs : s ∈ range t) := pay hroom hb l.atlas hu
    haveN hn hM hk ht hs
  rw [running_eq]
  apply (Nat.mul_le_mul_right unit (sum_le_sum count)).trans
  rw [sum_comm,sum_mul]
  have hstep := Surf.GulfRate.total hroom haveN hb l hH hD hn hM hu ht (by omega)
  simp only [running_eq] at hstep
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul] at hstep
  have hp := sum_le_sum_of_subset (f:=price N M k H t Δ lo hi u)
    (range_mono (Nat.div_le_div_right (c:=k-t) hM))
  have hh := hstep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n hp) _)
  let J' := M/(k-t)
  have hh' :
      (∑ j ∈ range J, (∑ i ∈ range t, (atStep G i (j+1)).card)*unit) ≤
      (∑ j ∈ range J, (∑ i ∈ range t, Atoll.labels n k (j+1) A a i))*unit +
      (running (price N M k H t Δ lo hi u) J' - discount N M k H t Δ lo hi u)*n := by
    rw [running_eq,Nat.sub_mul,← sum_mul]
    unfold J J'
    omega
  apply hh'.trans
  rw [cost,add_mul]
  apply Nat.add_le_add
  · rw [sum_comm,running_eq]
    simpa only [← sum_mul] using sum_le_sum hquota
  rw [sq,← mul_assoc]
  exact Nat.mul_le_mul_right n ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))

end ShortBound.Gulf
end
end Conjectures.Erdos272


