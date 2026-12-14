module

public import Conjectures.Erdos272.AcornBoth

/-! Count each obstructed step only once, even when it has several obstructions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid.Once

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {n i j k : ℕ}

def steps (B : Finset ℕ) := (Icc 1 12).filter fun d => ∃ i ∈ B, i ∣ d
def mass (B : Finset ℕ) : ℕ := ∑ d ∈ steps B, (unit d)^2
def gaps (B : Finset ℕ) : ℕ := ∑ d ∈ steps B, unit d
def expense (B : Finset ℕ) : ℕ :=
  21 * mass B + 40 * overlapMass B + 80 * tripleMass B
def linearMass (B : Finset ℕ) : ℕ :=
  84 * gaps B + 200 * ∑ i ∈ B, unit i
def GoodTable (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Nat.Coprime i j) →
    243 * expense B + denom * linearMass B ≤ 243 * income B

instance (B : Finset ℕ) : Decidable (GoodTable B) := by unfold GoodTable; infer_instance

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 2000 in
theorem table_check : ∀ B ∈ choices.powerset, GoodTable B := by decide +kernel

theorem compare (h : Allowed B) (hn : 243 ≤ n) :
    n * expense B + denom * linearMass B ≤ n * income B := by
  have h0 := table_check B (mem_powerset.mpr h.small) h.coprime
  have h1 : expense B ≤ income B := by omega
  have h2 := Nat.mul_le_mul_left (n-243) h1
  rw [Nat.sub_mul,Nat.sub_mul] at h2
  have h3 := Nat.mul_le_mul_right (income B) hn
  have h4 := Nat.mul_le_mul_right (expense B) hn
  omega

variable {F : Family} {t : ℕ} {c : ℤ}

theorem charge (hf : Good F) (hb : Inside n F) (ht : t ≤ 12)
    (hn : 12 ≤ n) (hA : Limited F c t) :
    4*denom^2 * (∑ d ∈ Icc 1 n, bill F c d) ≤
      (n-1)^2 * mass (blocks F c) + 4*denom*(n-1) * gaps (blocks F c) := by
  have he : ∑ d ∈ steps (blocks F c), bill F c d = ∑ d ∈ Icc 1 n, bill F c d := by
    refine sum_subset ((filter_subset _ _).trans (Icc_subset_Icc le_rfl hn)) ?_
    intro d hd h
    by_cases hl : 12 < d
    · exact bill_zero hf ht hA hl
    have hb' : ¬ Blocked (blocks F c) d := fun hg =>
      h (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1,by omega⟩,hg⟩)
    simp [bill,hb']
  rw [← he]
  unfold mass gaps
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hi := regular_bound hf hb (small_factor d (mem_filter.mp hd).1)
  have hx : Blocked (blocks F c) d := (mem_filter.mp hd).2
  simpa only [bill,ite_eq_left hx] using hi

theorem balance (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 244 ≤ n) (ht : t ≤ 12) (hA : Limited F c t) : Balance n F c := by
  have ha := allowed_blocks F c
  have h1 := charge hf hb ht (by omega) hA
  have h2 := zone_sum ha hc
  have h3 := double_sum ha hc
  have h4 := quota_sum ha hc
  have h5 := Nat.mul_le_mul_left (denom^2) (bonferroni n c (blocks F c))
  have h6 := Nat.mul_le_mul_left (n-1) (compare ha (n := n-1) (by omega))
  unfold income expense linearMass at h6
  unfold Balance
  apply (Nat.le_of_mul_le_mul_left _ (show 0 < 4*denom^2 by decide))
  linarith only [h1,h2,h3,h4,h5,h6]


end ReserveGrid.Once
end
end Conjectures.Erdos272
