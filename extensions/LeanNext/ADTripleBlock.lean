module

public import LeanNext.ADOuter

/-! Count the union for three ordered obstruction steps, without a
coprimality assumption. The two legs of an exceptional pair are
controlled by the corresponding least common multiples. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTripleBlock
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n i j k : ℕ} {c : ℤ}

def spill (n i j k : ℕ) :=
  upper n (Nat.lcm i j) + upper n (Nat.lcm i k) + upper n (Nat.lcm j k) +
    2*((n-1)/Nat.lcm i k)*((n-1)/Nat.lcm j k)

private theorem leg_bound (hc : c ∈ board n) (hi : 0 < i) (hj : 0 < j) :
    (leg n c i j).card ≤ (n-1)/Nat.lcm i j := by
  rw [ADOuter.overlap]
  have pos := Nat.lcm_pos hi hj
  exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact (zone_raw hc pos).1)

private theorem last (i j : ℕ) :
    ({i} : Finset ℕ).filter (fun x => x < j) = if i < j then {i} else ∅ := by
  ext x
  rw [mem_filter,mem_singleton]
  split
  next h =>
    rw [mem_singleton]
    exact ⟨And.left, fun he => ⟨he, he.symm ▸ h⟩⟩
  next h =>
    refine ⟨fun hx => ?_, fun he => (notMem_empty _ he).elim⟩
    obtain ⟨rfl,hx⟩ := hx
    exact (h hx).elim

theorem pool (hc : c ∈ board n) (pos : 0 < i) (ij : i < j) (jk : j < k) :
    low n i + low n j + low n k + 2*quota n c {i,j,k} ≤
      2*(blockPool n c {i,j,k}).card + spill n i j k := by
  have ik := ij.trans jk
  have pj := pos.trans ij
  have pk := pos.trans ik
  have qi := leg_bound hc pos pk
  have qj := leg_bound hc pj pk
  have charge : quota n c {i,j,k} ≤ ((n-1)/Nat.lcm i k)*((n-1)/Nat.lcm j k) := by
    simpa [quota,before,filter_insert,last,ij.ne,ik.ne,jk.ne,ij,ik,jk,
      not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le] using Nat.mul_le_mul qi qj
  have cover := bonferroni n c {i,j,k}
  simp [double,before,filter_insert,last,ij.ne,ik.ne,jk.ne,ij,ik,jk,
    not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,ADOuter.overlap] at cover
  have li := lower_zone hc pos
  have lj := lower_zone hc pj
  have lk := lower_zone hc pk
  have uij := upper_zone hc (Nat.lcm_pos pos pj)
  have uik := upper_zone hc (Nat.lcm_pos pos pk)
  have ujk := upper_zone hc (Nat.lcm_pos pj pk)
  rw [spill,Nat.mul_assoc 2 ((n-1)/Nat.lcm i k)]
  omega

end
end Conjectures.Erdos272.Middle.ADTripleBlock
