module

public import LeanNext.ADFront

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
Encode the occupied aligned steps through an arbitrary cutoff. For
each root step separately there is one occupied step forcing the
maximum required positive reach. This applies to both the graph
charge and the direct short-progression count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADDepth
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open ADSeries (Occupied)
open ADFront (mixed mem_mixed)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n i j k d g a : ℕ} {c : ℤ}

private def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => (if f 0 then 1 else 0) + 2*pack (fun i => f (i+1)) t

private theorem pack_lt (f : ℕ → Bool) (t : ℕ) : pack f t < 2^t := by
  induction t generalizing f with
  | zero => simp [pack]
  | succ t ih =>
    have := ih (fun i => f (i+1))
    rw [pack,pow_succ]
    split <;> omega

private theorem bit (f : ℕ → Bool) (t i : ℕ) (hi : i < t) :
    pack f t / 2^i % 2 = 1 ↔ f i = true := by
  induction t generalizing f i with
  | zero => omega
  | succ t ih =>
    have half : pack f (t+1) / 2 = pack (fun j => f (j+1)) t := by
      rw [pack]
      split <;> omega
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,pack]
      by_cases hf : f 0 = true
      · rw [ite_eq_left hf]
        exact ⟨fun _ => hf,fun _ => by omega⟩
      rw [ite_eq_right hf]
      exact ⟨fun h => by omega,fun h => (hf h).elim⟩
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,half]
      exact ih _ _ (by omega)

def flagged (k d : ℕ) : Prop := 0 < k ∧ 2 ≤ d ∧ (k-1)/2^(d-2)%2 = 1

instance (k d : ℕ) : Decidable (flagged k d) := by unfold flagged; infer_instance

def Valid (F : Family) (c : ℤ) (g k : ℕ) : Prop :=
  (0 < k ↔ (mixed F c g).Nonempty) ∧
  ∀ i, 2 ≤ i → i ≤ g → (flagged k i ↔ i ∈ mixed F c g)

theorem classify (F : Family) (c : ℤ) (g : ℕ) :
    ∃ k < 2^(g-1)+1, Valid F c g k := by
  by_cases pos : (mixed F c g).Nonempty
  case neg =>
    refine ⟨0,Nat.succ_pos _,⟨by simp [pos],?_⟩⟩
    intro i _ _
    exact ⟨fun h => (Nat.lt_irrefl 0 h.1).elim,fun h => (pos ⟨i,h⟩).elim⟩
  let f : ℕ → Bool := fun i => decide (i+2 ∈ mixed F c g)
  refine ⟨pack f (g-1)+1,by have := pack_lt f (g-1); omega,⟨by simp [pos],?_⟩⟩
  intro i hi top
  have valid := bit f (g-1) (i-2) (by omega)
  simp only [f,Nat.sub_add_cancel hi,decide_eq_true_eq] at valid
  unfold flagged
  rw [Nat.add_sub_cancel]
  exact ⟨fun h => valid.mp h.2.2,fun h => ⟨by omega,hi,valid.mpr h⟩⟩

theorem occupied (v : Valid F c g k) (top : i ≤ g) (mark : flagged k i) :
    Occupied F c i := (mem_mixed.mp ((v.2 i mark.2.1 top).mp mark)).2.2

def peak (k d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if flagged k (j+1) then max (peak k d j) (Nat.lcm (j+1) d/d) else peak k d j

def reach (g k d : ℕ) := if k = 0 then 0 else peak k d g

private theorem peak_step (v : Valid F c g k) (pos : 0 < k) (hd : 0 < d)
    (top : j ≤ g) : ∃ i, Occupied F c i ∧ peak k d j ≤ Nat.lcm i d/d := by
  induction j with
  | zero =>
    obtain ⟨i,hi⟩ := v.1.mp pos
    obtain ⟨lo,_,act⟩ := mem_mixed.mp hi
    refine ⟨i,act,?_⟩
    rw [peak]
    exact (Nat.le_div_iff_mul_le hd).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (Nat.lcm_pos lo hd) (Nat.dvd_lcm_right i d))
  | succ j ih =>
    obtain ⟨i,occ,bound⟩ := ih (by omega)
    rw [peak]
    split
    next mark =>
      rcases le_total (peak k d j) (Nat.lcm (j+1) d/d) with e|e
      · exact ⟨j+1,occupied v top mark,max_le e le_rfl⟩
      exact ⟨i,occ,max_le bound (e.trans bound)⟩
    exact ⟨i,occ,bound⟩

theorem step (v : Valid F c g k) (pos : 0 < k) (hd : 0 < d) :
    ∃ i, Occupied F c i ∧ reach g k d ≤ Nat.lcm i d/d := by
  rw [reach,ite_eq_right pos.ne']
  exact peak_step v pos hd le_rfl

theorem forced (w : Witness F n c W) (hr : Right F c)
    (act : Occupied F c i) (hd : 0 < d) :
    ∀ p ∈ cells (roots F c d) c d, (↑(Nat.lcm i d / d) : ℤ) ≤ p.2 := by
  intro p hp
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  have rootsAt := roots_slice F c d
  have line := rootsAt.line hs
  have hc := rootsAt.star hs
  obtain ⟨x,hx,right,grid⟩ := ADExtended.meeting w hr act
    (step_sub Subset.rfl d (roots_sub F c d hs))
  have div : Nat.lcm i d ∣ (x-c).natAbs :=
    Nat.lcm_dvd (Int.natCast_dvd.mp grid) (Int.natCast_dvd.mp (line.divides hc hx))
  have bound := (Nat.div_mul_le_self (Nat.lcm i d) d).trans
    (Nat.le_of_dvd (show 0 < (x-c).natAbs by omega) div)
  have scaled := Int.ofNat_le.mpr bound
  rw [Nat.cast_mul] at scaled
  apply (pix_le hd).mp
  rw [line.pix_hi hc,pix,mul_comm (d:ℤ)]
  have := le_hi hx
  omega

def rate (g k d : ℕ) := ADReach.rate (reach g k d)

theorem through_price (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 299)
    (v : Valid F c g k) (B : Finset ℕ) (hd : 0 < d)
    (cover : d ∈ mixed F c g → 115*countAt F c d ≤ a) :
    ADFront.Slot (rate g k d) F n c B g d a := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have far : ∀ p ∈ cells (roots F c d) c d, (↑(reach g k d) : ℤ) ≤ p.2 := by
    intro p hp
    by_cases pos : 0 < k
    · obtain ⟨i,act,hi⟩ := step v pos hd
      exact (Int.ofNat_le.mpr hi).trans (forced w hr act hd p hp)
    rw [reach,ite_eq_left (by omega : k = 0)]
    rcases hg with grid|⟨none,_,_⟩
    · exact (mem_box.mp (grid.cells hp)).2.1
    rw [none] at hp
    exact (notMem_empty p hp).elim
  have hp := ADReach.grid_price hg far span ((Nat.div_le_self _ _).trans (by omega))
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  unfold rate
  split
  next h => have := cover h; omega
  omega

end
end Conjectures.Erdos272.Middle.ADDepth
