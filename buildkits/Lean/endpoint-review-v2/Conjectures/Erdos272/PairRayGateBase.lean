module

public import Conjectures.Erdos272.Spine

/-! Reserving endpoints of right-side intervals. No assumption on the width of a central interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

/-- Reserve the endpoints of open intervals belonging to the family. -/
def openings (F : Family) (n : ℕ) (c : ℤ) : Pool :=
  (links c (board n)).filter fun i => c < i.1 ∧ Ioo i.1 i.2 ∈ F

theorem openings_sub (F : Family) (n : ℕ) (c : ℤ) :
    openings F n c ⊆ links c (board n) := filter_subset ..

theorem open_mem (h : i ∈ openings F n c) : Ioo i.1 i.2 ∈ F :=
  (mem_filter.mp h).2.2

theorem open_start (h : i ∈ openings F n c) : c < i.1 :=
  (mem_filter.mp h).2.1

theorem open_end (h : i ∈ openings F n c) : i.2 ∈ board n :=
  (mem_links.mp (openings_sub _ _ _ h)).2.1

/-- All openings cross the greatest left endpoint. -/
structure Cut (F : Family) (n : ℕ) (c a : ℤ) : Prop where
  pos : c < a
  across : ∀ i ∈ openings F n c, i.1 ≤ a ∧ a < i.2
  reaches : ∀ S ∈ through F c, a < hi S

theorem cut_exists (hf : Good F) (hn : 2 ≤ F.card) (hs : (openings F n c).Nonempty) :
    ∃ a, Cut F n c a := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ Prod.fst hs
  have hI := open_mem hi
  have hne := hf.ne hn hI
  refine ⟨i.1,open_start hi,?_,?_⟩
  · intro j hj
    obtain ⟨z,hz,hz'⟩ := hf.hits hI (open_mem hj) hne
    exact ⟨hmax _ hj,(mem_Ioo.mp hz).1.trans (mem_Ioo.mp hz').2⟩
  · intro S hS
    obtain ⟨z,hz,hz'⟩ := hf.hits hI (through_sub _ _ hS) hne
    exact lt_of_lt_of_le (mem_Ioo.mp hz).1 (le_hi hz')

/-- A progression through c has no point between consecutive positions on its grid. -/
theorem no_opening (hf : Good F) (hs : S ∈ F) (hcs : c ∈ S) (he : Line T d) (hc : c ∈ T) (x : ℤ)
    (ht : ∀ z ∈ S, z < pix c d (x+1) → z ∈ T) :
    (pix c d x, pix c d (x+1)) ∉ openings F n c := by
  intro hi
  have hg := open_mem hi
  dsimp only at hg
  have hne : S.Nonempty := ⟨_,hcs⟩
  obtain ⟨z,hz,hz'⟩ := hf.hits hs hg hne
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hz'
  obtain ⟨j,_,_,hj⟩ := he.mem_cell hc (ht z hz hr)
  rw [← hj,pix_lt he.pos] at hl hr
  omega

theorem cut_index (hd : 0 < d) (ha : c < a) :
    ∃ q : ℕ, pix c d q ≤ a ∧ a < pix c d (q+1 : ℤ) := by
  let q := (a-c).toNat / d
  have h1 : q*d ≤ (a-c).toNat := Nat.div_mul_le_self _ _
  have h2 : (a-c).toNat < (q+1)*d := by
    by_contra! h
    have hm : q+1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr h
    omega
  have h1' := Int.ofNat_le.mpr h1
  have h2' := Int.ofNat_lt.mpr h2
  push_cast at h1' h2'
  rw [Int.toNat_of_nonneg (by omega)] at h1' h2'
  exact ⟨q, by unfold pix; linarith, by unfold pix; linarith⟩

end GatePay

end
end Conjectures.Erdos272
