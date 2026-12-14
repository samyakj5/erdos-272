module

public import Conjectures.Erdos272.ReduceSecond

/-! The equal-minima incidence estimate for the second alternative of
Lemma lg:witness. Only the charged subfamily needs the overlap restriction.
The avoiders belong to the ambient family. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UniformIncidence
open Finset WorstPoint
open scoped Classical

variable {F G : Family} {n k m : ℕ} {c u x : ℤ} {A B S Y : Block}

def pencil (G : Family) (x : ℤ) : Family := G.filter (fun T => x ∈ T)

/-- A term in the avoiding row certifies at most one row through x. -/
theorem pencil_le_avoider (hf : Good F) (sub : G ⊆ F)
    (linear : ∀ D ∈ G, ∀ E ∈ G, D ≠ E → (D ∩ E).card ≤ 1)
    (hA : A ∈ F) (hx : x ∉ A) :
    (pencil G x).card ≤ A.card := by
  apply count_cert (fun D y => y ∈ D)
  · intro D hd
    obtain ⟨hD, hxd⟩ := mem_filter.mp hd
    exact hf.meets hA (sub hD) (fun e => hx (e.symm ▸ hxd))
  · intro D hd E he y hy hyd hye
    obtain ⟨hD, hxd⟩ := mem_filter.mp hd
    obtain ⟨hE, hxe⟩ := mem_filter.mp he
    by_contra hne
    have hid : y = x := card_le_one.mp (linear D hD E hE hne)
      y (mem_inter.mpr ⟨hyd, hye⟩) x (mem_inter.mpr ⟨hxd, hxe⟩)
    exact hx (hid ▸ hy)

/-- The pencil is bounded even by the local minimum, hence also by h. -/
theorem pencil_le_minimum (w : Witness F n c B) (sub : G ⊆ F)
    (linear : ∀ D ∈ G, ∀ E ∈ G, D ≠ E → (D ∩ E).card ≤ 1) (x : ℤ) :
    ∃ A ∈ avoids F x, (∀ D ∈ avoids F x, A.card ≤ D.card) ∧
      (pencil G x).card ≤ A.card ∧ A.card ≤ B.card := by
  obtain ⟨D, hd, hx, hsize⟩ := w.others x
  have hm : D ∈ avoids F x := mem_avoids.mpr ⟨hd, hx⟩
  obtain ⟨A, ha, hmin⟩ := exists_min_image (avoids F x) card ⟨D, hm⟩
  obtain ⟨hA, hxa⟩ := mem_avoids.mp ha
  exact ⟨A, ha, hmin, pencil_le_avoider w.good sub linear hA hxa,
    (hmin D hm).trans hsize⟩

/-- Deleting the base row from every pencil leaves at most m-1 charges
per point and still covers every other row. -/
theorem count_from_row (hg : Good G) (hs : S ∈ G)
    (cap : ∀ y ∈ S, (pencil G y).card ≤ m) :
    G.card ≤ S.card * (m - 1) + 1 := by
  have rest : (G.erase S).card ≤ S.card * (m - 1) := by
    refine count_cover_le (fun y => (pencil G y).erase S) ?_ (m - 1) ?_
    · intro T ht
      obtain ⟨hne, hT⟩ := mem_erase.mp ht
      obtain ⟨y, hys, hyt⟩ := hg.meets hs hT hne.symm
      exact ⟨y, hys, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hT, hyt⟩⟩⟩
    · intro y hy
      have hsy : S ∈ pencil G y := mem_filter.mpr ⟨hs, hy⟩
      rw [card_erase_of_mem hsy]
      exact Nat.sub_le_sub_right (cap y hy) 1
  rw [card_erase_of_mem hs] at rest
  omega

/-- One base row suffices. The other rows need no size constraint. -/
theorem subfamily_from_row (w : Witness F n c B) (sub : G ⊆ F)
    (linear : ∀ D ∈ G, ∀ E ∈ G, D ≠ E → (D ∩ E).card ≤ 1)
    (hs : S ∈ G) :
    G.card ≤ S.card * (B.card - 1) + 1 := by
  apply count_from_row (w.good.sub sub) hs
  intro y _
  obtain ⟨_, _, _, h₁, h₂⟩ := pencil_le_minimum w sub linear y
  exact h₁.trans h₂

/-- The reserve also works for any selected part of the k-level. -/
theorem subfamily_bound (w : Witness F n c B) (sub : G ⊆ F)
    (linear : ∀ D ∈ G, ∀ E ∈ G, D ≠ E → (D ∩ E).card ≤ 1)
    (uniform : ∀ D ∈ G, D.card = k) (same : B.card = k) :
    G.card ≤ k * (k - 1) + 1 := by
  by_cases he : G.Nonempty
  · obtain ⟨D, hd⟩ := he
    have h := subfamily_from_row w sub linear hd
    rw [uniform D hd, same] at h
    exact h
  rw [not_nonempty_iff_eq_empty.mp he, card_empty]
  exact Nat.zero_le _

/-- Lemma lg:witness, alternative two at h=k. The actual second avoider
is a base row. Smaller members, if present, do not enter the charge. -/
theorem equal_minima (w : Witness F n c B) (r : Second F c u Y)
    (same : B.card = Y.card)
    (single : ∀ D ∈ F.filter (fun T => T.card = Y.card),
      ∀ E ∈ F.filter (fun T => T.card = Y.card), D ≠ E → (D ∩ E).card = 1) :
    (F.filter (fun T => T.card = Y.card)).card ≤ Y.card * (Y.card - 1) + 1 := by
  let L := F.filter (fun T => T.card = Y.card)
  have sub : L ⊆ F := filter_subset ..
  have hy : Y ∈ L := mem_filter.mpr ⟨(mem_avoids.mp r.misses).1, rfl⟩
  have h := subfamily_from_row w sub
    (fun D hd E he ne => (single D hd E he ne).le) hy
  rw [same] at h
  exact h

end Conjectures.Erdos272.Middle.UniformIncidence

