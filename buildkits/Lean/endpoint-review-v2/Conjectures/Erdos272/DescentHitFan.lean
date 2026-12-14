module

public import Conjectures.Erdos272.DescentHitTwin
public import Conjectures.Erdos272.SlopeSteps

/-! Repeated fringe points with cores hitting a small witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Hit
open scoped Classical
open CloseRows Holes PairRay.DescentArm Slope Reach
variable {n N d k H s t v : ℕ} {S D Z : Block} {G : Family}

def Base (G : Family) (H : ℕ) :=
  ∃ D : Block, D.card ≤ H ∧ ∀ S ∈ G, Hits D (core S)

theorem Base.sub {F : Family} (h : Base G H) (hi : F ⊆ G) : Base F H := by
  obtain ⟨D,hD,h⟩ := h
  exact ⟨D,hD,fun S hs => h S (hi hs)⟩

theorem pair_fan (h : Batch n k s d Z G) (x z : ℤ) :
    (here (fans G z) core x).card ≤ 2 := by
  have hc (y : ℤ) : (here (fans G z) (short d) y).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨ht,hy⟩ := mem_filter.mp ht
    obtain ⟨hs,hz⟩ := mem_filter.mp hs
    obtain ⟨ht,hz'⟩ := mem_filter.mp ht
    exact h.exclusive hs ht hz hz' hx hy
  apply le_trans _ (Nat.add_le_add (hc x) (hc (x+((s:ℤ)+1)*d)))
  apply count_union
  intro S hs
  obtain ⟨hs,hx⟩ := mem_filter.mp hs
  rcases h.split (mem_filter.mp hs).1 hx with h₁|h₂
  · exact .inl (mem_filter.mpr ⟨hs,h₁⟩)
  exact .inr (mem_filter.mpr ⟨hs,h₂⟩)

theorem witness_fan (h : Batch n k s d Z G) (hD : Base G H) (z : ℤ) :
    (fans G z).card ≤ 2*H := by
  obtain ⟨D,hl,hb⟩ := hD
  rw [mul_comm]
  apply le_trans _ (Nat.mul_le_mul_right 2 hl)
  apply count_cover_le (here (fans G z) core) _ 2 (fun x _ => pair_fan h x z)
  intro S hs
  obtain ⟨x,hx,hy⟩ := hb S (mem_filter.mp hs).1
  exact ⟨x,hx,mem_filter.mpr ⟨hs,hy⟩⟩

theorem column_fan (h : Batch n k s d Z G) (hD : Base G H)
    (hv : ∀ x z, (fans (column G d x) z).card ≤ v) (z : ℤ) :
    (fans G z).card ≤ min d H * v := by
  let V := Ico (0:ℤ) d
  obtain ⟨D,hl,hb⟩ := hD
  have hd : 0 < (d:ℤ) := by exact_mod_cast h.step_pos
  have h₀ : V.card = d := by simp [V,Int.card_Ico]
  rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · rw [← h₀]
    apply count_cover_le (fun x => fans (column G d x) z) _ v (fun x _ => hv x z)
    intro S hs
    obtain ⟨hs,hz⟩ := mem_filter.mp hs
    let a := lo (core S)
    refine ⟨a % d,mem_Ico.mpr ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩,
      mem_filter.mpr ⟨mem_column.mpr ⟨hs,?_⟩,hz⟩⟩
    exact ⟨a/d,by have := Int.emod_add_mul_ediv a d; unfold a at *; omega⟩
  apply le_trans _ (Nat.mul_le_mul_right v hl)
  apply count_cover_le (fun x => fans (column G d x) z) _ v (fun x _ => hv x z)
  intro S hs
  obtain ⟨hs,hz⟩ := mem_filter.mp hs
  obtain ⟨x,hx,hy⟩ := hb S hs
  exact ⟨x,hx,mem_filter.mpr ⟨h.entry hs hy,hz⟩⟩

end ShortBound.Hit

end
end Conjectures.Erdos272
