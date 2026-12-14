module

public import Conjectures.Erdos272.BasinCrop

/-! Retain the old label test and permit exceptions only next to an eligible end. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def Budget (k s d : ℕ) (A : Family) (a : ℤ) := 3*s+3 ≤ k ∧ Wide A a s d

def active (n k s d : ℕ) (A : Family) (a z : ℤ) :=
  Budget k s d A a → z ∈ Holes.allowed n A ((k-s-2)*d) ∨
    (a < z ∧ (k-2*s-2)*d ≤ (rightPart n A a).card ∧ hi (region A)-((s:ℤ)+1)*d < z) ∨
    (z ≤ a ∧ (k-2*s-2)*d ≤ (leftPart n A a).card ∧ z < lo (region A)+((s:ℤ)+1)*d)

def zone (n k s d : ℕ) (A : Family) (a : ℤ) :=
  (Holes.allowed n A ((k-2*s-3)*d)).filter (active n k s d A a)

theorem zone_sub : zone n k s d A a ⊆ Holes.allowed n A ((k-2*s-3)*d) :=
  filter_subset ..

theorem fresh_sub : Holes.allowed n A ((k-s-2)*d) ⊆ zone n k s d A a := by
  intro z hz
  have h₁ := Nat.mul_le_mul_right d (show k-2*s-3 ≤ k-s-2 by omega)
  obtain ⟨h₂,h₃⟩ := mem_allowed.mp hz
  exact mem_filter.mpr ⟨mem_allowed.mpr ⟨h₂,h₁.trans h₃⟩,fun _ => .inl hz⟩

theorem safe_sub (hsafe : Safe n k s d A a) :
    zone n k s d A a ⊆ Holes.allowed n A ((k-s-2)*d) := by
  intro z hz
  have hm := (mem_filter.mp hz).2 (show Budget k s d A a from ⟨hsafe.2.1,hsafe.1⟩)
  have := sides n A a
  have := hsafe.2.2
  rcases hm with he|he|he
  · exact he
  · omega
  omega

theorem mask (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) : active n k s d A a z := by
  rintro ⟨hk,hw⟩
  by_cases ht : (k-s-2)*d ≤ (away n A z).card
  · exact .inl (mem_allowed.mpr ⟨h.inside hs (mem_sdiff.mp hz).1,ht⟩)
  have ho := outside l h hf hs hz hw hk (by omega)
  obtain ⟨J,hJ,hL,hR⟩ := hw.grow
  have hr : hi J ≤ hi (region A) := le_hi
    (mem_region.mpr ⟨J,hJ,hi_mem (l.atlas.line hJ).ne⟩)
  have hl : lo (region A) ≤ lo J := lo_le
    (mem_region.mpr ⟨J,hJ,lo_mem (l.atlas.line hJ).ne⟩)
  rcases ho with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [mem_Ioc] at h₂
    exact .inr (.inl ⟨by omega,h₁,h₂.1⟩)
  rw [mem_Ico] at h₂
  exact .inr (.inr ⟨by omega,h₁,h₂.2⟩)

theorem make (l : Data n k A G a) (hk : 3*s+2 ≤ k) (hd : 0 < d) :
    Batch n k s d (zone n k s d A a) (atStep G s d) := by
  have h := l.make hk hd
  have hf : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  exact ⟨h.good,h.inside,h.long,h.step_pos,h.size,h.line,h.count,h.positive,
    fun _ hs _ hz => mem_filter.mpr ⟨h.labels hs hz,mask l h hf hs hz⟩⟩

theorem left (ha : Atlas n A a) (hx : x ∈ zone n k s d A a) (hl : x ≤ a)
    (hy : y ∈ board n) (hyx : y ≤ x) : y ∈ zone n k s d A a := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ha.left hx hl hy hyx,fun hb => ?_⟩
  rcases h hb with he|he|he
  · exact .inl (ha.left he hl hy hyx)
  · omega
  exact .inr (.inr ⟨by omega,he.2.1,by omega⟩)

theorem right (ha : Atlas n A a) (hx : x ∈ zone n k s d A a) (hl : a < x)
    (hy : y ∈ board n) (hxy : x ≤ y) : y ∈ zone n k s d A a := by
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ha.right hx hl.le hy hxy,fun hb => ?_⟩
  rcases h hb with he|he|he
  · exact .inl (ha.right he hl.le hy hxy)
  · exact .inr (.inl ⟨by omega,he.2.1,by omega⟩)
  omega

theorem per_grid (ha : Atlas n A a) (hg : SameGrid T d) (hd : 0 < d)
    (hs : T ⊆ zone n k s d A a) : T.card*d ≤ (zone n k s d A a).card + 2*d := by
  have hb (x) (hx : x ∈ zone n k s d A a) := (mem_allowed.mp (zone_sub hx)).1
  apply two_tails (a:=a) hg hs hd
  · intro x y z hx hy h₁ h₂
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have hz := solid_board n (hb _ hx) (hb _ hy) h₁ h₂
    exact mem_filter.mpr ⟨left ha hy hl hz h₂,h₂.trans hl⟩
  intro x y z hx hy h₁ h₂
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  have hz := solid_board n (hb _ hx) (hb _ hy) h₁ h₂
  exact mem_filter.mpr ⟨right ha hx (by omega) hz h₁,by omega⟩

end ShortBound.Basin

end
end Conjectures.Erdos272
