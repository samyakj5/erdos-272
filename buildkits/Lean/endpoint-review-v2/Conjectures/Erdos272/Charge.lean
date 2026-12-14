module

public import Conjectures.Erdos272.Filling

/-! Counting pairs meeting a specified subset of a grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


def touching (S T : Block) := pairs S \ pairs (S \ T)
def area (w h : ℚ) := w*h-h^2/2
def overlap (c d l r : ℕ) (B : Block) :=
  (marks l r).filter fun i => pix c d i ∈ B

@[simp] theorem mem_touching : u ∈ touching S T ↔ u ∈ pairs S ∧ (u.1 ∈ T ∨ u.2 ∈ T) := by
  simp only [touching,mem_sdiff,mem_pairs]; tauto

theorem touching_sub (S T : Block) : touching S T ⊆ pairs S := sdiff_subset

theorem pair_rational (S : Block) :
    2*((pairs S).card:ℚ)+S.card = (S.card:ℚ)^2 := by
  rw [sq]; exact_mod_cast pairs_card S

theorem touching_count (hs : T ⊆ S) :
    ((touching S T).card:ℚ) = area S.card T.card - T.card/2 := by
  have he : ((S \ T).card:ℚ)+T.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hq : ((touching S T).card:ℚ)+(pairs (S \ T)).card = (pairs S).card := by
    unfold touching
    exact_mod_cast card_sdiff_add_card_eq_card (pairs_mono (sdiff_subset (s := S) (t := T)))
  have ht := pair_rational (S \ T)
  rw [show ((S \ T).card:ℚ) = (S.card:ℚ)-T.card by linarith only [he]] at ht
  unfold area
  linarith only [ht,hq,pair_rational S]

theorem area_mono {w h k : ℚ} (hh : h ≤ k) (hk : k ≤ w) :
    area w h ≤ area w k := by
  unfold area
  linarith only [mul_nonneg (sub_nonneg.mpr hh)
    (show 0 ≤ 2*w-k-h by linarith only [hh,hk])]

theorem area_nonneg {w h : ℚ} (hh : 0 ≤ h) (hk : h ≤ w) : 0 ≤ area w h := by
  simpa [area] using area_mono hh hk

theorem area_first {w h W : ℚ} (hh : 0 ≤ h) (hk : w ≤ W) : area w h ≤ area W h :=
  by unfold area; linarith only [mul_le_mul_of_nonneg_right hk hh]

theorem area_scale (a w h : ℚ) : area (w*a) (h*a) = area w h * a^2 := by
  unfold area; ring

@[simp] theorem mem_overlap :
    x ∈ overlap c d l r B ↔ x ∈ marks l r ∧ pix c d x ∈ B := mem_filter

theorem overlap_sub (c d l r : ℕ) (B : Block) : overlap c d l r B ⊆ marks l r := filter_subset ..

theorem overlap_le (c d l r : ℕ) (B : Block) :
    (overlap c d l r B).card ≤ l+r := by
  simpa using card_le_card (overlap_sub c d l r B)

theorem overlap_paid (h : u ∈ touching (marks l r) (overlap c d l r B)) (n : ℕ) :
    expandPair c d u ∉ ban n c B := by
  intro hm
  obtain ⟨h1,h2,_⟩ := mem_pairs.mp hm
  rcases (mem_touching.mp h).2 with hx|hy
  · exact (mem_miss.mp h1).2.2 (mem_overlap.mp hx).2
  exact (mem_miss.mp h2).2.2 (mem_overlap.mp hy).2

theorem Frame.fill_all (h : Frame A c p d l m r) (hd : 0 < d) (n : ℕ) (B : Block) :
    (A.card:ℚ) + area (l+r) (overlap c d l r B).card ≤
      (l:ℚ)*((r-m:ℕ):ℚ) + 2*((l:ℚ)+r+1) + (covered A c \ ban n c B).card := by
  let H := overlap c d l r B
  let P := touching (marks l r) H
  have he := h.grid.fill (P := P) (Q := covered A c \ ban n c B) h.stop
    (touching_sub ..) (expandPair c d) (pair_inj _ hd)
    (fun u hu hs => mem_sdiff.mpr
      ⟨h.occupied hd (touching_sub _ _ hu) hs,overlap_paid hu n⟩)
  rw [h.slice.count] at he
  have he' : (A.card:ℚ)+P.card ≤ (l:ℚ)*((r-m:ℕ):ℚ)+(l+r+1)+(covered A c \ ban n c B).card := by
    exact_mod_cast he
  have ht := touching_count (overlap_sub c d l r B)
  rw [marks_card,Nat.cast_add] at ht
  have hv : ((overlap c d l r B).card:ℚ) ≤ l+r := by exact_mod_cast overlap_le c d l r B
  dsimp [P,H] at he'
  linarith only [he',ht,hv,Nat.cast_nonneg (α:=ℚ) l,Nat.cast_nonneg (α:=ℚ) r]

theorem Frame.fill_prim (h : Frame A c p d l m r) (hd : 0 < d) (n : ℕ) (B : Block) :
    A.card + (touching (marks l r) (overlap c d l r B) ∩ prim l r).card ≤
      l*(r-m)+(l+r+1)+(tokens A c d \ ban n c B).card := by
  rw [← h.slice.count]
  apply h.grid.fill h.stop (inter_subset_left.trans (touching_sub ..))
    (expandPair c d) (pair_inj _ hd)
  intro u hu hs
  obtain ⟨ht,hp⟩ := mem_inter.mp hu
  refine mem_sdiff.mpr ⟨mem_tokens.mpr ⟨h.occupied hd (touching_sub _ _ ht) hs,?_⟩,
    overlap_paid ht n⟩
  have hg := (mem_prim.mp hp).2.2.2
  simp [spanStep,expandPair,pix,Int.gcd_mul_left,hg]

end
end Conjectures.Erdos272
