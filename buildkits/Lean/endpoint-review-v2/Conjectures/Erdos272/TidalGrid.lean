module

public import Conjectures.Erdos272.TidalMoment

/-! Compress one parity class to an interval board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def half (n : ℕ) := (n+1)/2

def project (b x : ℤ) := (x+b)/2

def stretch (b x : ℤ) := 2*x-b

def keep (b x : ℤ) := stretch b (project b x) = x

def tile (b : ℤ) (S : Block) := S.image (project b)

theorem project_mem (hb : 0 ≤ b ∧ b ≤ 1) (hx : x ∈ board n) (he : keep b x) :
    project b x ∈ board (half n) := by
  rw [mem_board] at hx ⊢
  unfold keep stretch project at he
  unfold project half
  omega

theorem tile_line (hs : Line S 2) (he : ∀ x ∈ S, keep b x) : Line (tile b S) 1 := by
  refine ⟨by decide,hs.ne.image _,fun _ _ => by simp,?_⟩
  intro x y w hx hy h₁ h₂ _
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have h₃ := he x hx'
  have h₄ := he y hy'
  unfold keep stretch project at h₃ h₄
  unfold project at h₁ h₂
  have hw : stretch b w ∈ S := by
    refine hs.fills hx' hy' ?_ ?_ ?_
    · unfold stretch; omega
    · unfold stretch; omega
    refine ⟨w - (x+b)/2,?_⟩
    unfold stretch
    omega
  exact mem_image.mpr ⟨_,hw,by unfold project stretch; omega⟩

structure View (n : ℕ) (H K : Family) (b c : ℤ) : Prop where
  flag : 0 ≤ b ∧ b ≤ 1
  size : H.card = K.card
  atlas : Atlas (half n) K c
  lift : ∀ T ∈ K, T.image (stretch b) ∈ H

theorem view (hg : Good H) (hn : Inside n H) (hl : ∀ S ∈ H, Line S 2) :
    ∃ b c K, View n H K b c := by
  obtain ⟨x,hx⟩ : ∃ x, Star H x := by
    by_cases he : H.Nonempty
    · exact hg.anchor he hl
    exact ⟨0,fun _ hh => False.elim (he ⟨_,hh⟩)⟩
  let b := x%2
  have hp : 0 ≤ b ∧ b ≤ 1 := by unfold b; omega
  have he (S) (hs : S ∈ H) (y) (hy : y ∈ S) : keep b y := by
    obtain ⟨k,hk⟩ := (hl S hs).divides (hx hs) hy
    unfold keep stretch project b
    omega
  have inv (S) (hs : S ∈ H) : (tile b S).image (stretch b) = S := by
    rw [tile,image_image]
    ext y
    constructor
    · intro hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      rw [Function.comp_apply,show stretch b (project b w) = w from he S hs w hw]
      exact hw
    intro hy
    exact mem_image.mpr ⟨y,hy,he S hs y hy⟩
  refine ⟨b,project b x,H.image (tile b),hp,?_,⟨?_,?_,?_⟩,?_⟩
  · exact (card_image_iff.mpr (fun S hs T ht hh =>
      (inv S hs).symm.trans ((congrArg (fun W : Block => W.image (stretch b)) hh).trans (inv T ht)))).symm
  · intro T ht y hy
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact project_mem hp (hn hs hy') (he S hs y hy')
  · intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact tile_line (hl _ hs) (he S hs)
  · intro T ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨x,hx hs,rfl⟩
  intro T ht
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
  rw [inv S hs]
  exact hs

end Tidal


end
end Conjectures.Erdos272
