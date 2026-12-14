module

public import Conjectures.Erdos272.TerraceApex

/-! A small common set of distinguished fringe labels from three ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Terrace
open Holes CloseRows
open scoped Classical
set_option maxHeartbeats 1500000
variable {n d e s k t p q i j N M Δ H u α β r x y z w : ℕ} {a : ℤ}
    {A F G : Family} {I J K S T Z V U P Q : Block}
    {f g : Block → ℕ} {b c : ℕ → ℕ}

def Frame (n : ℕ) (A : Family) (r m : ℕ) : Prop :=
  ∃ I ∈ A, ∃ V : Block, V.card*unit ≤ m*n ∧ I ⊆ V ∧
    ∀ z ∈ board n, z ∉ V →
      ∃ J ∈ A, z ∈ J ∧ lo J + r ≤ lo I ∧ hi I + r ≤ hi J

theorem frame (h : Atlas n A a) (ha : A.Nonempty)
    (hw : n+1=(exterior n A).card+w)
    (ht : 2*t+2*r < w) (hs : w^2 < 2*t^2+4*A.card)
    (hm : ((exterior n A).card+t)*unit ≤ u*n) :
    Frame n A r u := by
  let B := region A
  have hb : a ∈ B := let ⟨S,hS⟩ := ha; mem_region.mpr ⟨S,hS,h.centre hS⟩
  have hn : B.Nonempty := ⟨a,hb⟩
  have he : B=Icc (lo B) (hi B) := by
    ext x
    rw [mem_Icc]
    refine ⟨fun hx => ⟨lo_le hx,le_hi hx⟩,fun ⟨hl,hr⟩ => ?_⟩
    rcases le_total x a with hu|hu
    · obtain ⟨I,hI,hi⟩ := mem_region.mp (lo_mem hn)
      exact mem_region.mpr ⟨I,hI,segment (h.line hI) hi (h.centre hI) hl hu⟩
    obtain ⟨I,hI,hi⟩ := mem_region.mp (hi_mem hn)
    exact mem_region.mpr ⟨I,hI,segment (h.line hI) (h.centre hI) hi hu hr⟩
  let p := (a+1-lo B).toNat
  let q := (hi B+1-a).toNat
  have hq : p+q+(exterior n A).card=n+1 := by
    have hc : (exterior n A).card+B.card=n := h.cut
    rw [he,Int.card_Icc] at hc
    dsimp [p,q]
    have := lo_le hb
    have := le_hi hb
    omega

  let f (S : Block) := (a-lo S).toNat
  let g (S : Block) := (hi S-a).toNat
  have hl (S) (hs : S ∈ A) := lo_le (h.centre hs)
  have hr (S) (hs : S ∈ A) := le_hi (h.centre hs)
  have hf (S) (hs : S ∈ A) : f S < p := by
    have := lo_le (show lo S ∈ B from mem_region.mpr ⟨S,hs,lo_mem (h.line hs).ne⟩)
    have := hl S hs
    dsimp [f,p]
    omega
  have hg (S) (hs : S ∈ A) : g S < q := by
    have := le_hi (show hi S ∈ B from mem_region.mpr ⟨S,hs,hi_mem (h.line hs).ne⟩)
    have := hr S hs
    dsimp [g,q]
    omega
  have hj : Trestle.Inject A f g := by
    intro S hs T ht he he'
    have := hl S hs
    have := hl T ht
    have := hr S hs
    have := hr T ht
    dsimp [f,g] at he he'
    exact (h.line hs).ext (h.line ht) (by omega) (by omega)
  have hqp : w=p+q := by omega
  rw [hqp] at hs ht
  obtain ⟨I,hI,J,hJ,K,hK,h₁,h₂,h₃,h₄,h₅⟩ := aperture ht hj hf hg hs
  have := hl I hI
  have := hr I hI
  have := hl J hJ
  have := hr J hJ
  have := hl K hK
  have := hr K hK
  dsimp [f,g] at h₁ h₂ h₃ h₄ h₅
  let E := Icc (lo K) (hi J)
  let V := I ∪ (board n \ E)
  have he : E ⊆ board n := by
    intro y hy
    obtain ⟨hyl,hyr⟩ := mem_Icc.mp hy
    have := mem_board.mp (h.inside hK (lo_mem (h.line hK).ne))
    have := mem_board.mp (h.inside hJ (hi_mem (h.line hJ).ne))
    exact mem_board.mpr ⟨by omega,by omega⟩
  have hv : V.card ≤ (exterior n A).card+t := by
    have hu := card_union_le I (board n \ E)
    have hy := card_sdiff_add_card_eq_card he
    rw [card_board] at hy
    have hi' : I.card=(hi I+1-lo I).toNat := by
      calc
        _ = (Icc (lo I) (hi I)).card := congrArg Finset.card (h.line hI).interval
        _ = _ := Int.card_Icc .. 
    have hk : E.card=(hi J+1-lo K).toNat := Int.card_Icc ..
    exact hu.trans (by omega)
  refine ⟨I,hI,V,(Nat.mul_le_mul_right unit hv).trans hm,subset_union_left,?_⟩
  intro z hz hx
  have hy : z ∈ E := by
    by_contra hy
    exact hx (mem_union_right _ (mem_sdiff.mpr ⟨hz,hy⟩))
  obtain ⟨hyl,hyr⟩ := mem_Icc.mp hy
  rcases le_total z a with he|he
  · exact ⟨K,hK,segment (h.line hK) (lo_mem (h.line hK).ne) (h.centre hK) hyl he,
      by omega,by omega⟩
  exact ⟨J,hJ,segment (h.line hJ) (h.centre hJ) (hi_mem (h.line hJ).ne) he hyr,
    by omega,by omega⟩
end ShortBound.Terrace
end
end Conjectures.Erdos272
