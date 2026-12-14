module

public import Conjectures.Erdos272.PineTree

/-! An interval and its simultaneous expansion occur whenever the endpoint rectangle is large enough. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Pine
open Holes
variable {n r x y : ℕ} {a : ℤ} {A : Family}

def middle (n r : ℕ) : Block := Icc (1+(r:ℤ)) (n-r:ℤ)
def inset (n r : ℕ) (a : ℤ) : Pool := pieces (middle n r) a

theorem inset_iff {p : Pair} : p ∈ inset n r a ↔
    1+(r:ℤ) ≤ p.1 ∧ p.1 ≤ a ∧ a ≤ p.2 ∧ p.2 ≤ (n:ℤ)-r := by
  simp only [inset,pieces,mem_product,mem_filter,middle,mem_Icc]
  omega

private theorem crop_card (n r : ℕ) : (middle n r).card = n-2*r := by
  rw [middle,Int.card_Icc]
  omega

private theorem strips (ha : a ∈ board n) (hr : 2*r ≤ n) :
    (inset n 0 a).card + r*r ≤ (inset n r a).card + r*(n+1) := by
  let L := (a:ℤ).toNat
  let R := ((n:ℤ)-a+1).toNat
  obtain ⟨h₁,h₂⟩ := mem_board.mp ha
  have hh : L+R=n+1 := by unfold L R; omega
  have size (i : ℕ) : (inset n i a).card = (L-i)*(R-i) := by
    have he : inset n i a = (Icc (1+(i:ℤ)) a) ×ˢ (Icc a (n-i:ℤ)) := by
      ext x
      rw [inset_iff,mem_product,mem_Icc,mem_Icc]
      omega
    rw [he,card_product,Int.card_Icc,Int.card_Icc]
    congr 1
    · unfold L
      omega
    unfold R
    omega
  rw [size,size,Nat.sub_zero,Nat.sub_zero,← hh]
  by_cases hl : L < r
  · have hr' : r ≤ R := by omega
    nlinarith only [Nat.mul_le_mul_left (R-r) hl.le,
      congrArg (fun v => v*L) (Nat.sub_add_cancel hr'),
      congrArg (fun v => v*r) (Nat.sub_add_cancel hr'),Nat.zero_le ((L-r)*(R-r))]
  by_cases hu : R < r
  · have hl' : r ≤ L := by omega
    nlinarith only [Nat.mul_le_mul_left (L-r) hu.le,
      congrArg (fun v => v*R) (Nat.sub_add_cancel hl'),
      congrArg (fun v => v*r) (Nat.sub_add_cancel hl'),Nat.zero_le ((L-r)*(R-r))]
  have h₃ := Nat.sub_add_cancel (le_of_not_gt hl)
  have h₄ := Nat.sub_add_cancel (le_of_not_gt hu)
  nlinarith only [congrArg (fun v => v*(R-r)) h₃,congrArg (fun v => v*L) h₄,
    congrArg (fun v => v*r) h₄]

def expand (r : ℕ) (p : Pair) : Pair := (p.1-r,p.2+r)

private theorem expand_inj (r : ℕ) : Function.Injective (expand r) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  simp only [expand,Prod.mk.injEq] at h
  exact Prod.ext (by simp only; omega) (by simp only; omega)

def Gap (A : Family) (r : ℕ) :=
  ∃ I ∈ A, ∃ J ∈ A, lo J = lo I - (r:ℤ) ∧ hi J = hi I + (r:ℤ)

theorem gap (h : Atlas n A a) (hr : 2*r ≤ n)
    (hs : deficit n A + (n+1-4*r)^2 < (n+1-2*r)^2) : Gap A r := by
  have hne : A.Nonempty := by
    have hq := h.eq
    have hh := Nat.pow_le_pow_left (Nat.sub_le (n+1) (2*r)) 2
    apply card_pos.mp
    omega
  obtain ⟨I,hI⟩ := hne
  have ha := h.inside hI (h.centre hI)
  let W := A.image (fun I => (lo I,hi I))
  have hW : W.card = A.card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (h.line hs).ext (h.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hw : W ⊆ inset n 0 a := by
    intro p hp
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    have h₁ := mem_board.mp (h.inside hs (lo_mem (h.line hs).ne))
    have h₂ := mem_board.mp (h.inside hs (hi_mem (h.line hs).ne))
    exact inset_iff.mpr ⟨by simp [h₁.1],lo_le (h.centre hs),le_hi (h.centre hs),by simp [h₂.2]⟩
  let C := inset n r a
  let D := inset n 0 a
  let B := (W ∩ C).image (expand r)
  by_contra hno
  have hb : B ⊆ D \ W := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hc⟩ := mem_inter.mp hq
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · have := inset_iff.mp hc
      apply inset_iff.mpr
      simp only [expand]
      omega
    intro he
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
    obtain ⟨T,ht,hu⟩ := mem_image.mp he
    exact hno ⟨S,hs,T,ht,congrArg Prod.fst hu,congrArg Prod.snd hu⟩
  have hc : C \ W ⊆ D \ W := by
    apply sdiff_subset_sdiff _ Subset.rfl
    intro p hp
    have := inset_iff.mp hp
    apply inset_iff.mpr
    omega
  have he : B ∩ (C \ W) ⊆ (inset n (2*r) a).image (expand r) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    refine mem_image.mpr ⟨q,inset_iff.mpr ?_,rfl⟩
    have h₁ := inset_iff.mp (mem_inter.mp hq).2
    have h₂ := inset_iff.mp (mem_sdiff.mp hp').1
    simp only [expand] at h₂
    omega
  have ht : 4*(inset n (2*r) a).card ≤ (n+1-4*r)^2 := by
    have := pieces_size (middle n (2*r)) a
    rw [crop_card] at this
    by_cases hn : 4*r ≤ n
    · exact this.trans (Nat.pow_le_pow_left (by omega) 2)
    have hm : middle n (2*r) = ∅ := card_eq_zero.mp (by rw [crop_card]; omega)
    simp [inset,pieces,hm]
  have hz := card_le_card (union_subset hb hc)
  rw [card_sdiff_of_subset hw] at hz
  have hw' : W.card ≤ D.card := card_le_card hw
  have hx := card_union_add_card_inter B (C \ W)
  have hy : B.card = (W ∩ C).card := card_image_of_injective _ (expand_inj _)
  have hx' := card_sdiff_add_card_inter C W
  rw [inter_comm] at hx'
  have hz' := (card_le_card he).trans card_image_le
  have hm : D.card + r*r ≤ C.card + r*(n+1) := strips ha hr
  have h₀ : 4*A.card+4*r*r ≤ 4*r*(n+1) + (n+1-4*r)^2 := by
    change (B ∪ (C \ W)).card ≤ D.card - W.card at hz
    rw [mul_assoc 4 r r,mul_assoc 4 r (n+1)]
    omega
  have hh : (n+1-2*r)^2+4*r*(n+1) = (n+1)^2 + 4*r*r := by
    have hv := Nat.sub_add_cancel (show 2*r ≤ n+1 by omega)
    nlinarith only [congrArg (fun v => v*(n+1-2*r)) hv,congrArg (fun v => v*(2*r)) hv,
      congrArg (fun v => v*(n+1)) hv]
  have := h.eq
  nlinarith only [hh,this,h₀,hs]

end ShortBound.Pine
end
end Conjectures.Erdos272
