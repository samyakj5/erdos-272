module

public import LeanNext.SevenBridgeHiddenFan

/-! A small centered ordinary interval from the deficit in the visible
region. Used when the exterior can contain most of a core at a small
step, in the estimates of Proposition lg:seven. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset ShortBound Holes
open scoped Classical BigOperators
noncomputable section

variable {n d m R : ℕ} {A : Family} {a : ℤ}

def Hides (n d m : ℕ) (A : Family) : Prop :=
  n ≤ m ∨ ∃ R : ℕ,
    let b := R+3*d
    let N := n-(exterior n A).card
    2*R+1 ≤ m ∧ 2*b ≤ N ∧ b*(N+1-b) < A.card ∧
      (N+1)^2 < 4*A.card+4*(R+1)^2

private theorem margin {x y b M N : ℕ} (eq : x+y=N+1)
    (wide : 2*b ≤ N) (sm : b*(N+1-b) < M) (large : M ≤ x*y) : b < x := by
  by_contra! no
  have diff := mul_nonneg (show 0 ≤ (b : ℤ)-x by omega)
    (show 0 ≤ (y : ℤ)-b by omega)
  zify [show b ≤ N+1 by omega] at sm large eq
  nlinarith only [diff,sm,large,congrArg (fun v => (v : ℤ)*b) eq]

set_option maxHeartbeats 1000000 in
theorem middle_interval (l : Atlas n A a)
    (wide : 2*(R+3*d) ≤ (region A).card)
    (low : (R+3*d)*((region A).card+1-(R+3*d)) < A.card)
    (high : ((region A).card+1)^2 < 4*A.card+4*(R+1)^2) :
    ∃ J ∈ A, J.card ≤ 2*R+1 ∧ ∀ x ∈ J,
      lo (region A)+3*(d:ℤ) ≤ x ∧ x+3*(d:ℤ) ≤ hi (region A) := by
  obtain ⟨I,hI⟩ := card_pos.mp (Nat.zero_lt_of_lt low)
  have mid : a ∈ region A := mem_region.mpr ⟨I,hI,l.centre hI⟩
  have pos : (region A).Nonempty := ⟨a,mid⟩
  let p := lo (region A)
  let q := hi (region A)
  have pa : p ≤ a := lo_le mid
  have aq : a ≤ q := le_hi mid
  have pp : p ∈ region A := lo_mem pos
  have qq : q ∈ region A := hi_mem pos
  have eq : region A = Icc p q := by
    ext x
    exact ⟨fun h => mem_Icc.mpr ⟨lo_le h,le_hi h⟩,
      fun h => l.between pp qq (mem_Icc.mp h).1 (mem_Icc.mp h).2⟩
  let X := (a+1-p).toNat
  let Y := (q+1-a).toNat
  have xy : X+Y = (region A).card+1 := by
    rw [eq,Int.card_Icc]
    unfold X Y
    omega
  let G := Icc p a ×ˢ Icc a q
  have sg : G.card = X*Y := by
    unfold G
    rw [card_product,Int.card_Icc,Int.card_Icc]
  let f := fun J : Block => (lo J,hi J)
  have sf : (A.image f).card = A.card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (l.line hs).ext (l.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have sub : A.image f ⊆ G := by
    intro e he
    obtain ⟨J,hj,rfl⟩ := mem_image.mp he
    have fl : lo J ∈ region A := mem_region.mpr ⟨J,hj,lo_mem (l.line hj).ne⟩
    have fr : hi J ∈ region A := mem_region.mpr ⟨J,hj,hi_mem (l.line hj).ne⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨lo_le fl,lo_le (l.centre hj)⟩,
      mem_Icc.mpr ⟨le_hi (l.centre hj),le_hi fr⟩⟩
  have size : A.card ≤ X*Y := by simpa only [sf,sg] using card_le_card sub
  have xm : R+3*d < X := margin xy wide low size
  have ym : R+3*d < Y := margin ((add_comm Y X).trans xy) wide low
    (size.trans_eq (mul_comm X Y))
  unfold X at xm
  unfold Y at ym
  let P := Icc (a-(R:ℤ)) a ×ˢ Icc a (a+R)
  have ps : P ⊆ G := by
    intro e he
    obtain ⟨l₁,l₂⟩ := mem_product.mp he
    exact mem_product.mpr ⟨mem_Icc.mpr
      ⟨le_trans (by omega : p ≤ a-(R:ℤ)) (mem_Icc.mp l₁).1,(mem_Icc.mp l₁).2⟩,
      mem_Icc.mpr ⟨(mem_Icc.mp l₂).1,le_trans (mem_Icc.mp l₂).2 (by omega : a+(R:ℤ) ≤ q)⟩⟩
  have count : P.card = (R+1)^2 := by
    unfold P
    rw [card_product,Int.card_Icc,Int.card_Icc,sq]
    congr 1 <;> omega
  have inter : ¬Disjoint (A.image f) P := by
    intro no
    have total := card_le_card (union_subset sub ps)
    rw [card_union_of_disjoint no,sf,count,sg] at total
    have bound : 4*(X*Y) ≤ ((region A).card+1)^2 := by
      rw [← xy]
      nlinarith only [sq_nonneg ((X:ℤ)-Y)]
    omega
  obtain ⟨e,he,hp⟩ := not_disjoint_iff.mp inter
  obtain ⟨J,hj,rfl⟩ := mem_image.mp he
  have bottom : a-(R:ℤ) ≤ lo J := (mem_Icc.mp (mem_product.mp hp).1).1
  have top : hi J ≤ a+R := (mem_Icc.mp (mem_product.mp hp).2).2
  refine ⟨J,hj,?_,?_⟩
  · have card := congrArg Finset.card (l.line hj).interval
    rw [Int.card_Icc] at card
    omega
  intro x hx
  have := lo_le hx
  have := le_hi hx
  change p+3*(d:ℤ) ≤ x ∧ x+3*(d:ℤ) ≤ q
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
