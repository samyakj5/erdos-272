module

public import LeanNext.SevenBridgeTest

/-!
Retain k−1 exclusions in the wide case of Lemma lg:witness at
second minima 8 through 14. It suffices to check the coefficient at
height k and leading price 294. Both directions of enlargement have
nonnegative slope.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint PairRay.DescentArm PairRay.Hit
open scoped Classical BigOperators
noncomputable section
variable {F G : Family} {B Y I T X : Block} {c u : ℤ} {n k Q t E : ℕ}

def fixedPart (k : ℕ) := (k-1)*(k-2)+2

def exactFee (k j a b : ℕ) : Prop :=
  let w := fixedPart k
  let v := (j-1)*k+a*b
  v ≤ w ∧ 2*(w+k)*(k-1)+2*v*294 ≤
    j*k*(k+j)+a*b*(b+a+2*j)+2*w*294

instance (k j a b : ℕ) : Decidable (exactFee k j a b) := by
  unfold exactFee
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 30000000 in
theorem coefficients : ∀ k j : Fin 15, 8 ≤ k.val → 1 ≤ j.val → j.val+2 ≤ k.val →
    exactFee k.val j.val (k.val-j.val-1) (k.val-j.val) ∧
      (2 ≤ j.val → exactFee k.val j.val (k.val-j.val) (k.val-j.val)) := by
  decide +kernel

private theorem extension {a b j h C : ℕ}
    (hp : 1 ≤ j) (hb : 2 ≤ b) (hj : j+b = k) (hk : 8 ≤ k) (hu : k ≤ 14)
    (hh : k ≤ h) (ha : (2 ≤ j ∧ a=b) ∨ a+1=b) (hc : 294 ≤ C) :
    2*(fixedPart k+h)*(k-1)+2*(h+(j-1)*k+a*b)*C ≤
      j*k*(k+j)+2*k*(h-k)+a*b*(b+a+2*j)+2*(fixedPart k+h)*C := by
  have check : exactFee k j (k-j-1) (k-j) ∧
      (2 ≤ j → exactFee k j (k-j) (k-j)) :=
    coefficients ⟨k,by omega⟩ ⟨j,by omega⟩ hk hp (by change j+2 ≤ k; omega)
  have good : exactFee k j a b := by
    rcases ha with ⟨two,eq⟩ | eq
    · rw [show a = k-j by omega,show b = k-j by omega]
      exact check.2 two
    rw [show a = k-j-1 by omega,show b = k-j by omega]
    exact check.1
  have first := good.1
  have second := good.2
  have rise := Nat.mul_le_mul_right (C-294) first
  rw [Nat.mul_sub,Nat.mul_sub] at rise
  have a₁ := Nat.mul_le_mul_left ((j-1)*k+a*b) hc
  have a₂ := Nat.mul_le_mul_left (fixedPart k) hc
  have advance : ((j-1)*k+a*b)*C + fixedPart k*294 ≤
      ((j-1)*k+a*b)*294+fixedPart k*C := by omega
  have fall := Nat.mul_le_mul_left (h-k) (show k-1 ≤ k by omega)
  linarith only [second,advance,fall,congrArg (fun x => x*(k-1)) (Nat.sub_add_cancel hh)]

set_option maxHeartbeats 1200000 in
theorem wide_hit (w : Witness F n c B) (r : Second F c u Y)
    (hk : 8 ≤ Y.card) (hu : Y.card ≤ 14) (hw : Y.card ≤ B.card) (lo : 294 ≤ n)
    (wide : WorstPoint.Gram.Wide F n Y.card) (hg : G ⊆ F)
    (hd : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ Y.card ∧
      totalHit D G t + (fixedPart Y.card+B.card)*(Y.card-1) ≤
        (fixedPart Y.card+B.card)*(n+1+Q) + Y.card*E := by
  obtain ⟨I,X,T,z⟩ := wide
  let P := G.filter (Hits I)
  let L := G.filter (fun S => ¬Hits I S)
  have hp : P ⊆ F := (filter_subset ..).trans hg
  have hl : L ⊆ F := (filter_subset ..).trans hg
  have hwL : ∀ S ∈ L, S ⊆ board n \ I := by
    intro S hs x hx
    exact mem_sdiff.mpr ⟨w.inside (hl hs) hx,fun hi => (mem_filter.mp hs).2 ⟨x,hi,hx⟩⟩
  have hi : (board n \ I).card + I.card = n := by
    rw [card_sdiff_add_card_eq_card z.left,card_board]
  have ha := z.add
  have hx : I.card+X.card ≤ Y.card := by have := z.either; omega
  have hn := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  have h₁ := WorstPoint.Gram.lagoonCommon (D:=I ∪ X) w r hd hp z.left z.positive
    (by omega) hw hn (by omega) (fun _ hs => (mem_filter.mp hs).2) subset_union_left
  have h₂ := PairRay.Ridge.double (D:=I ∪ X) (k:=T.card) hd (w.good.sub hl) (w.inside.sub hl)
    hwL (sdiff_subset ..) z.right subset_union_right
    (fun _ hs => (z.hit _ (hl hs) (mem_filter.mp hs).2).1)
    (fun _ hx => ⟨T,z.diff _ hx,le_rfl,fun _ hs _ =>
      (z.hit _ (hl hs) (mem_filter.mp hs).2).2⟩) (by omega)
  have h₃ : totalHit (I ∪ X) P t + totalHit (I ∪ X) L t = totalHit (I ∪ X) G t :=
    sum_filter_add_sum_filter_not G (Hits I) (PairRay.Hit.raised (I ∪ X) t)
  have h₄ := extension z.positive z.remaining z.add hk hu hw
    z.either (by omega : 294 ≤ n+1+Q)
  refine ⟨I ∪ X,(card_union_le ..).trans hx,?_⟩
  rw [← h₃]
  linarith only [h₁,h₂,h₄,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right E hx]

end
end Conjectures.Erdos272.Middle.SevenBridge
