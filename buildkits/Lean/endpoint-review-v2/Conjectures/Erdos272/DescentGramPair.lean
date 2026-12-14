module

public import Conjectures.Erdos272.DescentGramArithmetic

/-! Apply the smaller slot count to the short or partially overlapping case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Gram
open scoped Classical
open PairRay.DescentArm PairRay.Hit ShortBound
variable {n N k i t Q E : ℕ} {F G : Family} {B Y I T X D : Block} {c u : ℤ}

theorem combine (w : Witness F n c B) (r : Second F c u Y) (hd : Discount n t Q E)
    (hg : G ⊆ F) (z : Blocks F n Y.card I X T) (hk : 4 ≤ Y.card)
    (hw : Y.card ≤ B.card) (hn : B.card ≤ n) (hs : 2*Y.card ≤ n) :
    totalHit (I ∪ X) G t + slots Y.card B.card*(Y.card-2) ≤
      slots Y.card B.card*(n+1+Q)+Y.card*E := by
  let P := G.filter (Hits I)
  let L := G.filter (fun S => ¬Hits I S)
  have hp : P ⊆ F := (filter_subset ..).trans hg
  have hl : L ⊆ F := (filter_subset ..).trans hg
  have hW : ∀ S ∈ L, S ⊆ board n \ I := by
    intro S hS x hx
    exact mem_sdiff.mpr ⟨w.inside (hl hS) hx,fun hi => (mem_filter.mp hS).2 ⟨x,hi,hx⟩⟩
  have hi : (board n \ I).card + I.card = n := by
    rw [card_sdiff_add_card_eq_card z.left,card_board]
  have ha := z.add
  have hx : I.card+X.card ≤ Y.card := by have := z.either; omega
  have h₁ := common (D:=I ∪ X) w r hd hp z.left z.positive (by omega) hw hn hs
    (fun _ hs => (mem_filter.mp hs).2) subset_union_left
  have h₂ := double (D:=I ∪ X) (k:=T.card) hd (w.good.sub hl) (w.inside.sub hl)
    hW (sdiff_subset ..) z.right subset_union_right
    (fun _ hs => (z.hit _ (hl hs) (mem_filter.mp hs).2).1)
    (fun _ hx => ⟨T,z.diff _ hx,le_rfl,fun _ hs _ =>
      (z.hit _ (hl hs) (mem_filter.mp hs).2).2⟩) (by omega)
  have h₃ : totalHit (I ∪ X) P t + totalHit (I ∪ X) L t = totalHit (I ∪ X) G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised (I ∪ X) t)
  have h₄ := cover z.positive z.remaining z.add z.either hk hw (show 2*Y.card ≤ n+1+Q by omega)
  rw [← h₃]
  linarith only [h₁,h₂,h₄,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right E hx]

theorem scale {M L : ℕ} (hm : M+L*(k-2) ≤ L*(n+1+Q)+k*E)
    (hl : k*(k-2) ≤ L) (hN : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k-2) :
    M*unit ≤ L*PairRay.Descent.scaled N i Q E*n := by
  have he : k*E ≤ L*up E i := by
    have hv := Nat.mul_le_mul_left k (up_ge (a:=E) hi)
    have hw := Nat.mul_le_mul_right (up E i) ((Nat.mul_le_mul_left k hi').trans hl)
    linarith only [hv,hw]
  have ha : Q+1+up E i ≤ PairRay.Descent.extra i Q E + (k-2) := by
    unfold PairRay.Descent.extra
    omega
  have hh : M ≤ L*(n+PairRay.Descent.extra i Q E) := by
    linarith only [he,hm,Nat.mul_le_mul_left L ha]
  have hb : PairRay.Descent.extra i Q E*unit ≤ up (PairRay.Descent.extra i Q E*unit) N*n :=
    (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  unfold PairRay.Descent.scaled
  linarith only [Nat.mul_le_mul_right unit hh,Nat.mul_le_mul_left L hb]

theorem Wide.support (z : Wide F n Y.card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : Discount n t Q E)
    (hg : G ⊆ F) (hk : 4 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n)
    (hs : 2*Y.card ≤ n) (hN : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card-2) :
    ∃ D : Block, D.card ≤ Y.card ∧
      totalHit D G t*unit ≤ slots Y.card B.card*PairRay.Descent.scaled N i Q E*n := by
  obtain ⟨I,X,T,ht⟩ := z
  have hl : (I ∪ X).card ≤ Y.card := by
    apply (card_union_le ..).trans
    have := ht.either
    have := ht.add
    omega
  exact ⟨_,hl,scale (combine w r hd hg ht hk hw hn hs) (lower hk hw) hN hn' hi hi'⟩

end WorstPoint.Gram

end
end Conjectures.Erdos272
