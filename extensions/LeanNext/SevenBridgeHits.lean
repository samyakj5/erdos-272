module

public import LeanNext.SmallHeightExtra

/-!
Proposition lg:seven. At k = 7 retain the exact exclusions in the two
parts of the partially overlapping witness bound (Lemma lg:witness).
A genuinely shorter witness saves two more slots.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint PairRay.DescentArm PairRay.Hit
open scoped Classical BigOperators
noncomputable section
variable {F G : Family} {B Y I T X S : Block} {c u : ℤ} {n W e Q t E : ℕ}

def allowedPrice (a b h W e : ℕ) :=
  W = 32+h ∧ e = 6 ∨ W = 30+h ∧ e = 0 ∧ a+1 = b

private theorem slot_cost {a b j h C : ℕ}
    (hp : 1 ≤ j) (hb : 2 ≤ b) (hj : j+b = 7) (hh : 7 ≤ h)
    (ha : (2 ≤ j ∧ a=b) ∨ a+1=b) (hc : 294 ≤ C) (fee : allowedPrice a b h W e) :
    2*W*e+2*(h+(j-1)*7+a*b)*C ≤
      j*7*(7+j)+2*7*(h-7)+a*b*(b+a+2*j)+2*W*C := by
  have cost (h' : a+1=b) : (j-1)*7+a*b ≤ 30 := by
    rw [show a = 7-j-1 by omega,show b = 7-j by omega]
    have hi : j ≤ 5 := by omega
    interval_cases j <;> decide
  rcases fee with ⟨rfl,rfl⟩ | ⟨rfl,rfl,small⟩
  · rcases ha with ⟨hj',ab⟩ | small
    · subst b
      let f := (j-1)*7+a*a
      have f₁ : f ≤ 32 := by
        unfold f
        rw [show a = 7-j by omega]
        have hi : j ≤ 5 := by omega
        interval_cases j <;> decide
      have f₂ : j*7*(7+j)+a*a*(a+a+2*j)+196 = 21*f := by
        unfold f
        rw [show a = 7-j by omega]
        have hi : j ≤ 5 := by omega
        interval_cases j <;> decide
      have save' : 21*32+2*C*f ≤ 21*f+2*C*32 := by
        have p := Nat.mul_le_mul_left (32-f) (by omega : 21 ≤ 2*C)
        linarith only [p,congrArg (fun x => 21*x) (Nat.sub_add_cancel f₁),
          congrArg (fun x => 2*C*x) (Nat.sub_add_cancel f₁)]
      unfold f at save' f₂
      linarith only [f₂,save',Nat.sub_add_cancel hh,hh]
    have p := Nat.mul_le_mul_left (2*C) (cost small)
    linarith only [p,hc,hh,Nat.zero_le (j*7*(7+j)),Nat.zero_le (a*b*(b+a+2*j)),
      Nat.sub_add_cancel hh]
  have p := Nat.mul_le_mul_left (2*C) (cost small)
  linarith only [p,Nat.zero_le (j*7*(7+j)),Nat.zero_le (a*b*(b+a+2*j)),
    Nat.zero_le (2*7*(h-7))]

theorem shortened (w : Witness F n c B) (r : Second F c u Y) (lo : 294 ≤ n)
    (seven : Y.card = 7) (hs : S ∈ F) (small : S.card < 7) :
    ∃ I X T, WorstPoint.Gram.Blocks F n Y.card I X T ∧ X.card+1=T.card := by
  have y := (mem_avoids.mp r.misses).1
  have us : u ∈ S := by
    by_contra no
    have := r.lower S (mem_avoids.mpr ⟨hs,no⟩)
    omega
  let I := S ∩ Y
  let T := Y \ I
  have sub : I ⊆ Y := inter_subset_right
  have len : T.card+I.card = Y.card := card_sdiff_add_card_eq_card sub
  have lt : I.card < S.card :=
    card_lt_card ((ssubset_iff_of_subset inter_subset_left).mpr
      ⟨u,us,fun hi => (mem_avoids.mp r.misses).2 (mem_inter.mp hi).2⟩)
  have hp : 1 ≤ I.card := by
    obtain ⟨z,hz,hz'⟩ := w.good.hits hs y (w.good.ne w.many hs)
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩
  have h₁ : (S \ Y).card ≤ T.card-1 := by
    have : (S \ Y).card+I.card = S.card := card_sdiff_add_card_inter S Y
    omega
  have h₂ : T.card-1 ≤ (board n \ Y).card := by
    have := card_sdiff_add_card_eq_card (w.inside y)
    rw [card_board] at this
    omega
  obtain ⟨X,hX,hX',hv⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff (w.inside hs) Subset.rfl) h₁ h₂
  refine ⟨I,X,T,⟨sub.trans (w.inside y),hX'.trans (sdiff_subset_sdiff Subset.rfl sub),
    hp,by omega,by omega,.inr (by omega),?_,?_⟩,by omega⟩
  · intro R hr no
    obtain ⟨x,xs,xr⟩ := w.good.hits hs hr (w.good.ne w.many hs)
    have xy : x ∉ Y := fun yes => no ⟨x,mem_inter.mpr ⟨xs,yes⟩,xr⟩
    exact ⟨⟨x,hX (mem_sdiff.mpr ⟨xs,xy⟩),xr⟩,
      hit_diff (w.good.hits y hr (w.good.ne w.many y)) no⟩
  exact fun _ hx ht => (mem_sdiff.mp (hX' hx)).2 (mem_sdiff.mp ht).1

set_option maxHeartbeats 1200000 in
theorem hit (w : Witness F n c B) (r : Second F c u Y) (seven : Y.card = 7)
    (hw : Y.card ≤ B.card) (lo : 294 ≤ n)
    (z : WorstPoint.Gram.Blocks F n Y.card I X T)
    (fee : allowedPrice X.card T.card B.card W e)
    (hg : G ⊆ F) (hd : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 7 ∧ totalHit D G t + W*e ≤ W*(n+1+Q) + 7*E := by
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
  have hx : I.card+X.card ≤ 7 := by have := z.either; omega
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
  have h₄ := slot_cost z.positive z.remaining (ha.trans seven) (by omega : 7 ≤ B.card)
    z.either (by omega : 294 ≤ n+1+Q) fee
  refine ⟨I ∪ X,(card_union_le ..).trans hx,?_⟩
  rw [seven] at h₁
  rw [← h₃]
  linarith only [h₁,h₂,h₄,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right E hx]

theorem twin (w : Witness F n c B) (r : Second F c u Y) (seven : Y.card = 7)
    (hw : Y.card ≤ B.card) (lo : 294 ≤ n)
    (hg : G ⊆ F) (hd : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 7 ∧ totalHit D G t + (36+B.card)*6 ≤
      (36+B.card)*(n+1+Q) + 7*E := by
  have height := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  obtain ⟨I,X,p,z⟩ := pond_blocks w r hw height (by omega)
  have h := PairRay.Hit.lagoonCombine hd z w.good w.inside hg (by omega)
  have e := twin_arithmetic z.lp z.short z.add z.low z.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  have bill : totalHit (I ∪ X) G t + twinSlots Y.card B.card*(Y.card-1) ≤
      twinSlots Y.card B.card*(n+1+Q) + Y.card*E := by linarith only [h,e]
  refine ⟨I ∪ X,(card_union_le ..).trans_eq (z.add.trans seven),?_⟩
  rw [twinSlots,seven] at bill
  exact bill

end
end Conjectures.Erdos272.Middle.SevenBridge
