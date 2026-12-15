module

public import LeanNext.SevenBridgeTest

/-!
Proposition lg:seven. Apply the two numerical prices to the same family.
In the first charge retain one unit for each shorter member. In the
second, charge one to all rooted members and two to the tall avoiders.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint Holes ShortBound
open scoped Classical BigOperators
noncomputable section
variable {n s L P W e : ℕ} {F G : Family} {B D : Block} {c : ℤ}

private theorem minimum_fee (w : Witness F n c B) (sub : G ⊆ crooked F) (D : Block) :
    G.card ≤ PairRay.Hit.totalHit D G 2 := by
  have bound (S : Block) (hs : S ∈ G) : 1 ≤ PairRay.Hit.raised D 2 S := by
    obtain ⟨sf,no⟩ := mem_crooked.mp (sub hs)
    unfold PairRay.Hit.raised
    split
    · exact le_min (by decide) (card_pos.mpr (fringe_ne (w.good.ne w.many sf) no))
    decide
  simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using sum_le_sum bound

private theorem on_large (w : Witness F n c B) (sub : G ⊆ crooked F) (size : D.card ≤ 7)
    (low : 6 ≤ s) (pass : signed n s = true) (large : ∀ S ∈ G, s ≤ S.card) :
    scale n*(4*G.card) ≤
      scale n*(2*PairRay.Hit.totalHit D G 2 + overhead n s 7) +
        rate n s*deficit n (ordinary F) := by
  obtain ⟨p,data⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have fg := union_subset (sub.trans (filter_subset ..)) os
  have l : Data n s (ordinary F) G p := ⟨data.atlas,w.inside.sub fg,w.good.sub fg,
    fun _ hs => (mem_crooked.mp (sub hs)).2,fun _ hs => large _ hs⟩
  exact clip l size low pass

private theorem retain (w : Witness F n c B) (sub : G ⊆ crooked F) (size : D.card ≤ 7)
    (low : 6 ≤ s) (pass : signed n s = true)
    (loss : (G.filter fun S => S.card < s).card ≤ L) :
    scale n*(4*G.card) ≤
      scale n*(2*PairRay.Hit.totalHit D G 2 + 2*L + overhead n s 7) +
        rate n s*deficit n (ordinary F) := by
  let H := G.filter fun S => S.card < s
  let K := G.filter fun S => ¬S.card < s
  have sum : H.card+K.card = G.card := card_filter_add_card_filter_not _
  have mass : PairRay.Hit.totalHit D H 2 + PairRay.Hit.totalHit D K 2 =
      PairRay.Hit.totalHit D G 2 :=
    sum_filter_add_sum_filter_not G (fun S => S.card < s) (PairRay.Hit.raised D 2)
  have one := minimum_fee w (show H ⊆ crooked F from (filter_subset ..).trans sub) D
  have two := on_large w (show K ⊆ crooked F from (filter_subset ..).trans sub) size low pass
    (fun _ hs => le_of_not_gt (mem_filter.mp hs).2)
  have add : 4*G.card + 2*PairRay.Hit.totalHit D K 2 ≤
      4*K.card + 2*PairRay.Hit.totalHit D G 2 + 2*L := by
    change H.card ≤ L at loss
    omega
  linarith only [two,Nat.mul_le_mul_left (scale n) add]

private theorem rooted (w : Witness F n c B) (sub : G ⊆ crooked F) (size : D.card ≤ 7)
    (low : 6 ≤ B.card) (pass : signed n B.card = true) :
    scale n*(4*G.card) ≤
      scale n*(2*PairRay.Hit.totalHit D G 2 + 2*SmallHeight.firstPrice n B.card +
        overhead n B.card 7) + rate n B.card*deficit n (ordinary F) := by
  have one := minimum_fee w ((through_sub G c).trans sub) D
  have two := on_large w ((avoids_sub G c).trans sub) size low pass
    (fun S hs => w.lower S (mem_avoids.mpr
      ⟨(mem_crooked.mp (sub (mem_avoids.mp hs).1)).1,(mem_avoids.mp hs).2⟩))
  have sup : through G c ⊆ crooked (through F c) := by
    intro S hs
    obtain ⟨sg,sc⟩ := mem_through.mp hs
    obtain ⟨sf,no⟩ := mem_crooked.mp (sub sg)
    exact mem_crooked.mpr ⟨mem_through.mpr ⟨sf,sc⟩,no⟩
  have cap : (through G c).card ≤ SmallHeight.firstPrice n B.card := by
    have h := PairRay.rooted w.good w.inside w.point w.misses
    have := card_le_card sup
    unfold SmallHeight.firstPrice
    omega
  have add : 4*G.card + 2*PairRay.Hit.totalHit D (avoids G c) 2 ≤
      4*(avoids G c).card + 2*PairRay.Hit.totalHit D G 2 +
        2*SmallHeight.firstPrice n B.card := by
    have := split_through G c
    rw [PairRay.Hit.split_mass G c]
    omega
  linarith only [two,Nat.mul_le_mul_left (scale n) add]

theorem apply_gate (w : Witness F n c B) (sub : G ⊆ crooked F)
    (low : 6 ≤ s) (height : 6 ≤ B.card) (hn : 0 < n) (hi : n ≤ 299)
    (loss : (G.filter fun S => S.card < s).card ≤ L)
    (price : ∀ {t Q E}, PairRay.Ridge.Price n t Q E →
      ∃ D : Block, D.card ≤ 7 ∧ PairRay.Hit.totalHit D G t + W*e ≤ W*(n+1+Q) + 7*E)
    (pass : gate n B.card s P W e L = true) :
    P + 4*G.card ≤ 4*szabo n + deficit n (ordinary F) := by
  obtain ⟨Z,_,first⟩ := price (PairRay.Ridge.single n)
  have one := SmallHeight.basic_hit w sub Z
  have cap : G.card ≤ plain n W e := by
    change PairRay.Hit.totalHit Z G 1 + W*e ≤ W*(n+1) at first
    unfold plain
    omega
  obtain ⟨D,sz,two⟩ := price
    (PairRay.Channel.rates (by omega : n ≤ 368) (by decide : 2 ≤ 2) (by decide))
  have bill : PairRay.Hit.totalHit D G 2 ≤ raised n W e := by
    change PairRay.Hit.totalHit D G 2 + W*e ≤ W*(n+4) + 168 at two
    unfold raised
    omega
  simp only [gate,Bool.and_eq_true] at pass
  have one₀ := retain w sub sz low pass.1.1 loss
  have two₀ := rooted w sub sz height pass.1.2
  have a := Nat.mul_le_mul_left (2*scale n) bill
  have one' : scale n*(4*G.card) ≤
      scale n*(2*raised n W e+2*L+overhead n s 7) + rate n s*deficit n (ordinary F) := by
    linarith only [one₀,a]
  have two' : scale n*(4*G.card) ≤
      scale n*(2*raised n W e+2*SmallHeight.firstPrice n B.card+overhead n B.card 7) +
        rate n B.card*deficit n (ordinary F) := by
    linarith only [two₀,a]
  refine mix_ok hn cap one' two' ?_
  simpa only [SmallHeight.firstPrice,szabo,base,Nat.choose_two_right,SmallHeight.pairs]
    using pass.2

end
end Conjectures.Erdos272.Middle.SevenBridge
