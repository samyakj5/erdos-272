module

public import Conjectures.Erdos272.CragHit
public import Conjectures.Erdos272.ChannelPrices
public import Conjectures.Erdos272.DescentHitTwin
public import Conjectures.Erdos272.PondPrice

/-! Turn the price certificate into an elevated charge for all first hits. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
noncomputable def rates {n t : ℕ} (hM : n ≤ 368) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Ridge.Price n t (channelBase t) (channelExcess t) where
  fee := fee n t
  pair := fun {_ _ _ _ _} hf hb hs hx hy he hd => hitPair hf hb hs hx hy he hd
  sum := channel368 hM ht ht'
end PairRay.Channel

namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm
variable {n N t Q E k i b r : ℕ} {c u : ℤ} {F G : Family} {X Y B I W D : Block}

theorem lagoonCombine (hd : PairRay.Ridge.Price n t Q E) (z : Twins n k b F I X r)
    (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) (hn : 2*k ≤ n) :
    2*totalHit (I ∪ X) G t + (I.card*r*(r+I.card)+2*X.card^2*k) ≤
      2*(I.card*r+X.card^2)*(n+1+Q) + 2*k*E := by
  let P := G.filter (Hits I)
  let L := G.filter (fun S => ¬Hits I S)
  have hp : P ⊆ F := (filter_subset ..).trans hg
  have hl : L ⊆ F := (filter_subset ..).trans hg
  have hw : ∀ S ∈ L, S ⊆ board n \ I := by
    intro S hs x hx
    exact mem_sdiff.mpr ⟨hb (hl hs) hx,fun hi => (mem_filter.mp hs).2 ⟨x,hi,hx⟩⟩
  have hi : (board n \ I).card + I.card = n := by
    rw [card_sdiff_add_card_eq_card z.left,card_board]
  have hq := z.limit
  have hk := z.add
  have h1 := PairRay.Ridge.double (D:=I ∪ X) hd (hf.sub hp) (hb.sub hp) (fun _ hs => hb (hp hs)) Subset.rfl z.left subset_union_left
    (fun _ hs => (mem_filter.mp hs).2) (DescentArm.gate_sub z.common hp)
    (by rw [card_board]; omega)
  have h2 := PairRay.Ridge.double (D:=I ∪ X) hd (hf.sub hl) (hb.sub hl) hw (sdiff_subset ..) z.right subset_union_right
    (fun _ hs => z.cover _ (hl hs) (mem_filter.mp hs).2)
    (DescentArm.gate_sub z.rest (filter_subset_filter _ hg)) (by omega)
  have h3 : totalHit (I ∪ X) P t + totalHit (I ∪ X) L t = totalHit (I ∪ X) G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised (I ∪ X) t)
  rw [card_board] at h1
  rw [← h3,← hk]
  linarith only [h1,h2,congrArg (fun x => x*X.card^2) hi]


theorem lagoonTwin (hd : PairRay.Ridge.Price n t Q E) (h : Witness F n c B)
    (z : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ n)
    (hn : 2*Y.card ≤ n) (hl : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i < Y.card) :
    ∃ D : Block, D.card ≤ Y.card ∧
      totalHit D G t*unit ≤ twinSlots Y.card B.card*Descent.scaled N i Q E*n := by
  obtain ⟨I,X,r,ht⟩ := pond_blocks h z hk hw hn
  refine ⟨I ∪ X,(card_union_le ..).trans_eq ht.add,?_⟩
  have he := lagoonCombine hd ht h.good h.inside hg hn
  have ht' := twin_arithmetic ht.lp ht.short ht.add ht.low ht.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  apply twin_normalize _ (twin_slots_lower hk) hl hn' hi hi'
  linarith only [he,ht']

end PairRay.Hit

end
end Conjectures.Erdos272
