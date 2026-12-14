module

public import Conjectures.Erdos272.CrestPrice

/-! Twin support only needs the larger witness to fit on the board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint

variable {n k b j r : ℕ} {x c u : ℤ} {F G : Family} {X Y B I W : Block}

theorem pond_blocks (h : Witness F n c B) (z : Second F c u Y)
    (hk : Y.card ≤ B.card) (hw : B.card ≤ n) (hn : 2*Y.card ≤ n) :
    ∃ I X r, Twins n Y.card B.card F I X r := by
  have hY := (mem_avoids.mp z.misses).1
  have hit {T : Block} (ht : T ∈ F) {S : Block} (hs : S ∈ F) : Hits T S :=
    h.good.hits ht hs (h.good.ne h.many ht)
  have common (I : Block) : Gate F I B.card := by
    intro x _
    obtain ⟨Z,hz,hx,hl⟩ := h.others x
    exact ⟨Z,hx,hl,fun _ hs _ => hit hz hs⟩
  rcases eq_or_lt_of_le hk with he|he
  · obtain ⟨x,hx⟩ := h.good.ne h.many hY
    obtain ⟨T,ht,hx',ht'⟩ := h.others x
    let I := Y ∩ T
    have hi : I ⊆ Y := inter_subset_left
    obtain ⟨y,hy,hy'⟩ := hit hY ht
    have hp : 1 ≤ I.card := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hy'⟩⟩
    have hr : I.card ≤ Y.card := card_le_card hi
    have ha := card_sdiff_add_card_eq_card hi
    refine ⟨I,Y \ I,B.card,hi.trans (h.inside hY),
      sdiff_subset_sdiff (h.inside hY) Subset.rfl,hp,
      .inr (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun hI => hx' (mem_inter.mp hI).2⟩⟩),by omega,hk,by rw [he],
      by omega,fun _ hs => hit_diff (hit hY hs),common I,?_⟩
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hT := card_sdiff_add_card_eq_card (show I ⊆ T from inter_subset_right)
    refine ⟨T \ I,?_,by omega,fun _ hs _ =>
      hit_diff (hit ht (mem_filter.mp hs).1) (mem_filter.mp hs).2⟩
    exact fun hT => hv' (mem_inter.mpr ⟨hv,(mem_sdiff.mp hT).1⟩)
  have forced (T : Block) (ht : T ∈ F) (hl : T.card ≤ Y.card) : c ∈ T := by
    by_contra hx
    have := h.lower T (mem_avoids.mpr ⟨ht,hx⟩)
    omega
  let I : Block := {c}
  have hx : I ⊆ Y := singleton_subset_iff.mpr (forced Y hY le_rfl)
  have hi : I.card = 1 := card_singleton _
  have ha := card_sdiff_add_card_eq_card hx
  refine ⟨I,Y \ I,B.card,hx.trans (h.inside hY),sdiff_subset_sdiff (h.inside hY) Subset.rfl,
    by omega,.inl hi,by omega,hk,by rw [hi,one_mul,one_mul,add_comm],by omega,fun _ hs => hit_diff (hit hY hs),
    common I,?_⟩
  intro v hv
  have hv' : v ≠ c := fun hv' => (mem_sdiff.mp hv).2 (mem_singleton.mpr hv')
  obtain ⟨T,ht,hn',ht'⟩ := z.rest v hv'
  have hT := card_sdiff_add_card_eq_card (show I ⊆ T from singleton_subset_iff.mpr (forced T ht ht'))
  exact ⟨T \ I,fun hi => hn' (mem_sdiff.mp hi).1,by omega,fun _ hs _ =>
    hit_diff (hit ht (mem_filter.mp hs).1) (mem_filter.mp hs).2⟩

end PairRay.DescentArm
namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm
variable {n N t Q E k i b r : ℕ} {c u : ℤ} {F G : Family} {X Y B I W D : Block}

theorem pond_twin (hd : Discount n t Q E) (h : Witness F n c B)
    (z : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ n)
    (hn : 2*Y.card ≤ n) (hl : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i < Y.card) :
    ∃ D : Block, D.card ≤ Y.card ∧
      totalHit D G t*unit ≤ twinSlots Y.card B.card*Descent.scaled N i Q E*n := by
  obtain ⟨I,X,r,ht⟩ := pond_blocks h z hk hw hn
  refine ⟨I ∪ X,(card_union_le ..).trans_eq ht.add,?_⟩
  have he := combine hd ht h.good h.inside hg hn
  have ht' := twin_arithmetic ht.lp ht.short ht.add ht.low ht.high
    (show 2*Y.card*1 ≤ n+1+Q by omega)
  apply twin_normalize _ (twin_slots_lower hk) hl hn' hi hi'
  linarith only [he,ht']

end PairRay.Hit

namespace ShortBound.Pond
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay.DescentArm
open Crest (armPrice)

theorem give_support (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hn' : n ≤ 631)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ Y.card ∧ PairRay.Hit.totalHit D G t*unit ≤ armPrice lift b k H t*n := by
  have hd := discount631 hn' ht ht'
  have hv : B.card ≤ H*b.ep/b.high :=
    (Nat.le_div_iff_mul_le hhi).mpr (hep.trans (Nat.mul_le_mul_right _ hH))
  cases lift with
  | false =>
    simp only [armPrice,Bool.false_eq_true,ite_false]
    change WorstPoint.Gram.Wide F n Y.card at hc
    obtain ⟨D,hD,he⟩ := hc.support h r hd hg (by omega) hl (by omega) hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-2) (by omega)
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (slots_mono hH hv)))⟩
  | true =>
    simp only [armPrice,ite_true]
    obtain ⟨D,hD,he⟩ := PairRay.Hit.pond_twin hd h r hg hl hw hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-1) (by omega)
    have hu : twinSlots Y.card B.card ≤ (H-1)^2+H*b.ep/b.high :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))⟩

end ShortBound.Pond
end
end Conjectures.Erdos272
