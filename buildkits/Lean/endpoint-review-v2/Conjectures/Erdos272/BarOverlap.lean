module

public import Conjectures.Erdos272.BarFrame

/-! Charge the common points and the two disjoint remainders separately. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Bar
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

theorem combine (w : Witness F n c B) (z : Second F c x Y)
    (hd : Discount n t Q E)
    (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S)
    (hh : Y.card < B.card) (hn : 2*Y.card ≤ n) (f : Frame n Y.card r c G I X T) :
    2*totalHit (I ∪ X) G t + slots Y.card r*(Y.card-1) ≤
      2*slots Y.card r*(n+Q) + 2*(Y.card-1)*E := by
  let D := I ∪ X
  let W := (board n).erase c
  let A := G.filter (Hits I)
  let L := G.filter (fun S => ¬Hits I S)
  let j := Y.card-1
  have card : W.card+1=n := (card_erase_add_one w.point).trans (card_board n)
  have sub : ∀ S ∈ G, S ⊆ W :=
    fun S hS y hy => mem_erase.mpr ⟨fun h => hp S hS (h ▸ hy),w.inside (hg hS) hy⟩
  have ha : A ⊆ G := filter_subset ..
  have hl : L ⊆ G := filter_subset ..
  have cap := f.cap
  have short := f.short
  have hW : ∀ S ∈ L, S ⊆ W \ I := by
    intro S hS y hy
    exact mem_sdiff.mpr ⟨sub S (hl hS) hy,fun hi => (mem_filter.mp hS).2 ⟨y,hi,hy⟩⟩
  have rest (y) (hy : y ∈ I) : ∃ U : Block, y ∉ U ∧ U.card ≤ j ∧
      ∀ S ∈ A, y ∈ S → ∃ z ∈ U, z ∈ S := by
    obtain ⟨U,hU,hy',hsize⟩ := z.rest y (mem_erase.mp (f.left hy)).1
    have hc : c ∈ U := by
      by_contra hv
      exact hh.not_ge ((w.lower U (mem_avoids.mpr ⟨hU,hv⟩)).trans hsize)
    refine ⟨U.erase c,fun he => hy' (mem_erase.mp he).2,?_,?_⟩
    · rw [card_erase_of_mem hc]
      exact Nat.sub_le_sub_right hsize _
    intro S hS _
    obtain ⟨v,hv,hv'⟩ := w.good.hits hU (hg (ha hS)) (w.good.ne w.many hU)
    exact ⟨v,mem_erase.mpr ⟨fun h => hp S (ha hS) (h ▸ hv'),hv⟩,hv'⟩
  have h₁ := double (D:=D) hd (w.good.sub (ha.trans hg)) (w.inside.sub (ha.trans hg))
    (W:=W) (fun _ hS => sub _ (ha hS)) (erase_subset ..) f.left subset_union_left
    (fun _ hS => (mem_filter.mp hS).2) rest (by unfold j; omega)
  have cI : (W \ I).card+I.card = W.card := card_sdiff_add_card_eq_card f.left
  have h₂ := double (D:=D) (k:=T.card) hd (w.good.sub (hl.trans hg)) (w.inside.sub (hl.trans hg))
    hW ((sdiff_subset ..).trans (erase_subset ..)) f.right subset_union_right
    (fun _ hS => (f.cover _ (hl hS) (mem_filter.mp hS).2).1)
    (fun _ hX => ⟨T,f.sep _ hX,le_rfl,fun _ hS _ =>
      (f.cover _ (hl hS) (mem_filter.mp hS).2).2⟩) (by omega)
  have h₃ : totalHit D A t + totalHit D L t = totalHit D G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised D t)
  have h₄ : X.card*T.card*j ≤ X.card*T.card*(2*I.card+X.card+T.card) := by
    rcases f.side with he|he
    · simp [he]
    exact Nat.mul_le_mul_left _ he
  let u := I.card*j+X.card*T.card
  have h₅ : 2*totalHit D G t+u*j ≤ 2*u*(n+Q)+2*j*E := by
    have h₆ : I.card+X.card ≤ j := cap
    unfold u
    nlinarith only [h₁,h₂,h₃,h₄,Nat.zero_le (I.card*j*I.card),Nat.mul_le_mul_right E h₆,
      congrArg (fun a => a*I.card*j) card,congrArg (fun a => a*X.card*T.card) card,
      congrArg (fun a => a*X.card*T.card) cI]
  have h₆ : u ≤ slots Y.card r := f.price
  have h₇ : j ≤ 2*(n+Q) := by unfold j; omega
  change 2*totalHit D G t+slots Y.card r*j ≤ 2*slots Y.card r*(n+Q)+2*j*E
  nlinarith only [h₅,Nat.mul_le_mul_left (slots Y.card r-u) h₇,
    congrArg (fun x => x*j) (Nat.sub_add_cancel h₆),congrArg (fun x => x*(n+Q)) (Nat.sub_add_cancel h₆)]
end ShortBound.Bar

end
end Conjectures.Erdos272
