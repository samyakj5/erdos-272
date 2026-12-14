module

public import Conjectures.Erdos272.LagoonArms
public import Conjectures.Erdos272.BarOverlap

/-! Apply the elevated prices to the shorter witness and to the dense alternative. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
variable {n k : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}


open PairRay.Hit ShortBound
variable {t Q m N i : ℕ}
theorem lagoonCombine (w : Witness F n c B) (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (z : Frame F n Y.card I X T P V)
    (hw : Y.card ≤ B.card) (hn : B.card ≤ n) (hs : 2*Y.card ≤ n) :
    totalHit (I ∪ X ∪ P) G t + slots Y.card B.card*(Y.card-3) ≤
      slots Y.card B.card*(n+1+Q)+Y.card*m := by
  let D := I ∪ X ∪ P
  let A := G.filter (Hits I)
  let L := G.filter (fun S => ¬Hits I S)
  let C := L.filter (fun S => Hits X S ∧ Hits T S)
  let Z := L.filter (fun S => ¬(Hits X S ∧ Hits T S))
  have ha : A ⊆ F := (filter_subset ..).trans hg
  have hl : L ⊆ F := (filter_subset ..).trans hg
  have hc : C ⊆ F := (filter_subset ..).trans hl
  have hz : Z ⊆ F := (filter_subset ..).trans hl
  have hW : ∀ S ∈ C, S ⊆ board n \ I := by
    intro S hS x hx
    exact mem_sdiff.mpr ⟨w.inside (hc hS) hx,
      fun hi => (mem_filter.mp (mem_filter.mp hS).1).2 ⟨x,hi,hx⟩⟩
  have hZ (S) (hS : S ∈ Z) : Hits P S ∧ Hits V S :=
    (z.hit _ (hz hS) (mem_filter.mp (mem_filter.mp hS).1).2).resolve_left (mem_filter.mp hS).2
  have hi : (board n \ I).card + I.card = n := by
    rw [card_sdiff_add_card_eq_card z.left,card_board]
  have hj := z.size
  have hk := z.remaining
  have hv := z.short
  have hx : I.card+X.card+1 ≤ Y.card := by omega
  have h₁ := Gram.lagoonCommon (D:=D) w r hd ha z.left z.positive (by omega) hw hn hs
    (fun _ hS => (mem_filter.mp hS).2) (subset_union_left.trans subset_union_left)
  have h₂ := PairRay.Ridge.double (D:=D) (k:=T.card) hd (w.good.sub hc) (w.inside.sub hc)
    hW (sdiff_subset ..) z.right (subset_union_right.trans subset_union_left)
    (fun _ hS => (mem_filter.mp hS).2.1)
    (fun _ hX => ⟨T,z.diff _ hX,le_rfl,fun _ hS _ => (mem_filter.mp hS).2.2⟩) (by omega)
  have h₃ := PairRay.Ridge.double (D:=D) (k:=1) hd (w.good.sub hz) (w.inside.sub hz)
    (W:=board n) (fun _ hS => w.inside (hz hS)) Subset.rfl z.point subset_union_right
    (fun _ hS => (hZ _ hS).1) (fun _ hP => ⟨V,z.sep _ hP,hv.2,fun _ hS _ =>
      (hZ _ hS).2⟩) (by rw [card_board]; omega)
  rw [card_board] at h₃
  have hP : totalHit D Z t ≤ n+1+Q + m := by
    have hv' := Nat.mul_le_mul_right (n+1+Q+m) hv.1
    linarith only [h₃,hv',Nat.zero_le (P.card*1*(1+P.card))]
  have h₄ : totalHit D A t + totalHit D L t = totalHit D G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised D t)
  have h₅ : totalHit D C t + totalHit D Z t = totalHit D L t :=
    sum_filter_add_sum_filter_not L (fun S => Hits X S ∧ Hits T S) (raised D t)
  have h₆ := cover z.positive hk hj hw (show 2*Y.card ≤ n+1+Q by omega)
  change totalHit D G t + _ ≤ _
  linarith only [h₁,h₂,hP,h₄,h₅,h₆,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right m hx]

theorem Dense.lagoonSupport (z : Dense F n Y.card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (hk : 4 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n)
    (hs : 2*Y.card ≤ n) (hN : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card-3) :
    ∃ D : Block, D.card ≤ Y.card ∧
      totalHit D G t*unit ≤ slots Y.card B.card*PairRay.Descent.scaled N i Q m*n := by
  obtain ⟨I,X,T,P,V,ht⟩ := z
  have hl : (I ∪ X ∪ P).card ≤ Y.card := by
    have h₁ := card_union_le (I ∪ X) P
    have h₂ := card_union_le I X
    have h₃ := ht.short
    have h₄ := ht.size
    omega
  exact ⟨_,hl,scale (lagoonCombine w r hd hg ht hw hn hs) (enough hk hw) hN hn' hi hi'⟩

end WorstPoint.Dawn

namespace ShortBound.Bar
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

theorem lagoonCombine (w : Witness F n c B) (z : Second F c x Y)
    (hd : PairRay.Ridge.Price n t Q E)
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
  have h₁ := PairRay.Ridge.double (D:=D) hd (w.good.sub (ha.trans hg)) (w.inside.sub (ha.trans hg))
    (W:=W) (fun _ hS => sub _ (ha hS)) (erase_subset ..) f.left subset_union_left
    (fun _ hS => (mem_filter.mp hS).2) rest (by unfold j; omega)
  have cI : (W \ I).card+I.card = W.card := card_sdiff_add_card_eq_card f.left
  have h₂ := PairRay.Ridge.double (D:=D) (k:=T.card) hd (w.good.sub (hl.trans hg)) (w.inside.sub (hl.trans hg))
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
