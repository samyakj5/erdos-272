module

public import Conjectures.Erdos272.RiverNumbers

/-! Two complementary estimates for the family of sets below the second threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
open PairRay.Hit ShortBound
variable {n k t N i Q m : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}
variable {far : Bool}

theorem riverCombine (w : Witness F n c B) (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (z : Frame F n Y.card I X T P V)
    (hf : far = false ∨ 2 ≤ I.card ∧ I.card+4 ≤ Y.card)
    (ha' : I.card+T.card=Y.card ∧ I.card+X.card+2=Y.card ∨
           I.card+T.card+1=Y.card ∧ X.card=T.card ∧ P=∅)
    (hk' : 6 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n) (hs : 2*Y.card ≤ n) :
    totalHit (I ∪ X ∪ P) G t + budget far Y.card B.card*(Y.card-delta far) ≤
      budget far Y.card B.card*(n+1+Q)+(Y.card-1)*m := by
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
  have hP : totalHit D Z t ≤ P.card*(n+1+Q) + P.card*m := by
    linarith only [h₃,Nat.zero_le (P.card*1*(1+P.card))]
  have h₄ : totalHit D A t + totalHit D L t = totalHit D G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised D t)
  have h₅ : totalHit D C t + totalHit D Z t = totalHit D L t :=
    sum_filter_add_sum_filter_not L (fun S => Hits X S ∧ Hits T S) (raised D t)
  have hw' : I.card+T.card=Y.card ∧ I.card+X.card+2=Y.card ∨
        I.card+T.card+1=Y.card ∧ X.card=T.card ∧ P.card=0 := by
    rcases ha' with h|⟨h,h',hp⟩
    · exact .inl h
    exact .inr ⟨h,h',by rw [hp,card_empty]⟩
  have hx' : I.card+X.card+P.card ≤ Y.card-1 := by omega
  have h₆ := riverCount z.positive hk hf hw' hv.1 hk' hw (show 2*Y.card ≤ n+1+Q by omega)
  change totalHit D G t + _ ≤ _
  linarith only [h₁,h₂,hP,h₄,h₅,h₆,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right m hx']

theorem River.support (z : River F n Y.card far) (w : Witness F n c B)
    (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (hk : 6 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n)
    (hs : 2*Y.card ≤ n) (hN : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card-delta far) :
    ∃ D : Block, D.card ≤ Y.card-1 ∧
      totalHit D G t*unit ≤ budget far Y.card B.card*PairRay.Descent.scaled N i Q m*n := by
  obtain ⟨I,X,T,P,V,ht,hf,ha⟩ := z
  have hl : (I ∪ X ∪ P).card ≤ Y.card-1 := by
    have h₁ := card_union_le (I ∪ X) P
    have h₂ := card_union_le I X
    have h₃ := ht.short
    rcases ha with h|⟨h,h',hp⟩
    · omega
    have : P.card=0 := by rw [hp,card_empty]
    omega
  exact ⟨_,hl,riverScale (riverCombine w r hd hg ht hf ha hk hw hn hs) (room far hk hw) hN hn' hi hi'⟩

theorem riverSupport (z : FarPair F Y.card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (hk : 6 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n)
    (hs : 2*Y.card ≤ n) (hN : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card-3) :
    ∃ D : Block, D.card ≤ Y.card-1 ∧
      totalHit D G t*unit ≤ riverSlots Y.card B.card*PairRay.Descent.scaled N i Q m*n := by
  exact (extractFar w r hw hs z).support w r hd hg hk hw hn hs hN hn' hi hi'

theorem portSupport (z : Y.card < (lower F Y.card).card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q m)
    (hg : G ⊆ F) (hk : 6 ≤ Y.card) (hw : Y.card ≤ B.card) (hn : B.card ≤ n)
    (hs : 2*Y.card ≤ n) (hN : 0 < N) (hn' : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card-2) :
    ∃ D : Block, D.card ≤ Y.card-1 ∧
      totalHit D G t*unit ≤ portSlots Y.card B.card*PairRay.Descent.scaled N i Q m*n := by
  exact (riverDense w r hw hs z).support w r hd hg hk hw hn hs hN hn' hi hi'

end WorstPoint.Dawn
end
end Conjectures.Erdos272

