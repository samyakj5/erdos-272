module

public import Conjectures.Erdos272.DawnSlots
public import Conjectures.Erdos272.MapleGram

/-! A reduced two-witness pair charge with one exceptional pair. -/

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
theorem combine (w : Witness F n c B) (r : Second F c u Y) (hd : Discount n t Q m)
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
  have h₁ := Gram.common (D:=D) w r hd ha z.left z.positive (by omega) hw hn hs
    (fun _ hS => (mem_filter.mp hS).2) (subset_union_left.trans subset_union_left)
  have h₂ := double (D:=D) (k:=T.card) hd (w.good.sub hc) (w.inside.sub hc)
    hW (sdiff_subset ..) z.right (subset_union_right.trans subset_union_left)
    (fun _ hS => (mem_filter.mp hS).2.1)
    (fun _ hX => ⟨T,z.diff _ hX,le_rfl,fun _ hS _ => (mem_filter.mp hS).2.2⟩) (by omega)
  have h₃ := double (D:=D) (k:=1) hd (w.good.sub hz) (w.inside.sub hz)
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

theorem scale {M L : ℕ} (hm : M+L*(k-3) ≤ L*(n+1+Q)+k*m)
    (hl : k*(k-3) ≤ L) (hN : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k-3) :
    M*unit ≤ L*PairRay.Descent.scaled N i Q m*n := by
  have he : k*m ≤ L*up m i := by
    have hv := Nat.mul_le_mul_left k (up_ge (a:=m) hi)
    have hw := Nat.mul_le_mul_right (up m i) ((Nat.mul_le_mul_left k hi').trans hl)
    linarith only [hv,hw]
  have ha : Q+1+up m i ≤ PairRay.Descent.extra i Q m + (k-3) := by
    unfold PairRay.Descent.extra
    omega
  have hh : M ≤ L*(n+PairRay.Descent.extra i Q m) := by
    linarith only [he,hm,Nat.mul_le_mul_left L ha]
  have hb : PairRay.Descent.extra i Q m*unit ≤ up (PairRay.Descent.extra i Q m*unit) N*n :=
    (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  unfold PairRay.Descent.scaled
  linarith only [Nat.mul_le_mul_right unit hh,Nat.mul_le_mul_left L hb]


theorem Dense.support (z : Dense F n Y.card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : Discount n t Q m)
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
  exact ⟨_,hl,scale (combine w r hd hg ht hw hn hs) (enough hk hw) hN hn' hi hi'⟩

end WorstPoint.Dawn
end
end Conjectures.Erdos272
