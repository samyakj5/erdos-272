module

public import Conjectures.Erdos272.LagoonFees
public import Conjectures.Erdos272.DawnPress

/-! Use the same elevated charges on both parts of a two-witness split. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint.Gram
open scoped Classical
open PairRay.DescentArm PairRay.Hit ShortBound
variable {n k t Q E : ℕ} {F G : Family} {B Y I D : Block} {c u : ℤ}

theorem lagoonCommon (w : Witness F n c B) (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q E)
    (hg : G ⊆ F) (hi : I ⊆ board n) (hp : 1 ≤ I.card) (hl : I.card ≤ Y.card)
    (hw : Y.card ≤ B.card) (hn : B.card ≤ n) (hs : 2*Y.card ≤ n)
    (he : ∀ S ∈ G, Hits I S) (hD : I ⊆ D) :
    2*totalHit D G t + I.card*Y.card*(Y.card+I.card) + 2*Y.card*(B.card-Y.card) ≤
      2*(B.card + (I.card-1)*Y.card)*(n+1+Q)+2*I.card*E := by
  obtain ⟨x,hx,hc⟩ : ∃ x ∈ I, ∀ y ∈ I.erase x, y ≠ c := by
    by_cases hc : c ∈ I
    · exact ⟨c,hc,fun _ hy => (mem_erase.mp hy).1⟩
    obtain ⟨y,hy⟩ := card_pos.mp hp
    exact ⟨y,hy,fun _ hz hz' => hc (hz' ▸ (mem_erase.mp hz).2)⟩
  have h₁ := (through_sub G x).trans hg
  have h₂ := (avoids_sub G x).trans hg
  obtain ⟨T,hT,hx',hsize⟩ := w.others x
  have h₃ := PairRay.Ridge.hit hd (w.good.sub h₁) (w.inside.sub h₁)
    (fun _ hS => w.inside (h₁ hS)) Subset.rfl (star_through G x) (hD hx) (hi hx)
    hx' (fun _ hS => w.good.hits hT (h₁ hS) (w.good.ne w.many hT))
    hsize (by rw [card_board]; omega)
  have hb : ((board n).erase x).card+1=n := by rw [card_erase_add_one (hi hx),card_board]
  have h4 := PairRay.Ridge.double hd (w.good.sub h₂) (w.inside.sub h₂)
    (W:=(board n).erase x) (k:=Y.card)
    (fun S hS z hz => mem_erase.mpr ⟨fun h => (mem_avoids.mp hS).2 (h ▸ hz),w.inside (h₂ hS) hz⟩)
    (erase_subset ..) (erase_subset_erase x hi) ((erase_subset ..).trans hD)
    (by
      intro S hS
      obtain ⟨y,hy,hy'⟩ := he S (avoids_sub G x hS)
      exact ⟨y,mem_erase.mpr ⟨fun h => (mem_avoids.mp hS).2 (h ▸ hy'),hy⟩,hy'⟩)
    (by
      intro y hy
      obtain ⟨Z,hZ,hy',hz⟩ := r.rest y (hc y hy)
      exact ⟨Z,hy',hz,fun _ hS _ => w.good.hits hZ (h₂ hS) (w.good.ne w.many hZ)⟩)
    (by have := card_erase_add_one hx; omega)
  rw [card_board] at h₃
  rw [hb,card_erase_of_mem hx] at h4
  rw [PairRay.Hit.split_mass (D:=D) G x]
  have h₅ : Y.card*(Y.card+1)+2*Y.card*(B.card-Y.card) ≤ B.card*(B.card+1) := by
    zify [hw]
    nlinarith only [sq_nonneg ((B.card:ℤ)-Y.card),show (Y.card:ℤ) ≤ B.card by omega]
  have h₆ := Nat.sub_add_cancel hp
  generalize I.card-1=j at h₆ h4 ⊢
  have hj : j+1=I.card := by omega
  rw [← hj]
  linarith only [h₃,h4,h₅]

end WorstPoint.Gram

namespace WorstPoint.Gram
open scoped Classical
open PairRay.DescentArm PairRay.Hit ShortBound
variable {n N k i t Q E : ℕ} {F G : Family} {B Y I T X D : Block} {c u : ℤ}

theorem lagoonCombine (w : Witness F n c B) (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q E)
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
  have h₁ := lagoonCommon (D:=I ∪ X) w r hd hp z.left z.positive (by omega) hw hn hs
    (fun _ hs => (mem_filter.mp hs).2) subset_union_left
  have h₂ := PairRay.Ridge.double (D:=I ∪ X) (k:=T.card) hd (w.good.sub hl) (w.inside.sub hl)
    hW (sdiff_subset ..) z.right subset_union_right
    (fun _ hs => (z.hit _ (hl hs) (mem_filter.mp hs).2).1)
    (fun _ hx => ⟨T,z.diff _ hx,le_rfl,fun _ hs _ =>
      (z.hit _ (hl hs) (mem_filter.mp hs).2).2⟩) (by omega)
  have h₃ : totalHit (I ∪ X) P t + totalHit (I ∪ X) L t = totalHit (I ∪ X) G t :=
    sum_filter_add_sum_filter_not G (Hits I) (raised (I ∪ X) t)
  have h₄ := cover z.positive z.remaining z.add z.either hk hw (show 2*Y.card ≤ n+1+Q by omega)
  rw [← h₃]
  linarith only [h₁,h₂,h₄,congrArg (fun a => a*X.card*T.card) hi,Nat.mul_le_mul_right E hx]

theorem Wide.lagoonSupport (z : Wide F n Y.card) (w : Witness F n c B)
    (r : Second F c u Y) (hd : PairRay.Ridge.Price n t Q E)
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
  exact ⟨_,hl,scale (lagoonCombine w r hd hg ht hk hw hn hs) (lower hk hw) hN hn' hi hi'⟩

end WorstPoint.Gram

end
end Conjectures.Erdos272
