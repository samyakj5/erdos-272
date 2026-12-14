module

public import Conjectures.Erdos272.DescentGramSplit

/-! A common witness point may use the higher fee, and all other points use the lower one. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Gram
open scoped Classical
open PairRay.DescentArm PairRay.Hit ShortBound
variable {n k t Q E : ℕ} {F G : Family} {B Y I D : Block} {c u : ℤ}

theorem common (w : Witness F n c B) (r : Second F c u Y) (hd : Discount n t Q E)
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
  have h₃ := PairRay.Hit.hit hd (w.good.sub h₁) (w.inside.sub h₁)
    (fun _ hS => w.inside (h₁ hS)) Subset.rfl (star_through G x) (hD hx) (hi hx)
    hx' (fun _ hS => w.good.hits hT (h₁ hS) (w.good.ne w.many hT))
    hsize (by rw [card_board]; omega)
  have hb : ((board n).erase x).card+1=n := by rw [card_erase_add_one (hi hx),card_board]
  have h4 := double hd (w.good.sub h₂) (w.inside.sub h₂)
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

end
end Conjectures.Erdos272
