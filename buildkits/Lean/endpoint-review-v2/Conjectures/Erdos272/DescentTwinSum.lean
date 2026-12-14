module

public import Conjectures.Erdos272.DescentTwinBlock

/-! A common form for the pair bound and the partner discount. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint

variable {n k b j r t v Q E : ℕ} {x c u : ℤ} {F G : Family} {X Y B I W : Block}

def Average (n t a d C E : ℕ) : Prop :=
  ∀ ⦃G : Family⦄ ⦃W X : Block⦄ ⦃k : ℕ⦄, Good G → Inside n G → (∀ S ∈ G, S ⊆ W) →
    W ⊆ board n → X ⊆ W → (∀ S ∈ G, Hits X S) → Gate G X k → k + X.card ≤ W.card+1 →
    2*massSum G t*a + X.card*k*(k+X.card)*d + 2*X.card*k*n*d ≤
      2*X.card*(k*C+E) + 2*X.card*k*W.card*d

theorem average_plain (hc : PairCharge n t v) : Average n t unit 0 (v*n) 0 := by
  intro G W X k hf hb _ _ _ he hy _
  have hi (x : ℤ) (hx : x ∈ X) : mass G (clipped t) x * unit ≤ k*(v*n) := by
    obtain ⟨Z,hz,hk,hh⟩ := hy x hx
    have ht := through_sub G x
    have hs := hc.hit (hf.sub ht) (hb.sub ht) (star_through G x) hz
      (fun _ hs => hh _ (ht hs) (mem_through.mp hs).2)
    exact hs.trans (Nat.mul_le_mul_right _ hk)
  have hu := sum_le_sum hi
  rw [← sum_mul,sum_const,smul_eq_mul] at hu
  have hv := (Nat.mul_le_mul_right _ (hit_mass (clipped t) he)).trans hu
  unfold massSum
  linarith only [hv]

theorem Discount.average (hd : Discount n t Q E) : Average n t 1 1 (n+1+Q) E := by
  intro G W X k hf hb hs hw hX he hy hk
  have ht := hd.double hf hb hs hw hX he (k:=k) hy hk
  linarith only [ht]

variable {a d C : ℕ}

theorem Average.combine (ha : Average n t a d C E) (z : Twins n k b F I X r)
    (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) (hn : 2*k ≤ n) :
    2*massSum G t*a + (I.card*r*(r+I.card)+2*X.card^2*k)*d ≤
      2*(I.card*r+X.card^2)*C + 2*k*E := by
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
  have h1 := ha (hf.sub hp) (hb.sub hp) (fun _ hs => hb (hp hs)) Subset.rfl z.left
    (fun _ hs => (mem_filter.mp hs).2) (gate_sub z.common hp)
    (by rw [card_board]; omega)
  have h2 := ha (hf.sub hl) (hb.sub hl) hw (sdiff_subset ..) z.right
    (fun _ hs => z.cover _ (hl hs) (mem_filter.mp hs).2)
    (gate_sub z.rest (filter_subset_filter _ hg)) (by omega)
  have h3 : massSum P t + massSum L t = massSum G t :=
    sum_filter_add_sum_filter_not G (Hits I) (clipped t)
  rw [card_board] at h1
  rw [← h3,← hk]
  linarith only [h1,h2,congrArg (fun x => x*X.card^2*d) hi]

end PairRay.DescentArm
end
end Conjectures.Erdos272
