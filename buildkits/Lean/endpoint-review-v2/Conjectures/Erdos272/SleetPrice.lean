module

public import Conjectures.Erdos272.Maple
public import Conjectures.Erdos272.SleetDiscount
public import Conjectures.Erdos272.DescentGramCost

/-! Column multiplicity bounds for both overlap alternatives. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Sleet
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay.DescentArm
def armPrice (lift : Bool) (b : Policy) (k H t : ℕ) :=
  if lift then ((H-1)^2+H*b.ep/b.high) * PairRay.Descent.scaled b.N (k-1) (base399 t) (excess399 t)
  else WorstPoint.Gram.slots H (H*b.ep/b.high) * PairRay.Descent.scaled b.N (k-2)
    (base399 t) (excess399 t)

theorem give_support (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hn' : n ≤ 399)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ Y.card ∧ PairRay.Hit.totalHit D G t*unit ≤ armPrice lift b k H t*n := by
  have hd := discount399 hn' ht ht'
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
    obtain ⟨D,hD,he⟩ := PairRay.Hit.twin hd h r hg hl hw hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-1) (by omega)
    have hu : twinSlots Y.card B.card ≤ (H-1)^2+H*b.ep/b.high :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))⟩

end ShortBound.Sleet

end
end Conjectures.Erdos272
