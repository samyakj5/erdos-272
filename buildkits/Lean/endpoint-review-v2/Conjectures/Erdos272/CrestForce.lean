module

public import Conjectures.Erdos272.Crest
public import Conjectures.Erdos272.DawnPress

/-! A smaller supporting frame in the crowded case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Crest
open scoped Classical
open WorstPoint Holes PairRay PairRay.DescentArm
open PairRay.Hit (touching twin rest_scaled)
variable {n N M i k H t Δ ep high v r α β σ : ℕ} {F G A : Family} {B Y D : Block} {c u a : ℤ}

open GramCheck
variable {lift : Bool} {b : Mid.Policy}

def densePrice (b : Mid.Policy) (k H t : ℕ) :=
  WorstPoint.Dawn.slots H (H*b.ep/b.high) * PairRay.Descent.scaled b.N (k-3)
    (base631 t) (excess631 t)

theorem dense_count (hcR : Valid Δ α β σ) (hcN : 570 ≤ b.N) (hband : Pine.Band n A α β) (hc : WorstPoint.Dawn.Dense F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k) (hk₆ : 6 ≤ level lift k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 631)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ densePrice b k H t*n + ShortBound.Crest.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := hc.support h r (discount631 hn' ht ht') hg
    (by omega) hl (by omega) hj (by omega : 0 < b.N) hn (by omega : 0 < k-3) (by omega)
  have hv : B.card ≤ H*b.ep/b.high :=
    (Nat.le_div_iff_mul_le hhi).mpr (hep.trans (Nat.mul_le_mul_right _ hH))
  have hh : WorstPoint.Dawn.slots Y.card B.card ≤ WorstPoint.Dawn.slots H (H*b.ep/b.high) :=
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul (Nat.sub_le_sub_right hH _) (Nat.sub_le_sub_right hH _)) hv) _
  exact (full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))) _)




end ShortBound.Crest
end
end Conjectures.Erdos272
