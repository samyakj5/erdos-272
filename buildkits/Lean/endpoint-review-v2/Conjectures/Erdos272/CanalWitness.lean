module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.LagoonSplit
public import Conjectures.Erdos272.Shoal
public import Conjectures.Erdos272.RiverSupport
public import Conjectures.Erdos272.DawnPress

/-! Use the absolute ceiling on the larger witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Canal
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {m n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay.DescentArm

open Shoal PairRay
variable {N M i ep high v r α β σ : ℕ} {D : Block}

def Condition (far : Bool) (F : Family) (k : ℕ) : Prop :=
  if far then WorstPoint.Dawn.FarPair F k
  else k < (WorstPoint.Dawn.lower F k).card ∧ ¬WorstPoint.Dawn.FarPair F k

def fee (far : Bool) (b : Mid.Policy) (k H m t : ℕ) :=
  let q := PairRay.Channel.channelBase t
  let e := PairRay.Channel.channelExcess t
  if far then WorstPoint.Dawn.riverSlots H m * PairRay.Descent.scaled b.N (k-3) q e
  else WorstPoint.Dawn.portSlots H m * PairRay.Descent.scaled b.N (k-2) q e

theorem close_price (hcR : Valid Δ α β σ) (hcN : 300 ≤ b.N) (hband : Pine.Band n A α β)
    (hc : Condition lift F Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n k A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₆ : 6 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 368)
    (hv : B.card ≤ m)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ fee lift b k H m t*n + Shoal.cost b.N b.M k (H-1) t Δ α β σ*n^2 := by
  have hlb : 6 ≤ Y.card := by omega
  have hpr : ∃ D : Block, D.card ≤ Y.card-1 ∧
      PairRay.Hit.totalHit D G t*unit ≤ fee lift b k H m t*n := by
    cases lift
    · simp only [Condition,fee,Bool.false_eq_true,ite_false] at hc ⊢
      obtain ⟨D,hD,he⟩ := WorstPoint.Dawn.portSupport hc.1 h r (PairRay.Channel.rates hn' ht ht') hg
        hlb hl hw hj (by omega : 0 < b.N) hn (by omega : 0 < k-2) (by omega)
      have hh : WorstPoint.Dawn.portSlots Y.card B.card ≤ WorstPoint.Dawn.portSlots H m :=
        Nat.add_le_add (Nat.add_le_add_right
          (Nat.mul_le_mul (Nat.sub_le_sub_right hH _) (Nat.sub_le_sub_right hH _)) _) hv
      exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))⟩
    simp only [Condition,fee,ite_true] at hc ⊢
    obtain ⟨D,hD,he⟩ := WorstPoint.Dawn.riverSupport hc h r (PairRay.Channel.rates hn' ht ht') hg
      hlb hl hw hj (by omega : 0 < b.N) hn (by omega : 0 < k-3) (by omega)
    have hh : WorstPoint.Dawn.riverSlots Y.card B.card ≤ WorstPoint.Dawn.riverSlots H m :=
      Nat.add_le_add (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.sub_le_sub_right hH _) (Nat.sub_le_sub_right hH _)) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))⟩
  obtain ⟨D,hD,he⟩ := hpr
  exact (Shoal.full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H-1)
    (hD.trans (Nat.sub_le_sub_right hH 1))).trans (Nat.add_le_add_right he _)

end ShortBound.Canal
end
end Conjectures.Erdos272
