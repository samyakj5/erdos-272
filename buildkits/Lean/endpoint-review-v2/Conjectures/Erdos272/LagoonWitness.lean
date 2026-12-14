module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.LagoonSplit
public import Conjectures.Erdos272.Surf
public import Conjectures.Erdos272.DawnPress

/-! Use the absolute ceiling on the larger witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Lagoon
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {m n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay.DescentArm
def armPrice (lift : Bool) (b : Policy) (k H m t : ℕ) :=
  if lift then ((H-1)^2+m) * PairRay.Descent.scaled b.N (k-1) (PairRay.Channel.channelBase t) (PairRay.Channel.channelExcess t)
  else WorstPoint.Gram.slots H (m) * PairRay.Descent.scaled b.N (k-2)
    (PairRay.Channel.channelBase t) (PairRay.Channel.channelExcess t)

theorem give_support (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hn' : n ≤ 368)
    (hv : B.card ≤ m) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ Y.card ∧ PairRay.Hit.totalHit D G t*unit ≤ armPrice lift b k H m t*n := by
  have hd := PairRay.Channel.rates hn' ht ht'

  cases lift with
  | false =>
    simp only [armPrice,Bool.false_eq_true,ite_false]
    change WorstPoint.Gram.Wide F n Y.card at hc
    obtain ⟨D,hD,he⟩ := hc.lagoonSupport h r hd hg (by omega) hl (by omega) hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-2) (by omega)
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (slots_mono hH hv)))⟩
  | true =>
    simp only [armPrice,ite_true]
    obtain ⟨D,hD,he⟩ := PairRay.Hit.lagoonTwin hd h r hg hl hw hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-1) (by omega)
    have hu : twinSlots Y.card B.card ≤ (H-1)^2+m :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))⟩


open ShortBound.Surf (Valid full_hit)
open PairRay
variable {N M i ep high v r α β σ : ℕ} {D : Block}
theorem gram_count (hcR : Valid Δ α β σ) (hcN : 300 ≤ b.N) (hband : Pine.Band n A α β) (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k) (hk₆ : 6 ≤ level lift k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 368)
    (hv : B.card ≤ m)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ armPrice lift b k H m t*n + Surf.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := give_support hc h r hg hk hH hk₀ hl hw hj hN hn hn' hv ht ht'
  exact (full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)



def densePrice (b : Mid.Policy) (k H m t : ℕ) :=
  WorstPoint.Dawn.slots H (m) * PairRay.Descent.scaled b.N (k-3)
    (PairRay.Channel.channelBase t) (PairRay.Channel.channelExcess t)

theorem dense_count (hcR : Valid Δ α β σ) (hcN : 300 ≤ b.N) (hband : Pine.Band n A α β) (hc : WorstPoint.Dawn.Dense F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k) (hk₆ : 6 ≤ level lift k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 368)
    (hv : B.card ≤ m)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ densePrice b k H m t*n + ShortBound.Surf.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := hc.lagoonSupport h r (PairRay.Channel.rates hn' ht ht') hg
    (by omega) hl (by omega) hj (by omega : 0 < b.N) hn (by omega : 0 < k-3) (by omega)

  have hh : WorstPoint.Dawn.slots Y.card B.card ≤ WorstPoint.Dawn.slots H (m) :=
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul (Nat.sub_le_sub_right hH _) (Nat.sub_le_sub_right hH _)) hv) _
  exact (full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))) _)





end ShortBound.Lagoon

end
end Conjectures.Erdos272
