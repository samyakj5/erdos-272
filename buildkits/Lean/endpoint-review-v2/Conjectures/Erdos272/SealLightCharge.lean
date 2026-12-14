module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.LagoonSplit
public import Conjectures.Erdos272.SealLightPoint
public import Conjectures.Erdos272.Seal
public import Conjectures.Erdos272.DawnPress

/-! Use the absolute ceiling on the larger witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.SealLightCharge
open Shoal (Valid)
open SealLightPoint (armPrice give_support)
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {m n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

open PairRay
variable {N M i ep high v r α β σ : ℕ} {D : Block}
theorem gram_count (hcR : Valid Δ α β σ) (hcN : 300 ≤ b.N) (hband : Pine.Band n A α β) (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k) (hk₆ : 6 ≤ level lift k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 317)
    (hv : B.card ≤ m)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ armPrice lift b k H m t*n + Seal.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := give_support hc h r hg hk hH hk₀ hl hw hj hN hn hn' hv ht ht'
  exact (Seal.full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)



end ShortBound.SealLightCharge

end
end Conjectures.Erdos272
