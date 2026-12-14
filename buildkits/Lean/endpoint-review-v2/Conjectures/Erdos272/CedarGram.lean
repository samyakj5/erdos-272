module

public import Conjectures.Erdos272.Cedar
public import Conjectures.Erdos272.DescentGramCost

/-! Column multiplicity bounds for both overlap alternatives. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Cedar
open scoped Classical
open WorstPoint WorstPoint.Gram GramCheck Holes
open Mid (Policy)
variable {n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

theorem gram_count (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 1319)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ hitPrice lift b k H t*n + Cedar.cost b.N b.M (level lift k) H t Δ*n^2 := by
  obtain ⟨D,hD,he⟩ := hc.support h r hg hk hH hk₀ hl hw hj hN hn hn' hhi hep ht ht'
  exact (full_hit l hN hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)


end ShortBound.Cedar
end
end Conjectures.Erdos272
