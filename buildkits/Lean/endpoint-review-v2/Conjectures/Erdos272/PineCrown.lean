module

public import Conjectures.Erdos272.PineCrownSteps
public import Conjectures.Erdos272.MapleGram

/-! Apply exposed-label bounds to either pair charges or quadratic moments. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Crown
open scoped Classical
open WorstPoint Holes PairRay PairRay.DescentArm
open PairRay.Hit (touching twin rest_scaled)
variable {n N M i k H t Δ ep high v r α β σ : ℕ} {F G A : Family} {B Y D : Block} {c u a : ℤ}
theorem full_hit (hcR : Valid Δ σ) (hcN : 740 ≤ N) (hband : Pine.Band n A α β) (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (hH : 0 < H) (hD : D.card ≤ H) :
    G.card*unit*t ≤ PairRay.Hit.totalHit D G t*unit + ShortBound.Crown.cost N M k H t Δ α β σ*n^2 := by
  have hi : PairRay.Hit.touching D G ⊆ G := filter_subset ..
  have hi' : PairRay.Hit.touching D G ∪ A ⊆ G ∪ A := union_subset_union hi Subset.rfl
  have ht : Data n k A (PairRay.Hit.touching D G) a :=
    ⟨h.atlas,h.inside.sub hi',h.good.sub hi',fun _ hs => h.crooked (hi hs),
      fun _ hs => h.big (hi hs)⟩
  have hw : ShortBound.Hit.Base (PairRay.Hit.touching D G) H :=
    ⟨D,hD,fun _ hs => (mem_filter.mp hs).2⟩
  have hh (s : ℕ) (hs : s ∈ range t) :
      (near (PairRay.Hit.touching D G) s).card*unit ≤ ShortBound.Crown.exactCost N M k H s Δ α β σ*n^2 :=
    ShortBound.Crown.direct hcR hcN hband ht hH hw hN hn hM hu (by have := mem_range.mp hs; omega)
  rw [mul_comm _ t,← mul_assoc,← PairRay.Hit.split h hk D,add_mul,ShortBound.Crown.cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _


open CloseRows
variable {s : ℕ}

theorem normal_direct (hcR : Valid Δ σ) (hcN : 740 ≤ N) (hband : Pine.Band n A α β) (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k M s Δ α β σ * n^2 := by
  apply direct hcR hcN hband h (by omega) _ hN hn hM hu hk
  refine ⟨board n,(card_board n).le.trans hM,?_⟩
  intro S hs
  have hne : S.Nonempty := card_pos.mp ((by omega : 0 < k).trans_le (h.big hs))
  obtain ⟨x,hx⟩ := (core_longest hne).ap.ne
  exact ⟨x,h.inside (mem_union_left A hs) (core_sub S hx),hx⟩

def loss (N M k t Δ α β σ : ℕ) : ℕ :=
  running (fun s => (k-2*s-2)*exactCost N M k M s Δ α β σ) t

theorem full_weighted (hcR : Valid Δ σ) (hcN : 740 ≤ N) (hband : Pine.Band n A α β) (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (ht : 0 < t) :
    (t*(k-1-t)*G.card)*unit ≤ (∑ S ∈ G, rowWeight k t S)*unit + loss N M k t Δ α β σ * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) := Nat.mul_le_mul_left (k-2*s-2)
    (normal_direct (s:=s) hcR hcN hband h hN hn hM hu (by have := mem_range.mp hs; omega))
  rw [← Slope.layers_weighted G (by omega : 2*t ≤ k),add_mul,loss,running_eq]
  exact Nat.add_le_add_left (by simpa only [← mul_assoc,← sum_mul] using sum_le_sum hh) _


open WorstPoint.Gram GramCheck
open Maple (give_support armPrice)
variable {lift : Bool} {b : Mid.Policy}

theorem gram_count (hcR : Valid Δ σ) (hcN : 740 ≤ b.N) (hband : Pine.Band n A α β) (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 899)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ armPrice lift b k H t*n + Crown.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := give_support hc h r hg hk hH hk₀ hl hw hj hN hn hn' hhi hep ht ht'
  exact (full_hit hcR hcN hband l hN hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)



end ShortBound.Crown
end
end Conjectures.Erdos272
