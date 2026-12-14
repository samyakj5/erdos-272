module

public import Conjectures.Erdos272.DescentHitSteps

/-! Charge the maximum fee unless the longest core meets a selected witness point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint Holes DescentArm
variable {n N M k H t Δ ep high : ℕ} {F G A : Family} {B Y D : Block} {c u a : ℤ}

def touching (D : Block) (G : Family) := G.filter fun S => Hits D (core S)

theorem split (h : Data n k A G a) (hk : 3*t ≤ k+1) (D : Block) :
    totalHit D G t + (∑ i ∈ range t, (near (touching D G) i).card) = t*G.card := by
  let E := G.filter fun S => ¬ Hits D (core S)
  have hs : totalHit D G t = totalHit D (touching D G) t + totalHit D E t :=
    (sum_filter_add_sum_filter_not G (fun S => Hits D (core S)) (raised D t)).symm
  have hl : totalHit D (touching D G) t = ∑ S ∈ touching D G, clipped t S := by
    apply sum_congr rfl
    intro S hS
    exact ite_eq_left (.inl (mem_filter.mp hS).2)
  have hr : totalHit D E t = E.card*t := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro S hS
    obtain ⟨hS,ha⟩ := mem_filter.mp hS
    exact ite_eq_right (fun hr => ha (hr.resolve_right (by have := h.big hS; omega)))
  have hc : (touching D G).card + E.card = G.card :=
    card_filter_add_card_filter_not _
  rw [hs,hl,hr,add_right_comm,ShortBound.layers,← hc,mul_add,mul_comm t E.card]

theorem full (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (hH : 0 < H) (hD : D.card ≤ H) :
    G.card*unit*t ≤ totalHit D G t*unit + ShortBound.Hit.cost N M k H t Δ*n^2 := by
  have hi : touching D G ⊆ G := filter_subset ..
  have hi' : touching D G ∪ A ⊆ G ∪ A := union_subset_union hi Subset.rfl
  have ht : Data n k A (touching D G) a :=
    ⟨h.atlas,h.inside.sub hi',h.good.sub hi',fun _ hs => h.crooked (hi hs),
      fun _ hs => h.big (hi hs)⟩
  have hw : ShortBound.Hit.Base (touching D G) H :=
    ⟨D,hD,fun _ hs => (mem_filter.mp hs).2⟩
  have hh (s : ℕ) (hs : s ∈ range t) :
      (near (touching D G) s).card*unit ≤ ShortBound.Hit.exactCost N M k H s Δ*n^2 :=
    ShortBound.Hit.direct ht hH hw hN hn hM hu (by have := mem_range.mp hs; omega)
  rw [mul_comm _ t,← mul_assoc,← split h hk D,add_mul,ShortBound.Hit.cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _

theorem twin_count (h : Witness F n c B) (r : Second F c u Y) (hg : G ⊆ F)
    (l : Data n k A G a) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hl : Y.card ≤ B.card)
    (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n) (hN : 150 ≤ N) (hn : N ≤ n)
    (hM : n ≤ M) (hn' : n ≤ 1319) (hhi : 0 < high) (hep : B.card*high ≤ Y.card*ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ ((H-1)^2+H*ep/high)*Descent.scaled N (k-1)
      (base1319 t) (excess1319 t)*n + ShortBound.Hit.cost N M k H t Δ*n^2 := by
  obtain ⟨D,hD,he⟩ := twin (discount1319 hn' ht ht') h r hg hl hw hj (by omega : 0 < N) hn
    (by omega : 0 < k-1) (by omega)
  have hv : twinSlots Y.card B.card ≤ (H-1)^2+H*ep/high :=
    Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _)
      ((Nat.le_div_iff_mul_le hhi).mpr (hep.trans (Nat.mul_le_mul_right _ hH)))
  exact (full l hN hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv))) _)

end PairRay.Hit

end
end Conjectures.Erdos272
