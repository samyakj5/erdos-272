module

public import Conjectures.Erdos272.CedarSteps
public import Conjectures.Erdos272.DescentHitRest
public import Conjectures.Erdos272.SlopeLoss

/-! Use the refined column bounds with common witnesses or the whole board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Cedar
open scoped Classical
open WorstPoint Holes PairRay PairRay.DescentArm
open PairRay.Hit (touching twin rest_scaled)
variable {n N M i k H t Δ ep high v r : ℕ} {F G A : Family} {B Y D : Block} {c u a : ℤ}
theorem full_hit (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (hH : 0 < H) (hD : D.card ≤ H) :
    G.card*unit*t ≤ PairRay.Hit.totalHit D G t*unit + ShortBound.Cedar.cost N M k H t Δ*n^2 := by
  have hi : PairRay.Hit.touching D G ⊆ G := filter_subset ..
  have hi' : PairRay.Hit.touching D G ∪ A ⊆ G ∪ A := union_subset_union hi Subset.rfl
  have ht : Data n k A (PairRay.Hit.touching D G) a :=
    ⟨h.atlas,h.inside.sub hi',h.good.sub hi',fun _ hs => h.crooked (hi hs),
      fun _ hs => h.big (hi hs)⟩
  have hw : ShortBound.Hit.Base (PairRay.Hit.touching D G) H :=
    ⟨D,hD,fun _ hs => (mem_filter.mp hs).2⟩
  have hh (s : ℕ) (hs : s ∈ range t) :
      (near (PairRay.Hit.touching D G) s).card*unit ≤ ShortBound.Cedar.exactCost N M k H s Δ*n^2 :=
    ShortBound.Cedar.direct ht hH hw hN hn hM hu (by have := mem_range.mp hs; omega)
  rw [mul_comm _ t,← mul_assoc,← PairRay.Hit.split h hk D,add_mul,ShortBound.Cedar.cost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _

theorem twin_count (h : Witness F n c B) (r : Second F c u Y) (hg : G ⊆ F)
    (l : Data n k A G a) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hl : Y.card ≤ B.card)
    (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n) (hN : 150 ≤ N) (hn : N ≤ n)
    (hM : n ≤ M) (hn' : n ≤ 1319) (hhi : 0 < high) (hep : B.card*high ≤ Y.card*ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ ((H-1)^2+H*ep/high)*Descent.scaled N (k-1)
      (base1319 t) (excess1319 t)*n + ShortBound.Cedar.cost N M k H t Δ*n^2 := by
  obtain ⟨D,hD,he⟩ := twin (discount1319 hn' ht ht') h r hg hl hw hj (by omega : 0 < N) hn
    (by omega : 0 < k-1) (by omega)
  have hv : twinSlots Y.card B.card ≤ (H-1)^2+H*ep/high :=
    Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _)
      ((Nat.le_div_iff_mul_le hhi).mpr (hep.trans (Nat.mul_le_mul_right _ hH)))
  exact (full_hit l hN hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv))) _)


theorem lone_count_upper {w : ℕ} (h : Witness F n c B) (r : Second F c u Y) (hg : G ⊆ F)
    (hp : ∀ S ∈ G, c ∉ S) (l : Data n k A G a) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ v) (hv : 2*v ≤ n) (hi : 0 < i) (hi' : i ≤ v) (hw : v ≤ w)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hn' : n ≤ 1319)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ w^2 * Descent.scaled N i (base1319 t) (excess1319 t)*n +
      ShortBound.Cedar.cost N M k w t Δ*n^2 := by
  have he := rest_scaled (discount1319 hn' ht ht') h r hg hp hh hy hv (by omega : 0 < N) hn hi hi'
  have hc : c ∈ Y := by
    by_contra h'
    exact hh.not_ge (h.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,h'⟩))
  have hd : (Y.erase c).card ≤ v := by rw [card_erase_of_mem hc]; exact hy
  exact (full_hit l hN hn hM hu hk' (by omega : 0 < w) (hd.trans hw)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)))) _)


open Reach (bin_count bins)
open CloseRows
variable {s : ℕ}

theorem normal_direct (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*s+2 ≤ k) :
    (near G s).card*unit ≤ exactCost N M k M s Δ * n^2 := by
  apply direct h (by omega) _ hN hn hM hu hk
  refine ⟨board n,(card_board n).le.trans hM,?_⟩
  intro S hs
  have hne : S.Nonempty := card_pos.mp ((by omega : 0 < k).trans_le (h.big hs))
  obtain ⟨x,hx⟩ := (core_longest hne).ap.ne
  exact ⟨x,h.inside (mem_union_left A hs) (core_sub S hx),hx⟩
def normalCost (N M k t Δ T : ℕ) : ℕ :=
  running (fun s => if T = 1 then exactCost N M k M s Δ else bins N k s Δ T) t

theorem full_count (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hr : 0 < r)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    (t*G.card)*unit ≤ (∑ S ∈ G, clipped t S)*unit + normalCost N M k t Δ r * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) :
      (near G s).card*unit ≤ (if r = 1 then exactCost N M k M s Δ else bins N k s Δ r) * n^2 := by
    have he : 3*s+2 ≤ k := by have := mem_range.mp hs; omega
    split
    · exact normal_direct h hN hn hM hu he
    exact bin_count h hN hn hr hu he
  rw [← layers,add_mul,normalCost,running_eq]
  exact Nat.add_le_add_left (by simpa only [← sum_mul] using sum_le_sum hh) _


def loss (N M k t Δ : ℕ) : ℕ :=
  running (fun s => (k-2*s-2)*exactCost N M k M s Δ) t

theorem full_weighted (h : Data n k A G a) (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (ht : 0 < t) :
    (t*(k-1-t)*G.card)*unit ≤ (∑ S ∈ G, rowWeight k t S)*unit + loss N M k t Δ * n^2 := by
  have hh (s : ℕ) (hs : s ∈ range t) := Nat.mul_le_mul_left (k-2*s-2)
    (normal_direct (s:=s) h hN hn hM hu (by have := mem_range.mp hs; omega))
  rw [← Slope.layers_weighted G (by omega : 2*t ≤ k),add_mul,loss,running_eq]
  exact Nat.add_le_add_left (by simpa only [← mul_assoc,← sum_mul] using sum_le_sum hh) _


end ShortBound.Cedar
end
end Conjectures.Erdos272
