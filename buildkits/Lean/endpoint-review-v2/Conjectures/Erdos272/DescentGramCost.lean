module

public import Conjectures.Erdos272.GramCheck

/-! The raised pair fee in both alternatives of the shortest-layer dichotomy. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


set_option maxHeartbeats 70000
namespace WorstPoint.Gram
open scoped Classical
open ShortBound GramCheck Holes
open Mid (Policy)
open PairRay.DescentArm

variable {n K k H t Δ : ℕ} {F G A : Family} {B Y : Block} {c u a : ℤ}
variable {lift : Bool} {b : Policy}

def Case (lift : Bool) (F : Family) (n k : ℕ) : Prop :=
  if lift then Sparse F n k else Wide F n k

theorem slots_mono (hk : k ≤ H) {r s : ℕ} (hr : r ≤ s) : slots k r ≤ slots H s := by
  unfold slots
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul
    (Nat.sub_le_sub_right hk _) (Nat.sub_le_sub_right hk _)) hr) _

theorem Case.support (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hn' : n ≤ 1319)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ Y.card ∧ PairRay.Hit.totalHit D G t*unit ≤ hitPrice lift b k H t*n := by
  have hd := discount1319 hn' ht ht'
  have hv : B.card ≤ H*b.ep/b.high :=
    (Nat.le_div_iff_mul_le hhi).mpr (hep.trans (Nat.mul_le_mul_right _ hH))
  cases lift with
  | false =>
    simp only [hitPrice,Bool.false_eq_true,ite_false]
    change Wide F n Y.card at hc
    obtain ⟨D,hD,he⟩ := hc.support h r hd hg (by omega) hl (by omega) hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-2) (by omega)
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (slots_mono hH hv)))⟩
  | true =>
    simp only [hitPrice,HitCheck.hitPrice,ite_true]
    obtain ⟨D,hD,he⟩ := PairRay.Hit.twin hd h r hg hl hw hj (by omega : 0 < b.N)
      hn (by omega : 0 < k-1) (by omega)
    have hu : twinSlots Y.card B.card ≤ (H-1)^2+H*b.ep/b.high :=
      Nat.add_le_add (Nat.pow_le_pow_left (Nat.sub_le_sub_right hH _) _) hv
    exact ⟨D,hD,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu))⟩

theorem Case.hit_count (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 1319)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ hitPrice lift b k H t*n + Hit.cost b.N b.M (level lift k) H t Δ*n^2 := by
  obtain ⟨D,hD,he⟩ := hc.support h r hg hk hH hk₀ hl hw hj hN hn hn' hhi hep ht ht'
  exact (PairRay.Hit.full l hN hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)

end WorstPoint.Gram

end
end Conjectures.Erdos272
