module

public import Conjectures.Erdos272.WeldCost
public import Conjectures.Erdos272.PondPrice

/-! Use the accumulated costs for both the pair and weighted estimates. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Pond
open scoped Classical

abbrev Valid := Basin.Valid
abbrev cost := Weld.cost
open Weld (direct)

open WorstPoint Holes PairRay PairRay.DescentArm
open PairRay.Hit (touching twin rest_scaled)
variable {n N M i k H t Δ ep high v r α β σ : ℕ} {F G A : Family} {B Y D : Block} {c u a : ℤ}
theorem full_hit (hcR : Valid Δ α β σ) (hcN : 400 ≤ N) (hband : Pine.Band n A α β) (h : Data n k A G a) (hs : 6 ≤ k) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) (hH : 0 < H) (hD : D.card ≤ H) :
    G.card*unit*t ≤ PairRay.Hit.totalHit D G t*unit + ShortBound.Pond.cost N M k H t Δ α β σ*n^2 := by
  have hi : PairRay.Hit.touching D G ⊆ G := filter_subset ..
  have hi' : PairRay.Hit.touching D G ∪ A ⊆ G ∪ A := union_subset_union hi Subset.rfl
  have ht : Data n k A (PairRay.Hit.touching D G) a :=
    ⟨h.atlas,h.inside.sub hi',h.good.sub hi',fun _ hs => h.crooked (hi hs),
      fun _ hs => h.big (hi hs)⟩
  have hw : ShortBound.Hit.Base (PairRay.Hit.touching D G) H :=
    ⟨D,hD,fun _ hs => (mem_filter.mp hs).2⟩
  rw [mul_comm _ t,← mul_assoc,← PairRay.Hit.split h hk D,add_mul,← running_eq]
  exact Nat.add_le_add_left (direct hcR hcN hband ht hH hw hn hM hu hk hs) _

open CloseRows
variable {s : ℕ}

theorem normal_direct (hcR : Valid Δ α β σ) (hcN : 400 ≤ N) (hband : Pine.Band n A α β) (h : Data n k A G a) (hs : 6 ≤ k) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    running (fun s => (near G s).card) t*unit ≤ cost N M k M t Δ α β σ * n^2 := by
  apply direct hcR hcN hband h (by omega) _ hn hM hu hk hs
  refine ⟨board n,(card_board n).le.trans hM,?_⟩
  intro S hs
  have hne : S.Nonempty := card_pos.mp ((by omega : 0 < k).trans_le (h.big hs))
  obtain ⟨x,hx⟩ := (core_longest hne).ap.ne
  exact ⟨x,h.inside (mem_union_left A hs) (core_sub S hx),hx⟩


def loss (N M k t Δ lo hi u : ℕ) :=
  (k-2*t)*cost N M k M t Δ lo hi u +
    2*running (fun s => cost N M k M s Δ lo hi u) t

theorem abel (a : ℕ → ℕ) (ht : 2*t ≤ k) :
    running (fun j => (k-2*j-2)*a j) t =
      (k-2*t)*running a t + 2*running (running a) t := by
  induction t with
  | zero => simp [running]
  | succ t ih =>
    have he : k-2*t = k-2*(t+1)+2 := by omega
    simp only [running]
    rw [ih (by omega),he]
    rw [Nat.add_sub_cancel]
    ring

theorem full_weighted (hcR : Valid Δ α β σ) (hcN : 400 ≤ N)
    (hband : Pine.Band n A α β) (h : Data n k A G a) (hs : 6 ≤ k) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1) :
    (t*(k-1-t)*G.card)*unit ≤ (∑ S ∈ G, rowWeight k t S)*unit + loss N M k t Δ α β σ * n^2 := by
  have he := normal_direct hcR hcN hband h hs hn hM hu hk
  have hh (s : ℕ) (hh : s ∈ range t) :=
    normal_direct (t:=s) hcR hcN hband h hs hn hM hu (by have := mem_range.mp hh; omega)
  have hn' := sum_le_sum hh
  rw [← sum_mul,← sum_mul,← running_eq,← running_eq] at hn'
  rw [← Slope.layers_weighted G (by omega : 2*t ≤ k),add_mul,← running_eq,abel _ (by omega)]
  apply Nat.add_le_add_left
  unfold loss
  linarith only [Nat.mul_le_mul_left (k-2*t) he,hn']
open Crest (armPrice)
open WorstPoint.Gram GramCheck

variable {lift : Bool} {b : Mid.Policy}

theorem gram_count (hcR : Valid Δ α β σ) (hcN : 400 ≤ b.N) (hband : Pine.Band n A α β) (hc : Case lift F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hk : k ≤ Y.card) (hH : Y.card ≤ H) (hk₀ : 4 ≤ k) (hk₆ : 6 ≤ level lift k)
    (hl : Y.card ≤ B.card) (hw : B.card ≤ n) (hj : 2*Y.card ≤ n)
    (hN : 150 ≤ b.N) (hn : b.N ≤ n) (hM : n ≤ b.M) (hn' : n ≤ 631)
    (hhi : 0 < b.high) (hep : B.card*b.high ≤ Y.card*b.ep)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ level lift k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ armPrice lift b k H t*n + Pond.cost b.N b.M (level lift k) H t Δ α β σ*n^2 := by
  obtain ⟨D,hD,he⟩ := give_support hc h r hg hk hH hk₀ hl hw hj hN hn hn' hhi hep ht ht'
  exact (full_hit hcR hcN hband l hk₆ hn hM hu hk' (by omega : 0 < H) (hD.trans hH)).trans
    (Nat.add_le_add_right he _)



end ShortBound.Pond
end
end Conjectures.Erdos272
