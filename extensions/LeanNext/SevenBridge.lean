module

public import LeanNext.SevenBridgeCount

/-!
One-label bound for the fixed-pair threshold in Section lg:high-method
and the second-minimum argument of Proposition lg:seven. This form uses
the board width alone to count the available occurrences.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset CloseRows ShortBound Holes WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k j d b : ℕ} {F G A : Family} {B Z : Block} {c a : ℤ}

theorem avoider_fan (w : Witness F n c B) (s : G ⊆ F)
    (h : Batch n k 1 d Z G) (x : ℤ) : (fans G x).card ≤ 2*B.card := by
  obtain ⟨D,hd,dx,bd⟩ := w.others x
  let V := fans G x
  have sub : V ⊆ G := filter_subset ..
  have hb : Hit.Base V B.card := by
    refine ⟨D,bd,?_⟩
    intro S hs
    have sg := sub hs
    obtain ⟨z,hz,zt⟩ := w.good.hits hd (s sg) (w.good.ne w.many hd)
    refine ⟨z,hz,?_⟩
    by_contra no
    have sf : (fringe S).card ≤ 1 := h.count sg
    have eq := card_le_one.mp sf z (mem_sdiff.mpr ⟨zt,no⟩) x (mem_filter.mp hs).2
    exact dx (eq ▸ hz)
  have le := Hit.witness_fan (h.sub sub) hb x
  exact (card_le_card (show V ⊆ fans V x from fun _ hs =>
    mem_filter.mpr ⟨hs,(mem_filter.mp hs).2⟩)).trans le

def charges (n k m : ℕ) (A : Family) :=
  ∑ i ∈ range m, (Holes.allowed n A ((k-5)*(i+1))).card

def cost (n k : ℕ) (A : Family) :=
  charges n k (n/(k-2)) A +
  charges n (k+1*(k-3)) (limit n k 1) A +
  charges n (k+2*(k-3)) (limit n k 2) A +
  charges n (k+3*(k-3)) (limit n k 3) A

theorem sum_marks (A : Family) (n j m : ℕ) (hk : 6 ≤ k) :
    (∑ i ∈ range m, (marks n k (i+1) j A).card) ≤
      charges n (k+j*(k-3)) (limit n k j) A := by
  let W := (range m).filter fun i => i+1 ≤ limit n k j
  have sub : W ⊆ range (limit n k j) := fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have eq : k+j*(k-3)-5 = k-5+j*(k-3) := by omega
  unfold charges
  rw [eq]
  apply le_trans _ (sum_le_sum_of_subset sub)
  unfold W
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  unfold marks
  split <;> simp

theorem bound (l : Data n k A G a) (lo : 6 ≤ k)
    (cap : ∀ d, 0 < d → ∀ x, (fans (atStep G 1 d) x).card ≤ 2*b) :
    (near G 1).card ≤ cost n k A + (6 + 2*(b-2))*(n/(k-2)) := by
  have cover := l.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  have total := cover.trans (sum_le_sum fun i _ =>
    step_cost l lo (Nat.succ_pos i) (cap (i+1) (Nat.succ_pos i)))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_range] at total
  have h1 := sum_marks A n 1 (n/(k-2)) lo
  have h2 := sum_marks A n 2 (n/(k-2)) lo
  have h3 := sum_marks A n 3 (n/(k-2)) lo
  unfold cost
  unfold charges at *
  rw [mul_comm (6 + 2*(b-2)),mul_add]
  omega

theorem charges_le (n k m : ℕ) (A : Family) : charges n k m A ≤ m*n := by
  unfold charges
  have h (i : ℕ) (_ : i ∈ range m) : (Holes.allowed n A ((k-5)*(i+1))).card ≤ n :=
    (card_filter_le ..).trans_eq (card_board n)
  simpa only [sum_const,smul_eq_mul,card_range] using sum_le_sum h

def raw (n j h : ℕ) :=
  (n + 2*(h-2) + 6)*(n/(j-2)) +
    n*(n/(2*(j-3)-1) + n/(3*(j-3)-1) + n/(4*(j-3)-1))

theorem family (w : Witness F n c B) (hj : 6 ≤ j) (s : G ⊆ F)
    (cr : ∀ X ∈ G, ¬AP X) (sz : ∀ X ∈ G, j ≤ X.card) :
    (near G 1).card ≤ raw n j B.card := by
  obtain ⟨p,data⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have sub := union_subset s os
  have l : Data n j (ordinary F) G p := ⟨data.atlas,w.inside.sub sub,w.good.sub sub,
    fun X => cr X,fun X => sz X⟩
  have fan (d : ℕ) (hd : 0 < d) (x : ℤ) :
      (fans (atStep G 1 d) x).card ≤ 2*B.card :=
    avoider_fan w ((filter_subset ..).trans ((filter_subset ..).trans s))
      (l.make (by omega : 3*1+2 ≤ j) hd) x
  apply (bound l hj fan).trans
  unfold cost raw
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (charges_le ..) (charges_le ..)) (charges_le ..)) (charges_le ..)) _)
  unfold limit
  exact le_of_eq (by ring)

end
end Conjectures.Erdos272.Middle.SevenBridge
