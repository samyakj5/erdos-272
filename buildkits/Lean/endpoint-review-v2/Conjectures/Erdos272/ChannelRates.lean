module

public import Conjectures.Erdos272.ChannelCodes

/-! Sum the verified prices for all possible separations. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


variable {M Q E : ℕ} {Y : Block} {xs : List Slot}
def Rates (M t : ℕ) (xs : List Slot) : Prop := ∀ i ∈ xs, Rate M t i.1 i.2

theorem Rates.nil (M t : ℕ) : Rates M t [] := by simp [Rates]

theorem Rates.cons {c : ℕ} (hh : Rate M t g c) (ht : Rates M t xs) :
    Rates M t ((g,c)::xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hh
  exact ht i hi

def estimate (xs : List Slot) (M t g : ℕ) :=
  match xs with
  | [] => DescentArm.estimate M t g
  | i::l => if i.1=g then i.2 else estimate l M t g

theorem estimate_bound (hxs : Rates M t xs) (hg : 0 < g) :
    Rate M t g (estimate xs M t g) := by
  induction xs with
  | nil => exact backup hg
  | cons i xs ih =>
    rw [estimate]
    split
    next h => exact h ▸ hxs i (by simp)
    exact ih (fun j hj => hxs j (List.mem_cons_of_mem i hj))

def excess (xs : List Slot) (M t Q i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => excess xs M t Q i k + (estimate xs M t (i+k+1) - Q)

theorem excess_eq (xs : List Slot) (M t Q i j : ℕ) :
    excess xs M t Q i j = ∑ g ∈ Icc (i+1) (i+j), (estimate xs M t g - Q) := by
  induction j with
  | zero => simp [excess]
  | succ j ih => rw [← add_assoc i j 1,sum_Icc_succ_top (by omega),excess,ih]

theorem excess_add (xs : List Slot) (M t Q i j k : ℕ) :
    excess xs M t Q i (j+k) = excess xs M t Q i j + excess xs M t Q (i+j) k := by
  induction k with
  | zero => simp [excess]
  | succ k ih => rw [← add_assoc j k 1,excess,excess,ih,add_assoc i j k,add_assoc (excess xs M t Q i j)]

theorem excess_side (hxs : Rates M t xs) (hM : n ≤ M) (hx : x ∈ board n)
    (hy : Y ⊆ board n) (hn : x ∉ Y)
    (hs : (∀ y ∈ Y, x < y) ∨ (∀ y ∈ Y, y < x)) :
    ∑ y ∈ Y, (fee n t x y - Q) ≤ excess xs M t Q 0 (M-1) := by
  let f := fun y : ℤ => (y-x).natAbs
  have hf : Set.InjOn f Y := by
    intro y hy z hz he
    unfold f at he
    rcases hs with h|h <;> have := h y hy <;> have := h z hz <;> omega
  have hv : Y.image f ⊆ Icc 1 (M-1) := by
    intro g hg
    obtain ⟨y,hY,rfl⟩ := mem_image.mp hg
    have hxy : y ≠ x := by rintro rfl; contradiction
    have := mem_board.mp hx
    have := mem_board.mp (hy hY)
    exact mem_Icc.mpr (by unfold f; omega)
  rw [excess_eq,zero_add,zero_add]
  apply le_trans _ (sum_le_sum_of_subset hv)
  rw [sum_image hf]
  apply sum_le_sum
  intro y hY
  have hxy : y ≠ x := by rintro rfl; contradiction
  exact Nat.sub_le_sub_right (estimate_bound hxs (by omega : 0 < (y-x).natAbs) hM rfl) _

theorem discount_of_excess (hxs : Rates M t xs) (hM : n ≤ M) (he : 2*excess xs M t Q 0 (M-1) ≤ E) :
    Discount n t Q E := by
  intro x hx Y hy hn
  have hl : ∑ y ∈ Y, (fee n t x y - Q) ≤ E := by
    rw [← sum_filter_add_sum_filter_not Y (fun y => x < y)]
    have h₁ : Y.filter (fun y => x < y) ⊆ Y := filter_subset ..
    have h₂ : Y.filter (fun y => ¬x < y) ⊆ Y := filter_subset ..
    apply (Nat.add_le_add (excess_side hxs hM hx (h₁.trans hy) (fun h => hn (h₁ h))
      (.inl fun _ h => (mem_filter.mp h).2)) (excess_side hxs hM hx (h₂.trans hy)
      (fun h => hn (h₂ h)) (.inr (by
        intro y h
        have hm := (mem_filter.mp h).2
        have hxy : y ≠ x := by rintro rfl; exact hn (h₂ h)
        omega)))).trans
    rwa [← two_mul]
  have hg := sum_le_sum (s:=Y) (fun y _ =>
    show fee n t x y ≤ Q + (fee n t x y - Q) by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hg
  exact hg.trans (Nat.add_le_add_left hl _)


end PairRay.Channel

end
end Conjectures.Erdos272
