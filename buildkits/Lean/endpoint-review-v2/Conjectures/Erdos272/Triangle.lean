module

public import Conjectures.Erdos272.Loss

/-! A discrete endpoint count with a length cutoff. The chord inequality holds row by row. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {i j b m n d : ℕ} {q : ℕ × ℕ}

def corner (i j b : ℕ) := (range (j+1) ×ˢ range (i+1)).filter fun p => b ≤ p.2+p.1+1

@[simp] theorem mem_corner : q ∈ corner i j b ↔ q.1 ≤ j ∧ q.2 ≤ i ∧ b ≤ q.2+q.1+1 := by
  simp [corner,and_assoc]

theorem corner_rows (i j b : ℕ) :
    (corner i j b).card = ∑ y ∈ range (j+1), (i+1-(b-(y+1))) := by
  unfold corner
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro y _
  rw [sum_boole,Nat.cast_id]
  have he : (range (i+1)).filter (fun x => b ≤ x+y+1) = Icc (b-(y+1)) i := by
    ext x; rw [mem_filter,mem_range,mem_Icc]; omega
  rw [he,Nat.card_Icc]

theorem corner_rectangle (i j b : ℕ) : (corner i j b).card ≤ (i+1)*(j+1) := by
  exact (card_filter_le ..).trans (le_of_eq (by rw [card_product,card_range,card_range,mul_comm]))

theorem corner_chord (hm : m ≤ i) (j b : ℕ) :
    (i+1)*(corner m j b).card ≤ (m+1)*(corner i j b).card := by
  rw [corner_rows,corner_rows,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  generalize b-(y+1) = k
  by_cases h : k ≤ m+1
  · have h' : k ≤ i+1 := by omega
    have h1 := Nat.mul_le_mul_right k (Nat.succ_le_succ hm)
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm (i+1) (m+1)]
    exact Nat.sub_le_sub_left h1 _
  rw [Nat.sub_eq_zero_of_le (by omega : m+1 ≤ k),mul_zero]
  exact Nat.zero_le _

def rising (b r : ℕ) := ∑ x ∈ range r, (x+1-b)

theorem rising_count (b r : ℕ) :
    2*rising b r = (r-b)*(r-b+1) := by
  induction r with
  | zero => simp [rising]
  | succ r ih =>
    have h : rising b (r+1) = rising b r + (r+1-b) := sum_range_succ ..
    rw [h,mul_add,ih]
    by_cases hb : b ≤ r
    · rw [show r+1-b = r-b+1 by omega]; ring
    rw [show r-b = 0 by omega,show r+1-b = 0 by omega]

theorem corner_area (i j b : ℕ) :
    2*(corner i j b).card + (i+1-b)*(i+1-b+1) + (j+1-b)*(j+1-b+1) =
      (i+j+2-b)*(i+j+2-b+1) := by
  have he : (corner i j b).card + rising b (i+1) + rising b (j+1) = rising b (i+j+2) := by
    rw [corner_rows,rising,rising,rising,show i+j+2 = i+1+(j+1) by omega,sum_range_add (f := fun x => x+1-b) (i+1) (j+1)]
    rw [add_comm _ (∑ x ∈ range (i+1), (x+1-b)),add_assoc,← sum_add_distrib]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro x _
    omega
  rw [← rising_count,← rising_count,← rising_count,← mul_add,← mul_add,he]

end
end Conjectures.Erdos272
