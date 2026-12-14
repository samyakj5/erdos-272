module

public import Conjectures.Erdos272.ReduceSecond

/-! The incidence and deficiency counts in lg:plane-price.
The ground set need not be identified with a standard finite type.
All the degrees are taken from the actual family of lines. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PlaneDeficit

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {F : Finset (Finset α)}

/-- Double count incidences on an arbitrary test set with a weight per point. -/
theorem weighted_incidence (S : Finset α) (G : Finset (Finset α)) (f : α → ℕ) :
    ∑ x ∈ S, (G.filter fun A => x ∈ A).card * f x =
      ∑ A ∈ G, ∑ x ∈ S ∩ A, f x := by
  calc
    _ = ∑ x ∈ S, ∑ A ∈ G, if x ∈ A then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro A _
      have h : S.filter (fun x => x ∈ A) = S ∩ A := by
        ext x
        simp
      rw [← sum_filter, h]

theorem incidence (S : Finset α) (G : Finset (Finset α)) :
    ∑ x ∈ S, (G.filter fun A => x ∈ A).card = ∑ A ∈ G, (S ∩ A).card := by
  simpa only [sum_const, smul_eq_mul, mul_one] using weighted_incidence S G (fun _ => 1)

theorem line_degree_sum
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    {A : Finset α} (hA : A ∈ F) :
    ∑ x ∈ A, (F.filter fun B => x ∈ B).card = F.card + 5 := by
  rw [incidence]
  calc
    _ = ∑ B ∈ F, (1 + if B = A then 5 else 0 : ℕ) := by
      apply sum_congr rfl
      intro B hB
      by_cases h : B = A
      · subst B
        simp [hsize A hA]
      · rw [ite_eq_right h, hone A hA B hB (Ne.symm h)]
    _ = _ := by simp [sum_add_distrib, hA]

/-- A nonempty pencil has five distinct peripheral points per line. -/
theorem pencil_card
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (x : α) (hx : 0 < (F.filter fun A => x ∈ A).card) :
    ((F.filter fun A => x ∈ A).biUnion id).card =
      5 * (F.filter fun A => x ∈ A).card + 1 := by
  let P := F.filter fun A => x ∈ A
  have hd : Set.PairwiseDisjoint (P : Set (Finset α)) (fun A => A.erase x) := by
    intro A hA B hB hne
    obtain ⟨ha, xa⟩ := mem_filter.mp (show A ∈ P from hA)
    obtain ⟨hb, xb⟩ := mem_filter.mp (show B ∈ P from hB)
    obtain ⟨z,hz⟩ := card_eq_one.mp (hone A ha B hb hne)
    refine disjoint_left.mpr ?_
    intro t ht ht'
    have hxz : x ∈ A ∩ B := mem_inter.mpr ⟨xa, xb⟩
    have htz : t ∈ A ∩ B := mem_inter.mpr ⟨(mem_erase.mp ht).2, (mem_erase.mp ht').2⟩
    rw [hz, mem_singleton] at hxz htz
    exact (mem_erase.mp ht).1 (htz.trans hxz.symm)
  have he : (P.biUnion id).erase x = P.biUnion (fun A => A.erase x) := by
    ext t
    simp only [mem_erase, mem_biUnion, id_eq]
    constructor
    · rintro ⟨hne,A,hA,ht⟩
      exact ⟨A,hA,hne,ht⟩
    · rintro ⟨A,hA,hne,ht⟩
      exact ⟨hne,A,hA,ht⟩
  have hx' : x ∈ P.biUnion id := by
    obtain ⟨A,hA⟩ := card_pos.mp hx
    exact mem_biUnion.mpr ⟨A,hA,(mem_filter.mp hA).2⟩
  have hc : ((P.biUnion id).erase x).card = 5 * P.card := by
    rw [he, card_biUnion hd]
    have hp (A : Finset α) (hA : A ∈ P) : (A.erase x).card = 5 := by
      obtain ⟨ha,xa⟩ := mem_filter.mp hA
      rw [card_erase_of_mem xa, hsize A ha]
    rw [sum_congr rfl hp, sum_const, smul_eq_mul, Nat.mul_comm]
  rw [card_erase_of_mem hx'] at hc
  have hpos := card_pos.mpr (show (P.biUnion id).Nonempty from ⟨x,hx'⟩)
  change (P.biUnion id).card = 5 * P.card + 1
  omega

theorem degree_le_six (hU : U.card = 31)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (x : α) : (F.filter fun A => x ∈ A).card ≤ 6 := by
  by_cases hx : 0 < (F.filter fun A => x ∈ A).card
  · have hs : (F.filter fun A => x ∈ A).biUnion id ⊆ U := by
      intro t ht
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp ht
      exact hsub A (mem_filter.mp hA).1 ha
    have h := card_le_card hs
    rw [pencil_card hsize hone x hx, hU] at h
    omega
  omega

def deficit (G : Finset (Finset α)) (x : α) : ℕ :=
  6 - (G.filter fun A => x ∈ A).card

theorem degree_sum (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6) :
    ∑ x ∈ U, (F.filter fun A => x ∈ A).card = F.card * 6 := by
  rw [incidence]
  have h (A : Finset α) (hA : A ∈ F) : (U ∩ A).card = 6 := by
    rw [inter_eq_right.mpr (hsub A hA), hsize A hA]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

theorem degree_square_sum (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) :
    ∑ x ∈ U, (F.filter fun A => x ∈ A).card * (F.filter fun A => x ∈ A).card =
      F.card * (F.card + 5) := by
  let d := fun x : α => (F.filter fun A => x ∈ A).card
  have h (A : Finset α) (hA : A ∈ F) : ∑ x ∈ U ∩ A, d x = F.card + 5 := by
    rw [inter_eq_right.mpr (hsub A hA)]
    exact line_degree_sum hsize hone hA
  rw [weighted_incidence U F d, sum_congr rfl h, sum_const, smul_eq_mul]

theorem deficit_sum (hU : U.card = 31)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1) :
    ∑ x ∈ U, deficit F x = 6 * (31 - F.card) := by
  have h (x : α) (_ : x ∈ U) :
      deficit F x + (F.filter fun A => x ∈ A).card = 6 :=
    Nat.sub_add_cancel (degree_le_six hU hsub hsize hone x)
  have he := sum_congr rfl h
  rw [sum_add_distrib, degree_sum hsub hsize, sum_const, smul_eq_mul, hU] at he
  omega

private theorem falling (v : ℕ) : v * (v - 1) + v = v * v := by
  cases v with
  | zero => rfl
  | succ v => simp [Nat.mul_succ]

private theorem complement (d : ℕ) (hd : d ≤ 6) :
    (6 - d) * (6 - d - 1) + 11 * d = d * d + 30 := by
  have he := Nat.sub_add_cancel hd
  have h1 := congrArg (fun x => (6 - d) * x) he
  have h2 := congrArg (fun x => d * x) he
  linarith only [falling (6 - d), h1, h2, he]

theorem deficit_pairs (hU : U.card = 31)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hhi : F.card ≤ 31) :
    ∑ x ∈ U, deficit F x * (deficit F x - 1) =
      (31 - F.card) * (31 - F.card - 1) := by
  have h (x : α) (_ : x ∈ U) :
      deficit F x * (deficit F x - 1) + 11 * (F.filter fun A => x ∈ A).card =
        (F.filter fun A => x ∈ A).card * (F.filter fun A => x ∈ A).card + 30 :=
    complement _ (degree_le_six hU hsub hsize hone x)
  have he := sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, degree_sum hsub hsize,
    degree_square_sum hsub hsize hone, sum_const, smul_eq_mul, hU] at he
  have hc := Nat.sub_add_cancel hhi
  have h1 := congrArg (fun x => (31 - F.card) * x) hc
  have h2 := congrArg (fun x => F.card * x) hc
  linarith only [he, falling (31 - F.card), hc, h1, h2]

/-- This is the point used to adjoin another line in the construction. -/
theorem exists_degree_five (hU : U.card = 31)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hlo : 26 ≤ F.card) (hhi : F.card < 31) :
    ∃ x ∈ U, (F.filter fun A => x ∈ A).card = 5 := by
  by_contra! hn
  have ht (x : α) (hx : x ∈ U) : deficit F x ≤ deficit F x * (deficit F x - 1) := by
    have h := hn x hx
    by_cases hz : deficit F x = 0
    · simp [hz]
    have hp : 1 ≤ deficit F x - 1 := by
      unfold deficit at *
      omega
    exact (Nat.mul_one (deficit F x)).symm.le.trans (Nat.mul_le_mul_left _ hp)
  have he := sum_le_sum ht
  rw [deficit_sum hU hsub hsize hone, deficit_pairs hU hsub hsize hone hhi.le] at he
  have hb := Nat.mul_le_mul_left (31 - F.card) (show 31 - F.card - 1 ≤ 4 by omega)
  omega

theorem all_degree_six (hU : U.card = 31)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hcard : F.card = 31) (x : α) (hx : x ∈ U) :
    (F.filter fun A => x ∈ A).card = 6 := by
  have he := deficit_sum hU hsub hsize hone
  have hl := single_le_sum (f := deficit F) (fun _ _ => Nat.zero_le _) hx
  rw [he, hcard] at hl
  have hd := degree_le_six hU hsub hsize hone x
  unfold deficit at hl
  omega

end Conjectures.Erdos272.Middle.PlaneDeficit
