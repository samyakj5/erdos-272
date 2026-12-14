module

public import Conjectures.Erdos272.RowBudget

/-! Use ordered pairs of distinct elements to retain excess incidence in the second moment. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
variable {F G : Family} {W : Block → ℕ} {n k : ℕ} {S B : Block} {x y : ℤ}

theorem total (G : Family) (W : Block → ℕ) (B : Block) :
    (∑ x ∈ B, (mass G W x)^2) = ∑ S ∈ G, W S*(∑ x ∈ S ∩ B, mass G W x) := by
  calc
    _ = ∑ x ∈ B, ∑ S ∈ G, if x ∈ S then W S * mass G W x else 0 := by
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter,← sum_mul,sq]
      rfl
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun S _ => ?_)
      rw [← sum_filter,← mul_sum,filter_mem_eq_inter,inter_comm]

theorem sum_marks (hb : Inside n G) (W : Block → ℕ) (P : Block → Block)
    (hp : ∀ S ∈ G, P S ⊆ S) :
    ∑ y ∈ board n, (∑ S ∈ G.filter (fun S => y ∈ P S), W S) =
      ∑ S ∈ G, (P S).card * W S := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ((hp S hS).trans (hb hS)),
    sum_const,smul_eq_mul]

theorem plus (hf : Good F) (hs : S ∈ F) (hg : G ⊆ F) (hz : Star G y) (hy : y ∈ S)
    (W : Block → ℕ) :
    (∑ T ∈ F, W T) + (∑ x ∈ S.erase y, mass G W x) ≤ ∑ x ∈ S, mass F W x := by
  have hh : (∑ T ∈ F \ G, W T) ≤ ∑ x ∈ S, mass (F \ G) W x := by
    apply hit_mass
    intro T hT
    exact hf.hits hs (mem_sdiff.mp hT).1 ⟨y,hy⟩
  have hW : ∑ T ∈ G, W T = mass G W y := by
    unfold mass through
    rw [filter_true_of_mem (fun _ hT => hz hT)]
  calc
    _ = (∑ T ∈ F \ G, W T) + ∑ x ∈ S, mass G W x := by
      rw [← sum_sdiff hg,hW,add_assoc,add_comm (mass G W y),sum_erase_add _ _ hy]
    _ ≤ (∑ x ∈ S, mass (F \ G) W x) + ∑ x ∈ S, mass G W x := Nat.add_le_add_right hh _
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      simp only [mass,through,sum_filter]
      exact sum_sdiff hg

theorem upper (hf : Good F) (hb : Inside n F) (hg : G ⊆ F) (hz : Star G y)
    (W : Block → ℕ) :
    (∑ S ∈ G, W S) * (∑ S ∈ F, W S) + (∑ x ∈ (board n).erase y, (mass G W x)^2) ≤
    ∑ S ∈ G, W S * (∑ x ∈ S, mass F W x) := by
  rw [total,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  have he : S ∩ (board n).erase y = S.erase y := by
    ext x
    simp only [mem_inter,mem_erase]
    have : x ∈ S → x ∈ board n := fun he => hb (hg hS) he
    tauto
  rw [he,← mul_add]
  exact Nat.mul_le_mul_left _ (plus hf (hg hS) hg hz (hz hS) W)


def marked (F : Family) (P : Block → Block) (y : ℤ) := F.filter fun S => y ∈ P S

theorem lower (hb : Inside n F) (W : Block → ℕ) (P : Block → Block)
    (hp : ∀ S ∈ F, P S ⊆ S) (hc : ∀ S ∈ F, (P S).card = k) (hx : x ∈ board n) :
    (k-1)^2 * (mass F W x)^2 ≤
      (n-1) * (∑ y ∈ (board n).erase x, (mass (marked F P y) W x)^2) := by
  have hu : (k-1)*mass F W x ≤ ∑ y ∈ (board n).erase x, mass (marked F P y) W x := by
    unfold mass through marked
    simp_rw [filter_filter,sum_filter]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro S hS
    by_cases h : x ∈ S
    · simp only [h,and_true,ite_true,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      have hsub : (P S).erase x ⊆ (board n).erase x ∩ P S :=
        subset_inter (erase_subset_erase x ((hp S hS).trans (hb hS))) (erase_subset ..)
      have := card_le_card hsub
      rw [card_erase_eq_ite,hc S hS] at this
      split at this <;> omega
    simp [h]
  have ht := sum_mul_sq_le_sq_mul_sq ((board n).erase x) (fun _ => (1:ℕ))
    (fun y => mass (marked F P y) W x)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hx,card_board] at ht
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hu 2).trans ht

theorem variance (hf : Good F) (hb : Inside n F) (hk : ∀ S ∈ F, k ≤ S.card)
    (W : Block → ℕ) :
    k * (n-1) * (∑ S ∈ F, W S)^2 + (k-1)^2 * (∑ x ∈ board n, (mass F W x)^2) ≤
      k * (n-1) * (∑ x ∈ board n, (mass F W x)^2) := by
  obtain ⟨P,hp,hc⟩ : ∃ P : Block → Block, (∀ S ∈ F, P S ⊆ S) ∧
      (∀ S ∈ F, (P S).card = k) := by
    have h : ∀ S : Block, ∃ T : Block, T ⊆ S ∧ (S ∈ F → T.card = k) := by
      intro S
      by_cases hS : S ∈ F
      · obtain ⟨T,_,hT,he⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp) (hk S hS)
        exact ⟨T,hT,fun _ => he⟩
      exact ⟨S,Subset.rfl,by simp [hS]⟩
    choose P hp hc using h
    exact ⟨P,fun S _ => hp S,fun S hS => hc S hS⟩
  have hu := sum_le_sum (s:=board n) (fun y _ => upper hf hb (G:=marked F P y)
    (filter_subset ..) (fun S hS => hp S (mem_filter.mp hS).1 (mem_filter.mp hS).2) W)
  have hm (f : Block → ℕ) : (∑ y ∈ board n, ∑ S ∈ marked F P y, f S) = k*(∑ S ∈ F, f S) := by
    unfold marked
    rw [sum_marks hb f P hp,mul_sum]
    exact sum_congr rfl (fun S hS => by rw [hc S hS])
  rw [sum_add_distrib,← sum_mul,hm W,hm] at hu
  have he : (∑ S ∈ F, W S * ∑ x ∈ S, mass F W x) = ∑ x ∈ board n, (mass F W x)^2 := by
    rw [total]
    exact sum_congr rfl (fun S hS => by rw [inter_eq_left.mpr (hb hS)])
  rw [he] at hu
  have hl := sum_le_sum (s:=board n) (fun x hx => lower hb W P hp hc hx)
  rw [← mul_sum,← mul_sum] at hl
  have swap : (∑ x ∈ board n, ∑ y ∈ (board n).erase x, (mass (marked F P y) W x)^2) =
      ∑ y ∈ board n, ∑ x ∈ (board n).erase y, (mass (marked F P y) W x)^2 := by
    simp_rw [← filter_ne',sum_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by simp only [ne_comm]))
  rw [swap] at hl
  nlinarith only [hl,Nat.mul_le_mul_left (n-1) hu]


theorem bounded (hf : Good F) (hb : Inside n F) (hk : ∀ S ∈ F, k ≤ S.card)
    (h : 0 < k) {D : ℕ} (hD : k*(n-1) ≤ D) (W : Block → ℕ) :
    D * (∑ S ∈ F, W S)^2 ≤ (D-(k-1)^2) * (∑ x ∈ board n, (mass F W x)^2) := by
  have hh := square_mass hf hb (fun S hs => card_pos.mp (h.trans_le (hk S hs))) W
  have hv := variance hf hb hk W
  have h₁ := Nat.sub_add_cancel hD
  have h₂ : D ≤ D-(k-1)^2+(k-1)^2 := by omega
  nlinarith only [hv,Nat.mul_le_mul_left (D-k*(n-1)) hh,
    congrArg (fun x => x * (∑ S ∈ F, W S)^2) h₁,
    congrArg (fun x => x * (∑ x ∈ board n, (mass F W x)^2)) h₁,
    Nat.mul_le_mul_right (∑ x ∈ board n, (mass F W x)^2) h₂]

end Tidal

end
end Conjectures.Erdos272
