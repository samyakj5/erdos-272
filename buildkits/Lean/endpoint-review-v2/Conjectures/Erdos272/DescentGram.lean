module

public import Conjectures.Erdos272.ReduceRegular24Sum

/-! Counting an equicardinal family with intersection sizes one and k−1 by its incidence vectors. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Gram
open scoped Classical
variable {n k R : ℕ} {G : Family}

structure Tight (G : Family) (k : ℕ) : Prop where
  four : 4 ≤ k
  size : ∀ S ∈ G, S.card = k
  meet : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → (S ∩ T).card = 1 ∨ (S ∩ T).card = k-1

def close (S T : Block) := 1 < (S ∩ T).card

theorem Tight.same (h : Tight G k) {S T : Block} (hs : S ∈ G) (ht : T ∈ G)
    (hc : close S T) : k-1 ≤ (S ∩ T).card := by
  by_cases he : S = T
  · rw [he,inter_self,h.size T ht]; omega
  have := h.meet S hs T ht he
  unfold close at hc
  omega

theorem Tight.trans (h : Tight G k) {S T U : Block}
    (hs : S ∈ G) (ht : T ∈ G) (hu : U ∈ G) (h₁ : close S T) (h₂ : close T U) :
    close S U := by
  have hb := card_inter_add_card_union (S ∩ T) (T ∩ U)
  have hl := h.same hs ht h₁
  have hr := h.same ht hu h₂
  have hp : ((S ∩ T) ∪ (T ∩ U)).card ≤ T.card :=
    card_le_card (union_subset inter_subset_right inter_subset_left)
  have hq : ((S ∩ T) ∩ (T ∩ U)).card ≤ (S ∩ U).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_right)
  have := h.size T ht
  have := h.four
  unfold close
  omega

def score (f : ↥G → Fin R) := ∑ T : ↥G, (f T).val

def group (S : ↥G) : Finset ↥G := univ.filter fun T => close S.val T.val

def subtotal (f : ↥G → Fin R) (S : ↥G) := ∑ T ∈ group S, (f T).val

theorem Tight.group_eq (h : Tight G k) (S T : ↥G) (ht : T ∈ group S) :
    group S = group T := by
  have hc := (mem_filter.mp ht).2
  have ht : close T.val S.val := by unfold close; rw [inter_comm]; exact hc
  ext U
  simp only [group,mem_filter,mem_univ,true_and]
  exact ⟨h.trans T.property S.property U.property ht,h.trans S.property T.property U.property hc⟩

def col (f : ↥G → Fin R) (x : ℤ) :=
  ∑ T : ↥G, if x ∈ T.val then (f T).val else 0

theorem Tight.identity (h : Tight G k) (f : ↥G → Fin R) (S : ↥G) :
    ∑ x ∈ S.val, col f x = score f + (k-2)*subtotal f S + (f S).val := by
  have h₁ (T : ↥G) :
      (∑ x ∈ S.val, if x ∈ T.val then (f T).val else 0) =
      (f T).val + (if close S.val T.val then (k-2)*(f T).val else 0) +
        (if S = T then (f T).val else 0) := by
    have hh : S.val.filter (fun x => x ∈ T.val) = S.val ∩ T.val := by ext; simp
    rw [← sum_filter,hh,sum_const,smul_eq_mul]
    have hk := h.four
    by_cases he : S = T
    · subst T
      have hc : close S.val S.val := by unfold close; rw [inter_self,h.size _ S.property]; omega
      rw [ite_eq_left hc,ite_eq_left rfl,inter_self,h.size _ S.property]
      linarith only [congrArg (fun v => v*(f S).val) (Nat.sub_add_cancel (by omega : 2 ≤ k))]
    rw [ite_eq_right he]
    rcases h.meet _ S.property _ T.property (fun h => he (Subtype.ext h)) with hl|hl
    · simp [close,hl]
    have hc : close S.val T.val := by unfold close; omega
    rw [ite_eq_left hc,hl,show k-1=(k-2)+1 by omega]
    ring
  unfold col score subtotal group
  rw [sum_comm]
  simp_rw [h₁]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← mul_sum]
  simp

theorem Tight.monotone (h : Tight G k) (hf : Inside n G)
    (f g : ↥G → Fin R) (he : ∀ x ∈ board n, col f x = col g x) (hle : score g ≤ score f) :
    ∀ S : ↥G, (f S).val ≤ (g S).val := by
  have ha (S : ↥G) :
      score f + (k-2)*subtotal f S + (f S).val =
        score g + (k-2)*subtotal g S + (g S).val := by
    rw [← h.identity,← h.identity]
    exact sum_congr rfl (fun x hx => he x (hf S.property hx))
  intro S
  by_contra! hx
  have hl := ha S
  have hh : subtotal g S ≤ subtotal f S := by
    apply sum_le_sum
    intro T ht
    have h₁ := ha T
    unfold subtotal at h₁
    rw [← h.group_eq S T ht] at h₁
    unfold subtotal at hl
    omega
  have := Nat.mul_le_mul_left (k-2) hh
  omega

end Gram

end
end Conjectures.Erdos272
