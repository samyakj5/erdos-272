module

public import Conjectures.Erdos272.DescentGram

/-! Encoding many weights in their board sums gives the incidence rank bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Gram
open scoped Classical
variable {n k R : ℕ} {G : Family}

theorem Tight.equal (h : Tight G k) (hf : Inside n G)
    (f g : ↥G → Fin R) (he : ∀ x ∈ board n, col f x = col g x) (hle : score g ≤ score f) :
    f = g := by
  have ha := h.monotone hf f g he hle
  funext S
  apply Fin.ext
  apply Nat.le_antisymm (ha S)
  by_contra! ht
  exact hle.not_gt (sum_lt_sum (fun T _ => ha T) ⟨S,mem_univ S,ht⟩)

theorem Tight.rank (h : Tight G k) (hf : Inside n G) : G.card ≤ n := by
  let r := (G.card+1)^n+1
  have hr : 0 < r := Nat.succ_pos _
  have lim (f : ↥G → Fin r) (x : ℤ) : col f x < (G.card+1)*r := by
    have ht (S : ↥G) (_ : S ∈ univ) :
        (if x ∈ S.val then (f S).val else 0) ≤ r := by split <;> [exact (f S).isLt.le; omega]
    have hu := sum_le_sum ht
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at hu
    unfold col
    rw [add_mul,one_mul]
    omega
  let enc (f : ↥G → Fin r) : ↥(board n) → Fin ((G.card+1)*r) := fun x =>
    ⟨col f x.val,lim f x.val⟩
  have hinj : Function.Injective enc := by
    intro f g he
    have hh (x : ℤ) (hx : x ∈ board n) : col f x = col g x :=
      congrArg Fin.val (congrFun he ⟨x,hx⟩)
    rcases le_total (score g) (score f) with hl|hl
    · exact h.equal hf f g hh hl
    exact (h.equal hf g f (fun x hx => (hh x hx).symm) hl).symm
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_fin,card_board,mul_pow] at hc
  by_contra! ht
  have hp := (Nat.pow_le_pow_right hr (show n+1 ≤ G.card from ht)).trans hc
  rw [pow_succ,mul_comm (r^n)] at hp
  have := Nat.le_of_mul_le_mul_right hp (Nat.pow_pos hr)
  unfold r at this
  omega

end Gram

end
end Conjectures.Erdos272
