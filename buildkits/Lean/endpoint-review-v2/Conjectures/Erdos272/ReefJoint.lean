module

public import Conjectures.Erdos272.ReefContact

/-! Count all contacts against the ordered core budget. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Reef
open Holes CloseRows Ledge
open scoped Classical
variable {n d e s k t q i j g b N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


set_option maxHeartbeats 1300000

theorem crowded (h : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans G z).card ≤ g)
    (hb₀ : (V.card+toll d)*unit ≤ b) (hp : 0 < b) (hm : 2*b ≤ G.card*unit) :
    (G.card*unit)^2 + 6*b^2 ≤
      (5*b+2*g*unit)*(G.card*unit) + (2*b+3*g*unit)*((∑ S ∈ G, f S)*unit) := by
  obtain ⟨E,he,hlo,hhi,hcut⟩ := select_prefix h hl hv hb₀ hp hm
  have h₁ := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht =>
    split_contact h hs ht hcut))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₁
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => aim E d T S)] at h₁
  have help (S) (hs : S ∈ G) :
      (2*(∑ T ∈ G, aim E d S T) + (∑ T ∈ G, charge (fringe S) (fringe T) 1) +
        (∑ T ∈ G, if S ∈ E then (if T ∈ E then 1 else 0) else glance d S T))*unit+
        (if S ∈ E then 5*b else 0) ≤
        (5*b+2*g*unit) + (2*b+3*g*unit)*f S + (if S ∈ E then E.card*unit else 0) := by
    have ha : ∑ T ∈ G, charge (fringe S) (cut T) 1 ≤ f S*(V.card+fine d) := by
      apply charge_sum (V:=cut) (W:=fun _ => 1)
      intro x _
      simpa using h.at_cut hl hv x
    have hb := (shared_bound (off S) hg 1).trans
      (Nat.mul_le_mul_right _ (h.off_card hs))
    have hc := shared_bound (fringe S) hg 1

    change _ ≤ f S*(1*g) at hc
    have heq : G.filter (· ∈ E) = E := by rw [filter_mem_eq_inter,inter_eq_right.mpr he]
    have hp₀ : (V.card+fine d)*unit ≤ b :=
      (Nat.mul_le_mul_right unit (by unfold toll; omega : V.card+fine d ≤ V.card+toll d)).trans hb₀
    by_cases hh : S ∈ E
    · simp only [aim,ite_eq_left hh,sum_add_distrib,zero_add,sum_boole,heq,Nat.cast_id]
      nlinarith only [Nat.mul_le_mul_right unit ha,Nat.mul_le_mul_right unit hb,
        Nat.mul_le_mul_right unit hc,Nat.mul_le_mul_left (f S) hp₀]
    simp only [aim,ite_eq_right hh,sum_add_distrib,add_zero]
    nlinarith only [Nat.mul_le_mul_right unit ha,Nat.mul_le_mul_right unit hb,
      Nat.mul_le_mul_right unit hc,Nat.mul_le_mul_left (f S) hp₀,
      (Nat.mul_le_mul_right unit (h.probe hl hv S)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left 5 hb₀ : _ ≤ 5*b)]
  have h₂ := sum_le_sum help
  have heq : G.filter (· ∈ E) = E := by rw [filter_mem_eq_inter,inter_eq_right.mpr he]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,
    sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,heq,sum_const,sum_const,
    sum_const,sum_const,← mul_sum,← mul_sum] at h₂
  simp only [smul_eq_mul] at h₂
  have h₃ : (E.card*unit)^2+6*b^2 ≤ 5*b*(E.card*unit) := by
    zify at hhi hlo ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  nlinarith only [Nat.mul_le_mul_right (unit^2) h₁,Nat.mul_le_mul_right unit h₂,h₃]

end ShortBound.Reef
end
end Conjectures.Erdos272
