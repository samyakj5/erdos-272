module

public import Conjectures.Erdos272.LedgeFront

/-! Count all fringe layers while sharing the contact bound for both steps. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {g : ℕ}

def extra (s d : ℕ) := 5*toll d + 2*(s+1)*fine d

theorem Run.off_card (r : Run n k s d G) (hs : S ∈ G) : (off S).card ≤ f S+1 := by
  unfold off tail
  rw [card_sdiff_of_subset (short_sub ..)]
  exact Nat.sub_le_iff_le_add'.mpr (trim_size (r.line hs) _)

theorem joint (h : Run n k s d G) (hl : 3*s+2 ≤ k) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans G z).card ≤ g) :
    G.card^2 ≤ (5*(V.card+toll d) + 2*g)*G.card +
      (2*(V.card+fine d)+3*g)*(∑ S ∈ G, f S) := by
  have h₁ := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht => h.intersects hs ht))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₁
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => arrow d T S)] at h₁
  have help (S) (hs : S ∈ G) :
      2*(∑ T ∈ G, arrow d S T) + (∑ T ∈ G, charge (fringe S) (fringe T) 1) +
        (∑ T ∈ G, glance d S T) ≤ (5*(V.card+toll d) + 2*g) + (2*(V.card+fine d)+3*g)*f S := by
    have ha : ∑ T ∈ G, charge (fringe S) (cut T) 1 ≤ f S*(V.card+fine d) := by
      apply charge_sum (V:=cut) (W:=fun _ => 1)
      intro x _
      simpa using h.at_cut hl hv x
    have hb := (shared_bound (off S) hg 1).trans
      (Nat.mul_le_mul_right _ (h.off_card hs))
    have hc := shared_bound (fringe S) hg 1
    unfold arrow
    rw [sum_add_distrib,sum_add_distrib]
    change _ ≤ f S*(1*g) at hc
    nlinarith only [ha,hb,hc,h.probe hl hv S]
  have he := sum_le_sum help
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at he
  rw [← mul_sum] at he
  nlinarith only [h₁,he]

theorem layer_sum (G : Family) (s d : ℕ) :
    running (fun j => (duo G j d).card) (s+1) +
      (∑ S ∈ duo G s d, f S) = (s+1)*(duo G s d).card := by
  let B := duo G s d
  have h₁ (j : ℕ) (hj : j ∈ range (s+1)) : duo G j d = B.filter fun S => f S ≤ j := by
    have := mem_range.mp hj
    ext S
    simp only [B,duo,mem_union,atStep,near,mem_filter]
    grind
  have h₂ : running (fun j => (duo G j d).card) (s+1) =
      ∑ j ∈ range (s+1), ∑ S ∈ B, if f S ≤ j then (1:ℕ) else 0 := by
    rw [running_eq]
    apply sum_congr rfl
    intro j hj
    rw [h₁ _ hj]
    simp
  rw [h₂,sum_comm,← sum_add_distrib,mul_comm]
  change _ = B.card * (s+1)
  rw [← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro S hS
  have ht : f S ≤ s := by
    rcases mem_union.mp hS with hv|hv <;> exact (mem_filter.mp (mem_filter.mp hv).1).2
  have hh : (range (s+1)).filter (fun j => f S ≤ j) = Ico (f S) (s+1) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [sum_boole,hh,Nat.card_Ico,Nat.cast_id]
  omega

theorem full (h : Run n k s d (duo G s d)) (hl : 3*s+2 ≤ k)
    (hg₀ : 2*extra s d ≤ 11*g)
    (hv : ∀ S ∈ duo G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (duo G s d) z).card ≤ g) :
    8*running (fun j => (duo G j d).card) (s+1) ≤
      (2*s+7)*((2*s+7)*V.card+(3*s+5)*g+extra s d) := by
  let w := running (fun j => (duo G j d).card) (s+1)
  let b := (duo G s d).card
  let q := 2*(V.card+fine d)+3*g
  let C := (2*s+7)*V.card+(3*s+5)*g+extra s d
  have h₁ : b^2 + q*w ≤ C*b := by
    have hd := joint h hl hv hg
    unfold b q w C extra
    nlinarith only [hd,congrArg (fun t => (2*(V.card+fine d)+3*g)*t) (layer_sum G s d)]
  have ht : q ≠ 0 := by
    unfold q; unfold extra toll at hg₀; omega
  have hc : 2*C ≤ (2*s+7)*q := by
    unfold C q
    nlinarith only [hg₀,Nat.zero_le (fine d),Nat.zero_le (s*fine d)]
  have hh : 4*q*w ≤ C^2 := by
    zify at h₁ ⊢
    nlinarith only [h₁,sq_nonneg (2*(b:ℤ)-C)]
  change 8*w ≤ (2*s+7)*C
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
  nlinarith only [hh,Nat.mul_le_mul_right C hc]


end ShortBound.Ledge

end
end Conjectures.Erdos272
