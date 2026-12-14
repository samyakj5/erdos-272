module

public import Conjectures.Erdos272.Dawn

/-! Use the actual fringe sizes when paying simultaneously for all near layers. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Rise
open Holes CloseRows
open scoped Classical
variable {n k d s t g N M H Δ lo hi u : ℕ} {x a : ℤ} {A F G : Family} {S T Z V : Block}

open Pine (factor units arrow intersects glance shortCard probe_total)

theorem joint (h : Batch n k s d Z G) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans G z).card ≤ g) :
    G.card^2 ≤ (Pine.factor k s*V.card + 2*g)*G.card +
      (2*V.card+3*g)*(∑ S ∈ G, f S) := by
  have h₁ := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht => intersects h hs ht))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₁
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => arrow k s d T S)] at h₁
  have help (S) (hs : S ∈ G) :
      2*(∑ T ∈ G, arrow k s d S T) + (∑ T ∈ G, charge (fringe S) (fringe T) 1) +
        (∑ T ∈ G, glance k s d S T) ≤ (Pine.factor k s*V.card + 2*g) + (2*V.card+3*g)*f S := by
    have ha : ∑ T ∈ G, charge (fringe S) (short d T) 1 ≤ f S*V.card := by
      apply charge_sum (V:=short d) (W:=fun _ => 1)
      intro x _
      simpa using shortCard h hv x
    have hb := (shared_bound (tail d S) hg 1).trans
      (Nat.mul_le_mul_right _ (h.tail_card hs))
    have hc := shared_bound (fringe S) hg 1
    unfold arrow
    rw [sum_add_distrib,sum_add_distrib]
    change _ ≤ f S*(1*g) at hc
    nlinarith only [ha,hb,hc,probe_total h hv S]
  have he := sum_le_sum help
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at he
  rw [← mul_sum] at he
  nlinarith only [h₁,he]

theorem layer_sum (G : Family) (s d : ℕ) :
    running (fun j => (atStep G j d).card) (s+1) +
      (∑ S ∈ atStep G s d, f S) = (s+1)*(atStep G s d).card := by
  let B := atStep G s d
  have h₁ (j : ℕ) (hj : j ∈ range (s+1)) : atStep G j d = B.filter fun S => f S ≤ j := by
    have := mem_range.mp hj
    ext S
    simp only [B,atStep,near,mem_filter]
    constructor
    · rintro ⟨⟨h,h'⟩,ht⟩
      exact ⟨⟨⟨h,by omega⟩,ht⟩,h'⟩
    exact fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩
  have h₂ : running (fun j => (atStep G j d).card) (s+1) =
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
  have ht : f S ≤ s := (mem_filter.mp (mem_filter.mp hS).1).2
  have hh : (range (s+1)).filter (fun j => f S ≤ j) = Ico (f S) (s+1) := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [sum_boole,hh,Nat.card_Ico,Nat.cast_id]
  omega

theorem full (h : Batch n k s d Z (atStep G s d))
    (hv : ∀ S ∈ atStep G s d, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g) :
    8*running (fun j => (atStep G j d).card) (s+1) ≤
      (units k s+2)*((units k s+2)*V.card+(3*s+5)*g) := by
  let w := running (fun j => (atStep G j d).card) (s+1)
  let b := (atStep G s d).card
  let q := 2*V.card+3*g
  let C := (units k s+2)*V.card+(3*s+5)*g
  have h₁ : b^2 + q*w ≤ C*b := by
    have hd := joint h hv hg
    unfold b q w C units
    nlinarith only [hd,congrArg (fun t => (2*V.card+3*g)*t) (layer_sum G s d)]
  by_cases ht : q=0
  · have hh : V.card = 0 ∧ g = 0 := by unfold q at ht; omega
    have hC : C=0 := by simp [C,hh]
    have hb : (atStep G s d).card = 0 := by
      change b=0
      rw [hC] at h₁
      nlinarith only [h₁]
    have := layer_sum G s d
    rw [hb] at this
    omega
  have hc : 2*C ≤ (units k s+2)*q := by
    unfold C q units Pine.factor
    split <;> nlinarith only [Nat.zero_le g]
  have hh : 4*q*w ≤ C^2 := by
    zify at h₁ ⊢
    nlinarith only [h₁,sq_nonneg (2*(b:ℤ)-C)]
  change 8*w ≤ (units k s+2)*C
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ht)
  nlinarith only [hh,Nat.mul_le_mul_right C hc]

end ShortBound.Rise
end
end Conjectures.Erdos272
