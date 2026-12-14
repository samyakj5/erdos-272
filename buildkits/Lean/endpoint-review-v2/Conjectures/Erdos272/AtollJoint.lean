module

public import Conjectures.Erdos272.AtollSteps

/-! Pay for all earlier fringe layers when counting contacts between columns. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {b g j : ℕ}

theorem contacts (h : Batch n k s d Z G)
    (hg : ∀ z, (fans G z).card ≤ g) (hc : ∀ x, (column G d x).card ≤ b)
    (hv : ∀ S ∈ G, (fringe S \ V).card + j ≤ f S)
    (hno : ∀ S ∈ G, ∀ y ∈ core S, y ∉ V) :
    G.card^2 + 2*j*b*G.card ≤ G.card*b + (2*b+g)*(∑ S ∈ G, f S) := by
  let contact := fun S T : Block => charge (fringe S \ V) (core T) 1
  let same := fun S T : Block => if T ∈ column G d (lo (core S)) then 1 else 0
  let common := fun S T : Block => charge (fringe S) (fringe T) 1
  have hb (S : Block) (hs : S ∈ G) (T : Block) (ht : T ∈ G) :
      1 ≤ same S T + contact S T + contact T S + common S T := by
    obtain ⟨y,hy,hy'⟩ := h.good.hits hs ht (h.ne hs)
    by_cases ha : y ∈ core S
    · by_cases hr : y ∈ core T
      · have hu : S ∈ column G d (lo (core S)) := mem_column.mpr ⟨hs,by simp⟩
        have hv := h.core_inter ht hu hr ha
        simp only [same,ite_eq_left hv]
        omega
      have hu : 1 ≤ contact T S := charge_hit (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hy',hr⟩,hno S hs y ha⟩) ha 1
      omega
    have hu : y ∈ fringe S := mem_sdiff.mpr ⟨hy,ha⟩
    by_cases hr : y ∈ core T
    · have : 1 ≤ contact S T := charge_hit (mem_sdiff.mpr ⟨hu,hno T ht y hr⟩) hr 1
      omega
    have : 1 ≤ common S T := charge_hit hu (mem_sdiff.mpr ⟨hy',hr⟩) 1
    omega
  have h₁ (S : Block) (_ : S ∈ G) : ∑ T ∈ G, same S T ≤ b := by
    simpa [same,inter_eq_right.mpr (column_sub G d (lo (core S)))] using hc (lo (core S))
  have h₂ (S : Block) (hs : S ∈ G) : (∑ T ∈ G, contact S T)+j*b ≤ f S*b := by
    apply le_trans _ (Nat.mul_le_mul_right b (hv S hs))
    rw [add_mul]
    apply Nat.add_le_add_right
    apply charge_sum (V:=core) (W:=fun _ => 1)
    intro y _
    simpa only [sum_const,smul_eq_mul,mul_one] using
      (card_le_card (show here G core y ⊆ column G d y from
        fun _ hT => h.entry (mem_filter.mp hT).1 (mem_filter.mp hT).2)).trans (hc _)
  have h₃ (S : Block) (_ : S ∈ G) : ∑ T ∈ G, common S T ≤ f S*g := by
    simpa only [one_mul,common,f] using shared_bound (fringe S) hg 1
  have ht := sum_le_sum (s:=G) (fun S hs => sum_le_sum (hb S hs))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at ht
  rw [sum_comm (f:=fun S T => contact T S)] at ht
  have hs := sum_le_sum h₁
  have hh := sum_le_sum h₂
  have hu := sum_le_sum h₃
  rw [sum_const,smul_eq_mul] at hs
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul] at hh
  rw [← sum_mul] at hu
  nlinarith only [ht,hs,hh,hu]

theorem complete {m w v : ℕ} (hv : v = 2*s+3 ∨ v = 2*s+1)
    (hw : m^2+(2*b+g)*w ≤ (v*b+(s+1)*g)*m)
    (hz : m=0 → w=0) :
    8*w ≤ v^2*b+2*(s+1)^2*g := by
  by_cases hm : 2*b+g=0
  · have hg : b=0 ∧ g=0 := by omega
    rw [hg.1,hg.2] at hw
    simp at hw
    simp [hz hw]
  have he : 4*(2*b+g)*w ≤ (v*b+(s+1)*g)^2 := by
    zify at hw ⊢
    nlinarith only [hw,sq_nonneg (2*(m:ℤ)-(v*b+(s+1)*g))]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
  rcases hv with rfl|rfl <;> nlinarith only [he,Nat.zero_le (b*g)]

theorem simultaneous (h : Batch n k s d Z (atStep G s d))
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hc : ∀ x, (column (atStep G s d) d x).card ≤ b)
    (hv : ∀ S ∈ atStep G s d, (fringe S \ V).card + j ≤ f S)
    (hno : ∀ S ∈ atStep G s d, ∀ y ∈ core S, y ∉ V) (hj : j ≤ 1) :
    8*running (fun i => (atStep G i d).card) (s+1) ≤
      (2*s+3-2*j)^2*b + 2*(s+1)^2*g := by
  have ht := contacts h hg hc hv hno
  have hh := Rise.layer_sum G s d
  refine complete (m:=(atStep G s d).card) (by omega) ?_ ?_
  · have he : 2*s+3-2*j+2*j=2*s+3 := by omega
    nlinarith only [ht,congrArg (fun i => (2*b+g)*i) hh,
      congrArg (fun i => i*b*(atStep G s d).card) he]
  intro hz
  rw [hz,mul_zero] at hh
  omega

end ShortBound.Atoll

end
end Conjectures.Erdos272
