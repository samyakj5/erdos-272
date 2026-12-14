module

public import Conjectures.Erdos272.AtollBreak

/-! Only one row can require a longer cut at its starting end. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem ahead (hd : Line P d) (hq : Line Q e) (hsub : Q ⊆ S)
    (hx : x ∈ P) (hx' : x ∈ Q) (hz : z ∈ S \ P) (hz' : z ∈ Q)
    (hs : (S \ P).card ≤ s) (he : e ∣ d) (hl : e < d) :
    z < x+(s:ℤ)*d := by
  by_contra! hn
  have h₁ : 0 < (d:ℤ) := by omega
  have h₂ := hq.pos
  have h₃ : (e:ℤ) ∣ d := Int.natCast_dvd_natCast.mpr he
  have hg : s ≤ ((S \ P).erase z).card := by
    rw [← card_range s]
    apply count_inj (fun i : ℕ => x+(i:ℤ)*d+e)
    · intro i hi
      have ht := mem_range.mp hi
      have hr := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ s by omega) h₁.le
      rw [add_mul,one_mul] at hr
      have hl' : 0 ≤ (i:ℤ)*d := by positivity
      refine mem_erase.mpr ⟨by omega,mem_sdiff.mpr ⟨hsub ((hq.mem_iff hx').mpr ⟨?_,?_,?_⟩),?_⟩⟩
      · have := lo_le hx'; omega
      · have := le_hi hz'; omega
      · rw [show x+(i:ℤ)*d+e-x=(i:ℤ)*d+e by ring]
        exact dvd_add (dvd_mul_of_dvd_right h₃ _) (dvd_refl _)
      intro hj
      have hu := hd.divides hx hj
      rw [show x+(i:ℤ)*d+e-x=(i:ℤ)*d+e by ring] at hu
      have hw := (dvd_add_right (dvd_mul_left (d:ℤ) (i:ℤ))).mp hu
      exact hl.not_ge (Nat.le_of_dvd h₂ (Int.natCast_dvd_natCast.mp hw))
    intro i _ j _ hi'
    have := mul_right_cancel₀ h₁.ne' (add_left_cancel (add_right_cancel hi'))
    omega
  have := card_erase_add_one hz
  omega

def nearHead (d s : ℕ) (z : ℤ) (S : Block) : Prop :=
  lo (core S)-d < z ∧ z < lo (core S)+(s:ℤ)*d

theorem atHead (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (h₁ : lo (core T) ∈ core S) (h₂ : lo (core T)+d ∈ core S)
    (h₃ : lo (core T)+d ∈ core T) :
    refines s d = true ∧ nearHead d s z T := by
  obtain ⟨e,he⟩ := h.good ht hs hne.symm
  have h₀ := lo_mem (h.line ht).ne
  have hx : lo (core T) ∈ T ∩ S := mem_inter.mpr ⟨core_sub T h₀,core_sub S h₁⟩
  have hy : lo (core T)+d ∈ T ∩ S := mem_inter.mpr ⟨core_sub T h₃,core_sub S h₂⟩
  have hu : z ∈ T ∩ S := mem_inter.mpr ⟨(mem_sdiff.mp hz').1,(mem_sdiff.mp hz).1⟩
  have hp := core_longest (h.ne ht)
  obtain ⟨hr,hd,hl⟩ := broken hp (h.line ht) he inter_subset_left h₀ hx hy hz' hu (h.count ht)
  refine ⟨hr,?_,ahead (h.line ht) he inter_subset_left h₀ hx hz' hu (h.count ht) hd hl⟩
  by_contra! hbad
  have hm : lo (core T)-d ∈ T ∩ S := by
    rw [he.mem_iff hx]
    refine ⟨(lo_le hu).trans hbad,le_trans (by omega) (le_hi hx),?_⟩
    simpa using dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd : (e:ℤ) ∣ d)
  have := lo_le (no_left hp (h.line ht) h₀ (mem_inter.mp hm).1)
  have := h.step_pos
  omega

end ShortBound.Atoll

end
end Conjectures.Erdos272
