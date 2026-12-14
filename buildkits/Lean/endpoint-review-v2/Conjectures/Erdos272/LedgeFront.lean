module

public import Conjectures.Erdos272.LedgeHere

/-! Detect intersections of cores by two nearby marked pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem Run.strict (r : Run n k s d G) (hs : S ∈ G) (ht : T ∈ G)
    (hx : x ∈ core S) (hx' : x ∈ core T) (hle : lo (core T) < lo (core S)) :
    supports d (lo (core S)) T ∨ supports d (lo (core S)+d) T := by
  have hp := r.line hs
  have hq := r.line ht
  have h₀ : (d:ℤ) ∣ x-lo (core S) := by
    apply dvd_trans _ (hp.divides (lo_mem hp.ne) hx)
    rcases r.tracks hs with he|he
    · rw [he]
    rw [he,Nat.cast_mul]
    exact dvd_mul_left _ _
  have hw := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ ((core T).card:ℤ)-1 by have := r.size ht; omega)
    (Int.natCast_nonneg (pitch T))
  have hh := hq.width
  have h₁ := hq.divides (lo_mem hq.ne) hx'
  have h₂ := le_hi hx'
  have h₃ := lo_le hx
  simp only [supports,hq.mem_iff (lo_mem hq.ne)]
  rcases r.tracks ht with he|he <;> rcases r.lane with ha|ha <;>
    rw [he,ha] at h₁ hw hh ⊢ <;> rw [ha] at h₀ <;> norm_num at * <;> omega

def probeAt (d : ℕ) (S T : Block) : ℕ :=
  (if supports d (lo (core S)) T then 1 else 0) +
  if supports d (lo (core S)+d) T then 1 else 0

def glance (d : ℕ) (S T : Block) : ℕ :=
  if supports d (lo (core S)+2*d) T then 1 else 0

def arrow (d : ℕ) (S T : Block) :=
  probeAt d S T + charge (fringe S) (cut T) 1 + charge (off S) (fringe T) 1

theorem Run.intersects (r : Run n k s d G) (hs : S ∈ G) (ht : T ∈ G) :
    1 ≤ arrow d S T + arrow d T S + charge (fringe S) (fringe T) 1 + glance d S T := by
  obtain ⟨x,hx,hy⟩ := r.good.hits hs ht (r.ne hs)
  unfold arrow
  by_cases hp : x ∈ core S
  · by_cases hq : x ∈ core T
    · unfold probeAt glance
      rcases lt_trichotomy (lo (core T)) (lo (core S)) with hl|hl|hl
      · rcases r.strict hs ht hp hq hl with h|h <;> rw [ite_eq_left h] <;> omega
      · rw [ite_eq_left (show supports d (lo (core S)+2*d) T from hl ▸ r.front ht)]
        omega
      rcases r.strict ht hs hq hp hl with h|h <;> rw [ite_eq_left h] <;> omega
    have hy' : x ∈ fringe T := mem_sdiff.mpr ⟨hy,hq⟩
    by_cases hr : x ∈ cut S
    · have := charge_hit hy' hr 1
      omega
    have := charge_hit (show x ∈ off S from mem_sdiff.mpr ⟨hp,hr⟩) hy' 1
    omega
  have hx' : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hp⟩
  by_cases hq : x ∈ core T
  · by_cases hr : x ∈ cut T
    · have := charge_hit hx' hr 1
      omega
    have := charge_hit (show x ∈ off T from mem_sdiff.mpr ⟨hq,hr⟩) hx' 1
    omega
  have := charge_hit hx' (show x ∈ fringe T from mem_sdiff.mpr ⟨hy,hq⟩) 1
  omega

theorem Run.probe (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S) (S : Block) :
    2*(∑ T ∈ G, probeAt d S T) + (∑ T ∈ G, glance d S T) ≤ 5*(V.card+toll d) := by
  simp only [probeAt,glance,sum_add_distrib,sum_boole,Nat.cast_id]
  have h₁ := r.at_support hl hv (lo (core S))
  have h₂ := r.at_support hl hv (lo (core S)+d)
  have h₃ := r.at_support hl hv (lo (core S)+2*d)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add h₁ h₂)) h₃).trans
    (by omega)

end ShortBound.Ledge

end
end Conjectures.Erdos272
