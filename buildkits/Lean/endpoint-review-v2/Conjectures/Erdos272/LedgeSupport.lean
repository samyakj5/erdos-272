module

public import Conjectures.Erdos272.AtollCost

/-! Share the same short-contact budget between core steps d and 2d. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def Lane (d : ℕ) := d = 1 ∨ d = 3

def duo (G : Family) (s d : ℕ) :=
  atStep G s d ∪ atStep G s (2*d)

def pitch (S : Block) := step (core S)
def cut (S : Block) := short (pitch S) S
def off (S : Block) := tail (pitch S) S

def supports (d : ℕ) (x : ℤ) (S : Block) : Prop :=
  x ∈ core S ∧ x-2*d ∈ core S

structure Run (n k s d : ℕ) (G : Family) : Prop where
  lane : Lane d
  good : Good G
  ne : ∀ ⦃S⦄, S ∈ G → S.Nonempty
  line : ∀ ⦃S⦄, S ∈ G → Line (core S) (pitch S)
  tracks : ∀ ⦃S⦄, S ∈ G → pitch S = d ∨ pitch S = 2*d
  size : ∀ ⦃S⦄, S ∈ G → 4 ≤ (core S).card
  big : ∀ ⦃S⦄, S ∈ G → k ≤ S.card
  inside : Inside n G
  low : ∀ ⦃S⦄, S ∈ G → 1 ≤ f S
  high : ∀ ⦃S⦄, S ∈ G → f S ≤ s
  width : ∀ ⦃S⦄, S ∈ G → length k s ≤ (cut S).card

theorem Run.pos (r : Run n k s d G) : 0 < d := by
  rcases r.lane with he|he <;> omega

theorem Run.batch (r : Run n k s d G) (hi : 3*s+2 ≤ k) (hd : 0 < e)
    (hsub : F ⊆ G) (htrack : ∀ S ∈ F, pitch S=e) : Batch n k s e (board n) F := by
  refine ⟨r.good.sub hsub,r.inside.sub hsub,hi,hd,?_,?_,fun _ hs => r.high (hsub hs),
    fun _ hs => r.low (hsub hs),fun _ hs => sdiff_subset.trans (r.inside (hsub hs))⟩
  · exact fun _ hs => r.big (hsub hs)
  intro S hs
  rw [← htrack S hs]
  exact r.line (hsub hs)

theorem Run.back (r : Run n k s d G) (hs : S ∈ G) (hx : x ∈ cut S) :
    supports d x S := by
  refine ⟨short_sub _ _ hx,?_⟩
  have he := r.line hs
  have hh := r.low hs
  rcases r.tracks hs with h|h
  · have hv := trim_start he (shrink hx (by omega : 2 ≤ f S+1))
    simpa only [h,Nat.cast_ofNat] using hv
  have hv := trim_start he (shrink hx (by omega : 1 ≤ f S+1))
  simpa only [h,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_mul] using hv

theorem Run.front (r : Run n k s d G) (hs : S ∈ G) :
    supports d (lo (core S)+2*d) S := by
  have ha := r.line hs
  have hh := ha.width
  have hl := r.size hs
  have hd := r.pos
  have hp : (d:ℤ) ≤ pitch S := by have := r.tracks hs; omega
  have hw := mul_le_mul_of_nonneg_right
    (show (2:ℤ) ≤ ((core S).card:ℤ)-1 by omega) (Int.natCast_nonneg (pitch S))
  have ht := lo_mem ha.ne
  refine ⟨(ha.mem_iff ht).mpr ⟨by omega,by omega,?_⟩,by simpa using ht⟩
  rw [add_sub_cancel_left]
  rcases r.tracks hs with he|he
  · exact he.symm ▸ dvd_mul_left _ _
  rw [he,Nat.cast_mul,Nat.cast_ofNat]

theorem Run.gap (r : Run n k s d G) (hs : S ∈ G) (hx : supports d x S) (hw : x-d ∈ S) :
    x-d ∈ fringe S ∨ pitch S = d := by
  rcases r.tracks hs with he|he
  · exact .inr he
  refine .inl (mem_sdiff.mpr ⟨hw,fun hu => ?_⟩)
  have hd : pitch S ∣ d := Int.natCast_dvd_natCast.mp (by
    simpa using (r.line hs).divides hu hx.1)
  have := Nat.le_of_dvd r.pos hd
  have := r.pos
  omega


theorem midway {P : Block} (h : Line P d) (hx : x ∈ P) (hx' : x-2*d ∈ P) :
    x-d ∈ P := by
  rw [h.mem_iff hx]
  have := lo_le hx'
  have := le_hi hx
  refine ⟨by omega,by omega,?_⟩
  simp

theorem intermediate {P : Block} (h : Line P e) (hx : x ∈ P) (hx' : x-2*d ∈ P)
    (hj : e ∣ j) (hj' : j ≤ 2*d) : x-j ∈ P := by
  rw [h.mem_iff hx]
  have := lo_le hx'
  have := le_hi hx
  refine ⟨by omega,by omega,?_⟩
  simpa using dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hj)

theorem Run.two_not (r : Run n k s d G) (hs : S ∈ G) (hx : supports d x S) (hd : d=3) :
    x-2 ∉ core S := by
  intro hh
  have : pitch S ∣ 2 := Int.natCast_dvd_natCast.mp (by
    simpa using (r.line hs).divides hh hx.1)
  have := Nat.le_of_dvd (by decide : 0 < 2) this
  have := r.tracks hs
  omega

theorem Run.conflict (r : Run n k s d G) (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T)
    (hx : supports d x S) (hx' : supports d x T)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T) :
    (pitch S=2*d ∧ pitch T=2*d ∧ x-d ∈ fringe S ∧ x-d ∈ fringe T) ∨
    (d=3 ∧ x-2 ∈ fringe S ∧ x-2 ∈ fringe T) := by
  obtain ⟨e,he⟩ := r.good hs ht hne
  have h₀ : x ∈ S ∩ T := mem_inter.mpr ⟨core_sub _ hx.1,core_sub _ hx'.1⟩
  have h₁ : x-2*d ∈ S ∩ T := mem_inter.mpr ⟨core_sub _ hx.2,core_sub _ hx'.2⟩
  have h₂ : z ∈ S ∩ T := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hz').1⟩
  have h₃ : e ∣ 2*d := Int.natCast_dvd_natCast.mp (by simpa using he.divides h₁ h₀)
  have hn : pitch S ≠ e := by
    intro h
    have hc : Line (core S) e := h ▸ r.line hs
    exact (mem_sdiff.mp hz).2
      ((core_longest (r.ne hs)).no_extend hc he inter_subset_left hx.1 h₀ h₂)
  have hn' : pitch T ≠ e := by
    intro h
    have hc : Line (core T) e := h ▸ r.line ht
    exact (mem_sdiff.mp hz').2
      ((core_longest (r.ne ht)).no_extend hc he inter_subset_right hx'.1 h₀ h₂)
  have hp := r.pos
  have hs' := r.tracks hs
  have ht' := r.tracks ht
  have hv : e ≠ 2*d := by
    intro h
    have hc : Line (core S) d := (show pitch S=d by omega) ▸ r.line hs
    have hc' : Line (core T) d := (show pitch T=d by omega) ▸ r.line ht
    have hm : x-d ∈ S ∩ T := mem_inter.mpr
      ⟨core_sub _ (midway hc hx.1 hx.2),core_sub _ (midway hc' hx'.1 hx'.2)⟩
    have : e ∣ d := Int.natCast_dvd_natCast.mp (by simpa using he.divides hm h₀)
    have := Nat.le_of_dvd hp this
    omega
  by_cases h : e=d
  · have hm := mem_inter.mp (intermediate he h₀ h₁ (dvd_of_eq h) (by omega))
    exact .inl ⟨by omega,by omega,(r.gap hs hx hm.1).resolve_right (by omega),
      (r.gap ht hx' hm.2).resolve_right (by omega)⟩
  have hi := Nat.le_of_dvd (by omega : 0 < 2*d) h₃
  have hlo := he.pos
  have hy : d=3 ∧ e ∣ 2 := by
    rcases r.lane with hd|hd
    · omega
    have : e ≤ 5 := by omega
    subst d
    have h4 : e ≠ 4 := by rintro rfl; norm_num at h₃
    have h5 : e ≠ 5 := by rintro rfl; norm_num at h₃
    rcases (show e=1 ∨ e=2 by omega) with h|h <;> rw [h] <;> decide
  have hm := mem_inter.mp (intermediate he h₀ h₁ hy.2 (by omega))
  norm_num only [Nat.cast_ofNat] at hm
  exact .inr ⟨hy.1,mem_sdiff.mpr ⟨hm.1,r.two_not hs hx hy.1⟩,
    mem_sdiff.mpr ⟨hm.2,r.two_not ht hx' hy.1⟩⟩

end ShortBound.Ledge

end
end Conjectures.Erdos272
