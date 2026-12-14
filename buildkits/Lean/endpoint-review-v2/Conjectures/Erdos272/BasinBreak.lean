module

public import Conjectures.Erdos272.Spur

/-! A shared adjacent pair forces a small divisor and localizes every extra point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def refines (s d : ℕ) : Bool :=
  (List.range s).any fun j => decide (d % (j+2) = 0)

theorem gap_size (hp : Line P d) (hq : Line Q e) (hsub : Q ⊆ S)
    (hx : x ∈ P) (hx' : x ∈ Q) (hy : x + d ∈ Q)
    (he : d = e * q) (hq₀ : 2 ≤ q) :
    q-1 ≤ (S \ P).card := by
  have h₁ : (d : ℤ) = (q:ℤ)*e := by exact_mod_cast he.trans (mul_comm ..)
  have h₂ := hq.pos
  rw [← card_range (q-1)]
  apply count_inj (fun i : ℕ => x+((i:ℤ)+1)*e)
  · intro i hi
    have ht := mem_range.mp hi
    have hr := mul_lt_mul_of_pos_right (show (i:ℤ)+1 < q by omega) (show 0 < (e:ℤ) by omega)
    have hl : 0 < ((i:ℤ)+1)*e := by positivity
    refine mem_sdiff.mpr ⟨hsub ((hq.mem_iff hx').mpr ⟨?_,?_,?_⟩),?_⟩
    · have := lo_le hx'; omega
    · have := le_hi hy; omega
    · exact ⟨(i:ℤ)+1,by ring⟩
    intro hj
    have := hp.sep hx hj (by omega)
    omega
  intro i _ j _ hi'
  have := mul_right_cancel₀ (show (e:ℤ) ≠ 0 by omega) (add_left_cancel hi')
  omega

theorem no_left (hp : Longest S P) (hd : Line P d)
    (hx : x ∈ P) (hy : x-d ∈ S) : x-d ∈ P := by
  let R := seqAP (x-d) d 2
  have hr : R ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hw
    interval_cases i
    · simpa using hy
    · simpa using hp.sub hx
  have hu : x ∈ R := mem_seqAP.mpr ⟨1,by decide,by ring⟩
  exact hp.no_extend hd (seqAP_line _ hd.pos (by decide : 0 < 2)) hr hx hu
    (mem_seqAP.mpr ⟨0,by decide,by ring⟩)

theorem broken (hp : Longest S P) (hd : Line P d) (hq : Line Q e)
    (hsub : Q ⊆ S) (hx : x ∈ P) (hx' : x ∈ Q) (hy : x+d ∈ Q)
    (hz : z ∈ S \ P) (hz' : z ∈ Q) (hs : (S \ P).card ≤ s) :
    refines s d = true ∧ e ∣ d ∧ e < d := by
  have he : e ∣ d := Int.natCast_dvd_natCast.mp (by simpa using hq.divides hx' hy)
  have hl : e < d := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd hd.pos he) with eq|lt
    · subst e
      exact ((mem_sdiff.mp hz).2 (hp.no_extend hd hq hsub hx hx' hz')).elim
    exact lt
  refine ⟨?_,he,hl⟩
  obtain ⟨q,hq'⟩ := he
  have hq₀ : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  have hq₁ := (gap_size hd hq hsub hx hx' hy hq' hq₀).trans hs
  unfold refines
  rw [List.any_eq_true]
  refine ⟨q-2,List.mem_range.mpr (by omega),decide_eq_true ?_⟩
  rw [Nat.sub_add_cancel hq₀]
  exact Nat.mod_eq_zero_of_dvd ⟨e,hq'.trans (mul_comm ..)⟩

end ShortBound.Basin

end
end Conjectures.Erdos272
