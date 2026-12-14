module

public import Conjectures.Erdos272.SeasonForceCheck

/-! Branch on the size of the exterior or the interval deficit. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open scoped Classical
namespace ShortBound.SeasonForceCheck
open Holes
open Mid (Policy)
open HitCheck (room reserveRoot ceiling)
variable {n q h k H t Δ low r α β mid : ℕ} {G A : Family} {a : ℤ} {b : Policy} {lift : Bool}

def ChainAt (lift : Bool) (b : Policy) (k H Δ α β : ℕ) :=
  ∀ {n h q A G a}, Inputs lift b n h q A G a → k ≤ h → h ≤ H → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 →
      ∃ low, 4*G.card*unit ≤ 4*room b H low*n^2 + q*unit ∧ 4*low*n^2 ≤ deficit n A*unit

theorem ChainAt.cons (he : entry lift b k H Δ low t r α β = true)
    (next : ChainAt lift b k H low α β) : ChainAt lift b k H Δ α β := by
  intro n h q A G a l hk hh hb hu
  by_cases h₀ : 4*low*n^2 ≤ deficit n A*unit
  · exact ⟨low,one hb l hu hk hh he,h₀⟩
  exact next l hk hh hb (le_of_not_ge h₀)

theorem ChainAt.endAt (he : entry lift b k H Δ 0 t r α β = true) :
    ChainAt lift b k H Δ α β := by
  intro n h q A G a l hk hh hb hu
  exact ⟨0,one hb l hu hk hh he,by simp⟩

theorem ChainAt.close (he : min β (Maple.exteriorCost Δ) < α) :
    ChainAt lift b k H Δ α β := by
  intro n h q A G a l hk hh hb hu
  have hne := l.start.trans l.boardLo
  have hi := Maple.outer l.atlas hu
  have hx : α*n ≤ min β (Maple.exteriorCost Δ)*n := by
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact hb.low.trans (le_min hb.high hi)
  exact ((Nat.mul_lt_mul_of_pos_right he (by omega : 0 < n)).not_ge hx).elim

theorem ChainAt.split (left : ChainAt lift b k H Δ α mid) (right : ChainAt lift b k H Δ mid β) :
    ChainAt lift b k H Δ α β := by
  intro n h q A G a l hk hh hb hu
  by_cases he : (exterior n A).card*unit ≤ mid*n
  · exact left l hk hh ⟨hb.low,he⟩ hu
  exact right l hk hh ⟨le_of_not_ge he,hb.high⟩ hu

def Covers (lift : Bool) (b : Policy) (k H : ℕ) := ChainAt lift b k H 254000 0 unit

theorem finish (l : Inputs lift b n h q A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers lift b k H)
    (ho : b.lone = false) :
    4*G.card*unit ≤ 4*b.cap*n^2 + deficit n A*unit+q*unit := by
  obtain ⟨k,H,hk,hH,hr⟩ := ht
  have hb : Pine.Band n A 0 unit := by
    refine ⟨by simp,?_⟩
    have he : (exterior n A).card ≤ n := by have := l.atlas.cut; omega
    exact (Nat.mul_le_mul_right _ he).trans_eq (mul_comm ..)
  obtain ⟨j,hj,hj'⟩ := hr l hk hH hb (ceiling (l.start.trans l.boardLo) A)
  simp only [room,reserveRoot,ho,Bool.false_eq_true,ite_false,Nat.sub_zero] at hj
  nlinarith only [hj,hj']

end ShortBound.SeasonForceCheck

end
end Conjectures.Erdos272
