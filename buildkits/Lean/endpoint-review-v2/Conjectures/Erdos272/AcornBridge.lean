module

public import Conjectures.Erdos272.AcornHigh
public import Conjectures.Erdos272.AcornCell

/-! A small second avoider forces very few crooked rows away from the first point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace WorstPoint
open Dominant ReserveGrid
variable {n : ℕ} {Y B : Block} {F : Family} {c u : ℤ}

theorem Second.small_away (w : Witness F n c B) (r : Second F c u Y)
    (hlt : Y.card < B.card) : (gaps F c).card ≤ (Y.card-1)^2*n := by
  have hg : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have hh := (PairRay.Descent.tiny_charge (by decide : 1 ≤ (1:ℕ))).rest w r hg
    (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hlt
  obtain ⟨a,lim⟩ := w.data
  have he (S : Block) (hs : S ∈ gaps F c) : 1 ≤ clipped 1 S :=
    le_min le_rfl (lim.fringe (by have := w.two;omega) hs)
  have hi := sum_le_sum he
  rw [sum_const,smul_eq_mul,mul_one] at hi
  unfold massSum ShortBound.unit at hh
  rw [mul_left_comm] at hh
  omega

def acornReg (v N p : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let m := N+j
      decide (1000*regularCap m v ≤ p*m^2) && acornReg v N p j

theorem acornReg_sound {v N p j : ℕ} (ht : acornReg v N p j = true)
    (hl : N ≤ n) (hu : n < N+j) :
    1000*regularCap n v ≤ p*n^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [acornReg,Bool.and_eq_true] at ht
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true ht.1
    exact ih ht.2 (by omega)

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

theorem credit690 : acornReg 6 690 1647 50 = true := by decide +kernel

theorem toll690 : PairRay.Descent.toll 739 739 ≤ 21823*690 := by decide +kernel

end WorstPoint
end
end Conjectures.Erdos272

