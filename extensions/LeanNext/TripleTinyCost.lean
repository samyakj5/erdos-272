module

public import LeanNext.TripleTinyIntervals
public import LeanNext.TripleTinyStepCross
public import LeanNext.TripleTinyStepExtra

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal. Retain the total
deficit through the first six steps. A pair of gap two excludes the
two-point row at step two. A pair of gap prime to five cannot cover
an inner row of step five. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyCost
open Finset WorstPoint
open TripleTinyRates (single2 double2 single5 double5 credit credits)
open TripleTinyNumbers (request)
open TripleTinyIntervals (gap)
open TripleReserve (Combined deficit loss)
open TripleTolls (Record)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W S : Block} {c : ℤ} {n j : ℕ}
variable {P K : Pool} {e f : ℤ × ℤ}

theorem six (n : ℕ) (F : Family) :
    deficit n F 6 =
      TripleEnd.stepCost (n-1) 1 - (ordinary F).card + loss n F 2 + loss n F 3 +
      loss n F 4 + loss n F 5 + loss n F 6 := by
  have add (k : ℕ) : deficit n F (k+1) = deficit n F k + loss n F (k+1) := by
    rw [deficit,deficit,sum_Icc_succ_top (by omega)]
  rw [add 5,add 4,add 3,TripleCases.three]

private theorem bound_length (he : TripleContacts.mark (TripleInner.core n) e) :
    TripleTinyIntervals.gap e ∈ Icc 1 (n-25) := by
  have x := mem_Icc.mp he.1
  have y := mem_Icc.mp he.2.1
  have ne := he.2.2
  unfold TripleTinyIntervals.gap
  exact mem_Icc.mpr (by omega)

private theorem visit (hs : S ∈ longProgressions F 3 5)
    (x : e.1 ∈ S) (y : e.2 ∈ S) : 5 ∣ TripleTinyIntervals.gap e := by
  have line := byStep_line (F := F) Subset.rfl (mem_filter.mp hs).1
  exact Int.natCast_dvd.mp (line.divides x y)

private theorem single_step (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (he : TripleContacts.mark (TripleInner.core n) e)
    (fixed : ∀ S ∈ regular F, S ⊆ TripleInner.core n → e.1 ∈ S ∧ e.2 ∈ S) :
    single2 n (TripleTinyIntervals.gap e) ≤ loss n F 2 ∧ single5 (TripleTinyIntervals.gap e) ≤ loss n F 5 := by
  obtain ⟨hx,hy,ne⟩ := he
  constructor
  · unfold single2 loss TripleTinyIntervals.gap
    split
    next h =>
      rw [h]
      have := TripleTinyStep.edge w hn hu hx hy h fixed
      omega
    have := TripleTinyStep.one w hn (d := 2) (by decide) hx hy ne fixed
    omega
  unfold single5
  split
  · exact Nat.zero_le _
  next h =>
    have bound := TripleTinyStep.five w hn hu (by
      intro S hs sub
      have both := fixed S (mem_byStep.mp (mem_filter.mp hs).1).1 sub
      exact h (visit (e := e) hs both.1 both.2))
    unfold loss
    omega

private theorem double_step (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (fixed : ∀ S ∈ regular F, S ⊆ TripleInner.core n → TripleSteps.hits {e,f} S) :
    double2 n (TripleTinyIntervals.gap e) (TripleTinyIntervals.gap f) ≤ loss n F 2 ∧ double5 (TripleTinyIntervals.gap e) (TripleTinyIntervals.gap f) ≤ loss n F 5 := by
  constructor
  · unfold double2 loss TripleTinyIntervals.gap
    split
    next parts =>
      rcases parts with ⟨a,b⟩|⟨a,b⟩
      · have := TripleTinyStep.cross (e := e) (f := f) w hn hu a b fixed
        omega
      have swap : ({f,e} : Pool) = {e,f} := by ext p; simp [or_comm]
      have := TripleTinyStep.cross (e := f) (f := e) w hn hu b a (by rw [swap]; exact fixed)
      omega
    have := TripleTinyStep.two w hn (d := 2) (by decide) fixed
    omega
  unfold double5
  split
  · exact Nat.zero_le _
  next h =>
    have bound := TripleTinyStep.five w hn hu (by
      intro S hs sub
      obtain ⟨p,hp,x,y,_⟩ := fixed S (mem_byStep.mp (mem_filter.mp hs).1).1 sub
      rw [mem_insert,mem_singleton] at hp
      rcases hp with hp|hp
      · subst p
        exact h (.inl (visit (e := e) hs x y))
      subst p
      exact h (.inr (visit (e := f) hs x y)))
    unfold loss
    omega

set_option maxHeartbeats 1600000 in
theorem one (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (rows : Record F n P {e}) : Combined n F 6 (request n (TripleTinyRates.credit (TripleTinyIntervals.gap e))) := by
  have he := rows.points e (mem_singleton_self e)
  have length := bound_length he
  have pay := ((TripleTinyRates.book hn hu) _ length).1
  have limit := TripleTinyNumbers.small n (TripleTinyRates.credit (TripleTinyIntervals.gap e))
  obtain ⟨hx,hy,ne⟩ := he
  have fixed (S : Block) (hs : S ∈ regular F) (sub : S ⊆ TripleInner.core n) :
      e.1 ∈ S ∧ e.2 ∈ S := by
    obtain ⟨p,hp,x,y,_⟩ := rows.inner S hs sub
    rw [mem_singleton] at hp
    subst p
    exact ⟨x,y⟩
  have holes := TripleTinyWindow.one w hn hu hx hy ne
    (fun S hs => fixed S (mem_byStep.mp hs).1)
  obtain ⟨h2,h5⟩ := single_step (e := e) w hn hu ⟨hx,hy,ne⟩ fixed
  have h3 := TripleTinyStep.one w hn (d := 3) (by decide) hx hy ne fixed
  have h4 := TripleTinyStep.one w hn (d := 4) (by decide) hx hy ne fixed
  have h6 := TripleTinyStep.one w hn (d := 6) (by decide) hx hy ne fixed
  have cost := rows.cost
  rw [card_singleton,one_mul,TripleCases.gain] at cost
  rw [Combined,six]
  unfold TripleCases.primary at pay
  unfold TripleTinyIntervals.gap at pay limit h2 h5 ⊢
  unfold loss at h2 h5 ⊢
  omega

set_option maxHeartbeats 1600000 in
theorem two (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (rows : Record F n P {e,f}) (count : ({e,f} : Pool).card = 2) :
    Combined n F 6 (request n (TripleTinyRates.credits (TripleTinyIntervals.gap e) (TripleTinyIntervals.gap f))) := by
  have len := bound_length (rows.points e (by simp))
  have wid := bound_length (rows.points f (by simp))
  have pay := ((TripleTinyRates.book hn hu) _ len).2 _ wid
  have limit := TripleTinyNumbers.small n (TripleTinyRates.credits (TripleTinyIntervals.gap e) (TripleTinyIntervals.gap f))
  have holes := TripleTinyIntervals.pay w hn hu rows.inner
  obtain ⟨h2,h5⟩ := double_step w hn hu rows.inner
  have h3 := TripleTinyStep.two w hn (d := 3) (by decide) rows.inner
  have h4 := TripleTinyStep.two w hn (d := 4) (by decide) rows.inner
  have h6 := TripleTinyStep.two w hn (d := 6) (by decide) rows.inner
  have cost := rows.cost
  rw [count,TripleCases.gain] at cost
  rw [Combined,six]
  unfold TripleTinyIntervals.gap at pay holes limit h2 h5 ⊢
  unfold loss at h2 h5 ⊢
  omega

theorem other (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (rows : Record F n P K) (off : K.card = 0 ∨ 3 ≤ K.card) :
    Combined n F 6 (request n 0) := by
  have limit := TripleTinyNumbers.small n 0
  rw [Combined,six]
  rcases off with empty|several
  · have miss (S : Block) (hs : S ∈ ordinary F) : ¬ S ⊆ TripleInner.core n := by
      intro sub
      obtain ⟨p,hp,_⟩ := rows.inner S (mem_byStep.mp hs).1 sub
      exact (card_pos.mpr ⟨p,hp⟩).ne' empty
    have holes := TripleTinyWindow.none w hn hu miss
    have cost := rows.cost
    omega
  have holes := TripleTinyWindow.many w hn hu
  have repeated := Nat.mul_le_mul_right (TripleCases.gain F n) several
  have cost := (Nat.add_le_add_left repeated ((crooked F).card + (tiny F).card)).trans rows.cost
  unfold TripleCases.gain at cost
  omega

end
end Conjectures.Erdos272.Middle.TripleTinyCost
