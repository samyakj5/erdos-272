module

public import LeanNext.TripleSteps
public import Conjectures.Erdos272.Rectangle

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, J(u,v) estimate.
At each step truncate the price of each covering pair at a common
threshold. The truncated sum still pays up to that threshold for
the union of the pair classes. The same pairs serve at every step. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleWidths
open Finset WorstPoint TripleEnd
open TripleSteps (distance)
open scoped Classical BigOperators
noncomputable section

variable {n d g L : ℕ} {F G : Family} {W Y : Block} {c u x y : ℤ}
  {e : ℤ × ℤ} {f : ℕ → ℕ}

def rectangle (n g d : ℕ) :=
  ((n-1-g)/d+2)^2/4 - if g = d then 1 else 0

private theorem index_of {x y : ℤ} (h : x ≤ y) (v : (d:ℤ) ∣ y-x) :
    ((y-x).toNat/d)*d = (y-x).toNat := by
  have dv := Int.natCast_dvd.mp v
  rw [show (y-x).natAbs = (y-x).toNat by omega] at dv
  exact Nat.div_mul_cancel dv

set_option maxHeartbeats 1000000 in
theorem anchored (hb : Inside n G)
    (line : ∀ S ∈ G, Line S d ∧ 3 ≤ S.card)
    (left : Star G x) (right : Star G y) (lt : x < y) (hd : 0 < d) :
    G.card ≤ rectangle n (y-x).natAbs d := by
  by_cases ne : G.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨U,hU⟩ := ne
  have xb := mem_board.mp (hb hU (left hU))
  have yb := mem_board.mp (hb hU (right hU))
  let a := (x-1).toNat/d
  let b := ((n:ℤ)-y).toNat/d
  let R := range (a+1) ×ˢ range (b+1)
  let A := if (y-x).natAbs = d then R.erase (0,0) else R
  have room : a+b ≤ (n-1-(y-x).natAbs)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have h1 : a*d ≤ (x-1).toNat := Nat.div_mul_le_self _ _
    have h2 : b*d ≤ ((n:ℤ)-y).toNat := Nat.div_mul_le_self _ _
    omega
  have square : R.card ≤ ((n-1-(y-x).natAbs)/d+2)^2/4 := by
    rw [show R = range (a+1) ×ˢ range (b+1) from rfl,card_product,card_range,card_range]
    refine (product_bound (a+1) (b+1)).trans (Nat.div_le_div_right ?_)
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have price : A.card ≤ rectangle n (y-x).natAbs d := by
    unfold rectangle A
    split
    · rw [card_erase_of_mem (by simp [R])]
      omega
    omega
  refine le_trans ?_ price
  apply count_cert (fun S (p : ℕ × ℕ) =>
    p.1*d = (x-lo S).toNat ∧ p.2*d = (hi S-y).toNat)
  · intro S hs
    obtain ⟨ls,sz⟩ := line S hs
    have h1 := lo_le (left hs)
    have h2 := le_hi (right hs)
    have ext := ls.bounds (hb hs)
    let i := (x-lo S).toNat/d
    let j := (hi S-y).toNat/d
    have l : i*d = (x-lo S).toNat :=
      index_of h1 (ls.divides (lo_mem ls.ne) (left hs))
    have r : j*d = (hi S-y).toNat :=
      index_of h2 (ls.divides (right hs) (hi_mem ls.ne))
    have il : i ≤ a := Nat.div_le_div_right (by omega : (x-lo S).toNat ≤ (x-1).toNat)
    have jr : j ≤ b := Nat.div_le_div_right (by omega : (hi S-y).toNat ≤ ((n:ℤ)-y).toNat)
    have inside : (i,j) ∈ R := mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le il),mem_range.mpr (Nat.lt_succ_of_le jr)⟩
    refine ⟨(i,j),?_,l,r⟩
    unfold A
    split
    next equal =>
      refine mem_erase.mpr ⟨?_,inside⟩
      intro same
      obtain ⟨ij,ji⟩ := Prod.mk.inj same
      rw [ij,Nat.zero_mul] at l
      rw [ji,Nat.zero_mul] at r
      have large := mul_le_mul_of_nonneg_right
        (by omega : (2:ℤ) ≤ (S.card:ℤ)-1) (Int.natCast_nonneg d)
      have := ls.width
      omega
    exact inside
  intro S hs T ht p _ src dst
  have s1 := lo_le (left hs)
  have s2 := le_hi (right hs)
  have t1 := lo_le (left ht)
  have t2 := le_hi (right ht)
  exact (line S hs).1.ext (line T ht).1 (by omega) (by omega)

def capacity (n g d : ℕ) :=
  if 0 < g ∧ g ≤ n-1 ∧ d ∣ g then rectangle n g d else 0

def rows (F : Family) (d : ℕ) (e : ℤ × ℤ) :=
  (longProgressions F 3 d).filter fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

theorem cap (w : Witness F n c W) (hd : 0 < d) (e : ℤ × ℤ) :
    (rows F d e).card ≤ capacity n (distance e) d := by
  let G := rows F d e
  have reg (S : Block) (hs : S ∈ G) := (mem_filter.mp (mem_filter.mp hs).1).1
  have hb : Inside n G := fun {_} h => w.inside (step_sub Subset.rfl d (reg _ h))
  have line : ∀ S ∈ G, Line S d ∧ 3 ≤ S.card :=
    fun S h => ⟨byStep_line (F := F) Subset.rfl (reg S h),
      (mem_filter.mp (mem_filter.mp h).1).2⟩
  have left : Star G e.1 := fun {_} h => (mem_filter.mp h).2.1
  have right : Star G e.2 := fun {_} h => (mem_filter.mp h).2.2.1
  by_cases many : G.Nonempty
  case neg =>
    change G.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp many,card_empty]
    exact Nat.zero_le _
  obtain ⟨S,hs⟩ := many
  have ne := (mem_filter.mp hs).2.2.2
  have x := mem_board.mp (hb hs (left hs))
  have y := mem_board.mp (hb hs (right hs))
  have div : d ∣ distance e := Int.natCast_dvd.mp ((line S hs).1.divides (left hs) (right hs))
  have eligible : 0 < distance e ∧ distance e ≤ n-1 ∧ d ∣ distance e :=
    ⟨by unfold distance; omega,by unfold distance; omega,div⟩
  rw [capacity,ite_eq_left eligible]
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact anchored hb line left right lt hd
  rw [distance,show (e.2-e.1).natAbs = (e.1-e.2).natAbs by omega]
  exact anchored hb line right left lt hd

def debit (n : ℕ) (f : ℕ → ℕ) (g d : ℕ) := min (f d) (capacity n g d)

def Fits (n L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ d ∈ Icc 1 ((n-1)/2), f d ≤ stepCost (n-1) d) ∧
  ∀ g ∈ Icc 1 (n-1), ∑ d ∈ Icc 1 ((n-1)/2), debit n f g d ≤ L

set_option maxHeartbeats 1000000 in
theorem weighted (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (fit : Fits n L f) :
    (regular F).card + ∑ d ∈ Icc 1 ((n-1)/2), f d ≤ apCost n + 7*L := by
  obtain ⟨P,small,hit⟩ := TripleSteps.cover w r hh hk
  have each (d : ℕ) (hd : d ∈ Icc 1 ((n-1)/2)) :
      (longProgressions F 3 d).card + f d ≤
        stepCost (n-1) d + ∑ e ∈ P, debit n f (distance e) d := by
    have pos : 0 < d := (mem_Icc.mp hd).1
    have base := TripleEnd.step_price w pos
    by_cases full : ∃ e ∈ P, f d ≤ capacity n (distance e) d
    · obtain ⟨e,he,h⟩ := full
      have term := single_le_sum (f := fun p => debit n f (distance p) d)
        (fun _ _ => Nat.zero_le _) he
      rw [debit,min_eq_left h] at term
      exact Nat.add_le_add base term
    push Not at full
    rw [add_comm (stepCost (n-1) d)]
    refine Nat.add_le_add ?_ (fit.1 d hd)
    refine le_trans (count_cover (B := P) (rows F d) ?_) ?_
    · intro S hs
      obtain ⟨p,hp,inc⟩ := hit S (step_sub Subset.rfl d (mem_filter.mp hs).1)
      exact ⟨p,hp,mem_filter.mpr ⟨hs,inc⟩⟩
    apply sum_le_sum
    intro e he
    rw [debit,min_eq_right (full e he).le]
    exact cap w pos e
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at total
  have price (g : ℕ) : (∑ d ∈ Icc 1 ((n-1)/2), debit n f g d) ≤ L := by
    by_cases good : 0 < g ∧ g ≤ n-1
    · exact fit.2 g (mem_Icc.mpr good)
    have off (d : ℕ) : ¬ (0 < g ∧ g ≤ n-1 ∧ d ∣ g) :=
      fun h => good ⟨h.1,h.2.1⟩
    simp [debit,capacity,off]
  have spent : (∑ e ∈ P, ∑ d ∈ Icc 1 ((n-1)/2), debit n f (distance e) d) ≤ 7*L := by
    calc
      _ ≤ ∑ _e ∈ P, L := sum_le_sum (fun e _ => price (distance e))
      _ = P.card*L := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right L small
  have reg := TripleSteps.by_step w
  rw [apCost,prefix_eq]
  omega

end
end Conjectures.Erdos272.Middle.TripleWidths
