module

public import LeanNext.LargeHeightAnyExact
public import LeanNext.LargeHeightAnyLabel
public import LeanNext.LargeHeightAnyLabels

/-!
Proposition lg:high and Section lg:one, paper/tex/large.tex.
For the narrow bands immediately below the earlier table, retain
the exact short suffix charges and grade gaps through nine. Any
remaining gap between this price and the target is paid at every
on-grid label, using the unrestricted multiplicity estimate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightAnyCost
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightGapRate (forbidden forbidden_eq budget)
open LargeHeightGap (Close)
open LargeHeightAnyExact (low high)
open LargeHeightCap (nearCount)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h i : ℕ} {W X : Block} {c : ℤ}

def credit (h i : ℕ) :=
  if 0 < i then min (high h)
    (max (low h) (UnequalHigh.pairCount (h-1)-forbidden h (i+1)))
  else low h

def delta (h i : ℕ) := credit h i - credit h (i-1)

def surcharge (h : ℕ) := high h - credit h 8

def rebate (h : ℕ) (X : Block) (i : ℕ) :=
  if LargeClose.Near h X ∧ Close h (i+1) X then delta h i else 0

def correction (n h : ℕ) :=
  ADFinal.total (fun i => budget n h (i+1) * delta h i) 8 +
    nearCount n h * surcharge h

theorem level (bad : ¬ AP X) (size : 10 ≤ h)
    (lo : h ≤ X.card) (up : X.card ≤ 299) (i : ℕ) :
    credit h i ≤ (privateSet X).card + ∑ j ∈ Icc 1 i, rebate h X j := by
  obtain ⟨basic,paid⟩ := LargeHeightAnyExact.baseline bad size lo up
  induction i with
  | zero =>
    rw [credit,ite_eq_right (by decide : ¬0 < (0 : ℕ))]
    exact basic.trans (Nat.le_add_right ..)
  | succ i ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases hc : LargeClose.Near h X ∧ Close h (i+1+1) X
    · rw [rebate,ite_eq_left hc,delta,Nat.add_sub_cancel]
      omega
    have full : credit h (i+1) ≤ (privateSet X).card := by
      rw [credit,ite_eq_left (by omega : 0 < i+1)]
      by_cases hn : LargeClose.Near h X
      · have bound := LargeHeightAnyLabel.individual hn size (by omega : 2 ≤ i+1+1)
          (fun hx => hc ⟨hn,hx⟩)
        rw [forbidden_eq,UnequalHigh.pair_eq]
        omega
      exact (min_le_left ..).trans (paid hn)
    exact full.trans (Nat.le_add_right ..)


theorem count {r : ℕ} (hf : Good F) (hb : Inside n F) (hh : 10 ≤ h)
    (hr : 2 ≤ r) (hu : r ≤ 9) :
    (F.filter (fun X => LargeClose.Near h X ∧ Close h r X)).card ≤ budget n h r := by
  rw [budget,LargeHeightCap.nearCount,ADFinal.total_eq,ADFinal.total_eq]
  refine le_min ?_ ?_
  · refine le_trans (card_le_card ?_) (LargeLabels.multiplicity hf hb hh)
    intro X hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hc.1⟩
  refine le_trans (card_le_card ?_) (LargeHeightAnyLabels.multiplicity hf hb hh hr hu)
  intro X hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hc.2⟩

theorem family (hf : Good F) (hb : Inside n F) (hu : n ≤ 299) (hm : 10 ≤ h)
    (crook : ∀ X ∈ F, ¬ AP X) (small : ∀ X ∈ F, h ≤ X.card) :
    high h * F.card ≤ (∑ X ∈ F, (privateSet X).card) + correction n h := by
  have single (X : Block) (hx : X ∈ F) :
      high h ≤ (privateSet X).card + (∑ j ∈ Icc 1 8, rebate h X j) +
        (if LargeClose.Near h X then surcharge h else 0) := by
    have big := card_le_card (hb hx)
    rw [card_board] at big
    have bad := crook X hx
    have lo := small X hx
    split
    · have := level bad hm lo (big.trans hu) 8
      unfold surcharge
      omega
    next miss =>
      have := (LargeHeightAnyExact.baseline bad hm lo (big.trans hu)).2 miss
      omega
  have label : (F.filter (LargeClose.Near h)).card ≤ nearCount n h := by
    rw [nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb hm
  have total := sum_le_sum single
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,sum_comm,
    ← sum_filter,sum_const,smul_eq_mul] at total
  rw [correction,ADFinal.total_eq,← Nat.add_assoc]
  refine total.trans (Nat.add_le_add
    (Nat.add_le_add_left (sum_le_sum ?_) _) (Nat.mul_le_mul_right _ label))
  intro j hj
  have := mem_Icc.mp hj
  simp only [rebate,← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (count hf hb hm (by omega) (by omega))

theorem avoid_sum (w : Witness F n c W) (hu : n ≤ 299) (hm : 10 ≤ W.card) :
    high W.card * (avoidRows F c).card ≤
      (∑ X ∈ avoidRows F c, (privateSet X).card) + correction n W.card := by
  have sub : avoidRows F c ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  exact family (w.good.sub sub) (w.inside.sub sub) hu hm
    (fun _ hx => (mem_crooked.mp (mem_avoids.mp hx).1).2)
    (fun X hx => w.lower X (mem_avoids.mpr ⟨sub hx,(mem_avoids.mp hx).2⟩))

end
end Conjectures.Erdos272.Middle.LargeHeightAnyCost
