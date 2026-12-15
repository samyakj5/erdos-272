module

public import LeanNext.LargeHeightTwo
public import LeanNext.LargeHeightAnyCost

/-!
Proposition lg:high in paper/tex/large.tex. The same coprime interval
estimate pays a quarter-square for any one-label member whose extra
point lies on the core lattice. For the larger rate retain the graded
gap rebates. The midpoint allowance for non-integral labels still
limits the full rate, including at height eighteen.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLabelPrice
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightGapRate (forbidden forbidden_eq budget)
open LargeHeightGap (Close)
open LargeHeightCap (nearCount)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h i : ℕ} {W X : Block} {c : ℤ}

def high (h : ℕ) :=
  min (LargeHeightLattice.rate h) (UnequalHigh.pairCount (h-1)-(h-1)/2)

def low (h : ℕ) := (h-1)*(h-1)/4

private theorem limited : scan (fun i => decide (low (17+i) ≤ high (17+i) ∧
    low (17+i) ≤ LargeHeightRate.low 48)) 21 = true := by decide +kernel

theorem on_grid (bad : ¬ AP X) (tiny : 17 ≤ h) (limit : h ≤ 37)
    (boardX : X ⊆ board 299) (near : LargeClose.Near h X) :
    low h ≤ (privateSet X).card := by
  obtain ⟨P,y,d,g,eq,out,lp,len,_,_,side⟩ := near
  have hy : y ∈ X := by rw [eq]; exact mem_insert_self _ _
  have one : X.card = P.card+1 := by rw [eq,card_insert_of_notMem out]
  have hp : Longest X P := by
    refine ⟨by rw [eq]; exact subset_insert ..,⟨d,lp⟩,?_⟩
    intro T sub ht
    by_contra! huge
    exact bad (eq_of_subset_of_card_le sub (by omega) ▸ ht)
  by_cases large : 48 ≤ X.card
  · have upper := card_le_card boardX
    rw [card_board] at upper
    have bounds : low h ≤ high h ∧ low h ≤ LargeHeightRate.low 48 :=
      of_decide_eq_true (scan_block (f := fun j => decide (low j ≤ high j ∧
        low j ≤ LargeHeightRate.low 48)) (start := 17) (len := 21) limited tiny (by omega))
    exact bounds.2.trans (LargeHeightRate.one hp one (by decide : 30 ≤ 48) large upper)
  have div : (d:ℤ) ∣ y-lo P := by
    rcases side with left|right
    · rw [left]
      exact ⟨-(g:ℤ),by ring⟩
    have endpt : (d:ℤ) ∣ y-hi P := by
      rw [right]
      exact ⟨(g:ℤ),by ring⟩
    have other := lp.divides (lo_mem lp.ne) (hi_mem lp.ne)
    rw [show y-lo P = (y-hi P)+(hi P-lo P) by ring]
    exact dvd_add endpt other
  obtain ⟨x,hx,pay⟩ := HeightOnGrid.lower hp lp boardX hy out div (by omega)
  have z := (LargeHeightLattice.lower (by omega) (by omega) hx).trans pay
  refine le_trans ?_ (z.trans (card_le_card (filter_subset ..)))
  have := Nat.mul_le_mul len len
  unfold low LargeHeightLattice.piece
  omega

theorem absent (bad : ¬ AP X) (tiny : 17 ≤ h) (lo : h ≤ X.card)
    (boardX : X ⊆ board 299) (miss : ¬ LargeClose.Near h X) :
    high h ≤ (privateSet X).card := by
  obtain ⟨P,hp⟩ := exists_longest (card_pos.mp (by omega : 0 < X.card))
  have gap : P.card < X.card := by
    by_contra! h
    exact bad (eq_of_subset_of_card_le hp.sub h ▸ hp.ap)
  by_cases one : X.card = P.card+1
  · rw [high,UnequalHigh.pair_eq]
    exact (min_le_right ..).trans (LargeLabel.individual_sharp hp one (by omega) lo miss)
  exact (min_le_left ..).trans ((LargeHeightLattice.mono lo).trans
    (LargeHeightTwo.combined hp (by omega) boardX (by omega)))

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

theorem level (bad : ¬ AP X) (size : 17 ≤ h)
    (lo : h ≤ X.card) (limit : h ≤ 37) (boardX : X ⊆ board 299) (i : ℕ) :
    credit h i ≤ (privateSet X).card + ∑ j ∈ Icc 1 i, rebate h X j := by
  have paid := absent bad size lo boardX
  have small : low h ≤ high h ∧ low h ≤ LargeHeightRate.low 48 :=
    of_decide_eq_true (scan_block (f := fun j => decide (low j ≤ high j ∧
      low j ≤ LargeHeightRate.low 48)) (start := 17) (len := 21) limited size (by omega))
  have basic : low h ≤ (privateSet X).card := by
    by_cases near : LargeClose.Near h X
    · exact on_grid bad size limit boardX near
    exact small.1.trans (paid near)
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
      · have bound := LargeHeightAnyLabel.individual hn (by omega) (by omega : 2 ≤ i+1+1)
          (fun hx => hc ⟨hn,hx⟩)
        rw [forbidden_eq,UnequalHigh.pair_eq]
        omega
      exact (min_le_left ..).trans (paid hn)
    exact full.trans (Nat.le_add_right ..)


theorem family (hf : Good F) (hb : Inside n F) (hu : n ≤ 299) (hm : 17 ≤ h) (limit : h ≤ 37)
    (crook : ∀ X ∈ F, ¬ AP X) (small : ∀ X ∈ F, h ≤ X.card) :
    high h * F.card ≤ (∑ X ∈ F, (privateSet X).card) + correction n h := by
  have single (X : Block) (hx : X ∈ F) :
      high h ≤ (privateSet X).card + (∑ j ∈ Icc 1 8, rebate h X j) +
        (if LargeClose.Near h X then surcharge h else 0) := by
    have boardX : X ⊆ board 299 := by
      intro y hy
      have := mem_board.mp (hb hx hy)
      exact mem_board.mpr ⟨this.1,by omega⟩
    have bad := crook X hx
    have lo := small X hx
    split
    · have := level bad hm lo limit boardX 8
      unfold surcharge
      omega
    next miss =>
      have := absent bad hm lo boardX miss
      omega
  have label : (F.filter (LargeClose.Near h)).card ≤ nearCount n h := by
    rw [nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity hf hb (by omega)
  have total := sum_le_sum single
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,sum_add_distrib,sum_comm,
    ← sum_filter,sum_const,smul_eq_mul] at total
  rw [correction,ADFinal.total_eq,← Nat.add_assoc]
  refine total.trans (Nat.add_le_add
    (Nat.add_le_add_left (sum_le_sum ?_) _) (Nat.mul_le_mul_right _ label))
  intro j hj
  have := mem_Icc.mp hj
  simp only [rebate,← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (LargeHeightAnyCost.count hf hb (by omega) (by omega) (by omega))

theorem avoid_sum (w : Witness F n c W) (hu : n ≤ 299) (hm : 17 ≤ W.card) (limit : W.card ≤ 37) :
    high W.card * (avoidRows F c).card ≤
      (∑ X ∈ avoidRows F c, (privateSet X).card) + correction n W.card := by
  have sub : avoidRows F c ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  exact family (w.good.sub sub) (w.inside.sub sub) hu hm limit
    (fun _ hx => (mem_crooked.mp (mem_avoids.mp hx).1).2)
    (fun X hx => w.lower X (mem_avoids.mpr ⟨sub hx,(mem_avoids.mp hx).2⟩))

end
end Conjectures.Erdos272.Middle.LargeHeightLabelPrice
