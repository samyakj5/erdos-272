module

public import LeanNext.ADMultiGate

/-!
Proposition prop:pairs-long in paper/tex/pairs.tex, eq:pairs-regular.
Two aligned visitors can impose simultaneous restrictions on the
smallest positive offset attained by each short through progression.
For an occupied aligned step a and a through step d, the offset in
units of d is at least lcm(a,d)/d. This works also for composite a.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMultiDirect
open Finset WorstPoint ReserveGrid
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {n t h d k a b : ℕ} {c u : ℤ}

/-- The common lower bound forced by two occupied aligned steps. -/
def reach (a b d : ℕ) := max (Nat.lcm a d / d) (Nat.lcm b d / d)

private theorem index (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (hs : S ∈ F) (line : Line S d) (size : S.card = t) (hc : c ∈ S) :
    ∃ i ∈ range (t-reach a b d), lo S + (i:ℤ)*d = c := by
  obtain ⟨m,_,eq⟩ := line.exact
  have count : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  rw [eq,mem_seqAP] at hc
  obtain ⟨i,_,ci⟩ := hc
  have offset (g : ℕ) (hg : g ∈ StarEarly.active F c) : i + Nat.lcm g d / d < t := by
    obtain ⟨x,hx,far,mult⟩ := ADMultiGate.meeting w hr hg hs
    rw [eq,mem_seqAP] at hx
    obtain ⟨j,hj,xj⟩ := hx
    have hd : (0:ℤ) < d := by exact_mod_cast line.pos
    have ij : (i:ℤ) < j := (mul_lt_mul_iff_left₀ hd).mp (by omega)
    have hcast : (↑((j-i)*d : ℕ) : ℤ) = x-c := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ j),sub_mul]
      omega
    have div : g ∣ (j-i)*d := Int.natCast_dvd_natCast.mp (by rw [hcast]; exact mult)
    have common : Nat.lcm g d ∣ (j-i)*d := Nat.lcm_dvd div (dvd_mul_left ..)
    have least := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < j-i) line.pos) common
    have bound := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self (Nat.lcm g d) d).trans least) line.pos
    omega
  have one := offset a ha
  have two := offset b hb
  unfold reach
  exact ⟨i,mem_range.mpr (by omega),ci⟩

private def part (F : Family) (k t : ℕ) :=
  (regular F).filter (fun S => min S.card k = t)

private def slice (F : Family) (k t d : ℕ) :=
  (byStep (regular F) d).filter (fun S => min S.card k = t)

def cost (n k a b t d : ℕ) :=
  if t = k then StarEarly.fee n k d else t-reach a b d

private theorem slice_cost (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (low : 3 ≤ k) (high : k ≤ W.card) (hd : 0 < d) (top : t ≤ k) :
    (slice F k t d).card ≤ cost n k a b t d := by
  unfold cost
  split
  next ht =>
    subst t
    have sub : slice F k k d ⊆ longProgressions F k d := by
      intro S hs
      obtain ⟨reg,sz⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨reg,by omega⟩
    have bound := step_capacity w (by omega : 2 ≤ k) hd
    have := card_le_card sub
    unfold StarEarly.fee
    omega
  next ht =>
    have info (S : Block) (hs : S ∈ slice F k t d) : Line S d ∧ S.card = t := by
      obtain ⟨row,sz⟩ := mem_filter.mp hs
      exact ⟨byStep_line (F := F) Subset.rfl row,by omega⟩
    rw [← card_range (t-reach a b d)]
    apply count_cert (fun (S : Block) (i : ℕ) => lo S + (i:ℤ)*d = c)
    · intro S hs
      obtain ⟨line,size⟩ := info S hs
      have hf : S ∈ F := step_sub Subset.rfl d (mem_filter.mp hs).1
      have hc : c ∈ S := by
        by_contra miss
        have := w.lower S (mem_avoids.mpr ⟨hf,miss⟩)
        omega
      exact index w hr ha hb hf line size hc
    intro S hs T ht' i _ cs ct
    obtain ⟨ls,ns⟩ := info S hs
    obtain ⟨lt,nt⟩ := info T ht'
    have ws := ls.width
    have wt := lt.width
    rw [ns] at ws
    rw [nt] at wt
    exact ls.ext lt (by omega) (by omega)

def sizeCost (n k a b t : ℕ) :=
  if 3 ≤ t then ADFinal.total (cost n k a b t) ((n-1)/(t-1)) else 0

def budget (n k a b : ℕ) := ADFinal.total (sizeCost n k a b) k

theorem regular_bound (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (low : 3 ≤ k) (high : k ≤ W.card) : (regular F).card ≤ budget n k a b := by
  rw [budget,ADFinal.total_eq]
  have cover : (regular F).card ≤ ∑ t ∈ Icc 3 k, (part F k t).card := by
    apply count_cover (part F k)
    intro S hs
    have := (mem_regular.mp hs).2.2
    exact ⟨min S.card k,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,rfl⟩⟩
  refine cover.trans (le_trans ?_ (sum_le_sum_of_subset
    (show Icc 3 k ⊆ Icc 1 k from fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega))))
  apply sum_le_sum
  intro t ht
  obtain ⟨first,top⟩ := mem_Icc.mp ht
  rw [sizeCost,ite_eq_left first,ADFinal.total_eq]
  have parts : (part F k t).card ≤ ∑ d ∈ Icc 1 ((n-1)/(t-1)), (slice F k t d).card := by
    apply count_cover (slice F k t)
    intro S hs
    obtain ⟨hS,sz⟩ := mem_filter.mp hs
    have ls := (mem_regular.mp hS).2.1.line
    have width := (ls.bounds (w.inside (regular_sub _ hS))).2.2
    have span : step S ≤ (n-1)/(t-1) := by
      apply (Nat.le_div_iff_mul_le (show 0 < t-1 by omega)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (show t-1 ≤ S.card-1 by omega)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨ls.pos,span⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hS,rfl⟩,sz⟩⟩
  exact parts.trans (sum_le_sum fun _ dh =>
    slice_cost w hr ha hb low high (mem_Icc.mp dh).1 top)

def test (n h k a b : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+budget n k a b ≤ n+(n-1)/4+UnequalHigh.pairCount (n-1-h))

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hm : 5 ≤ W.card)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (low : 3 ≤ k) (high : k ≤ W.card) (pass : test n W.card k a b = true) :
    F.card ≤ szabo n := by
  simp only [test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have reg := regular_bound w hr ha hb low high
  have avoid := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w hm) (by omega)).1
  have roots := PairRay.rooted w.good w.inside w.point w.misses
  have partn := UnequalHigh.partition w r hk
  have decomp := base_decomp w.point
  rw [links_card w.point,card_board] at decomp
  unfold szabo
  omega

private def row (n : ℕ) : Bool := scan (fun i => test n (10+i) (10+i) 5 6) 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem rows : scan (fun i => row (140+i)) 10 = true := by decide +kernel

theorem bound (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 140 ≤ n) (hu : n ≤ 149)
    (low : 10 ≤ W.card) (high : W.card ≤ 12)
    (ha : 5 ∈ StarEarly.active F c) (hb : 6 ∈ StarEarly.active F c) :
    F.card ≤ szabo n := by
  have pass := scan_block (f := row) (start := 140) (len := 10) rows hn (by omega : n < 140+10)
  unfold row at pass
  have check := StarIntervalTable.scan_sound pass (show W.card-10 < 3 by omega)
  simp only [show 10+(W.card-10) = W.card by omega] at check
  exact from_test w hr r hk (by omega) (by omega) ha hb (by omega) le_rfl check

end
end Conjectures.Erdos272.Middle.ADMultiDirect
