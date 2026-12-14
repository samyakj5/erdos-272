module

public import LeanNext.ADFinal

/-!
A short-row refinement of eq:pairs-regular for Proposition prop:pairs-long,
paper/tex/pairs.tex. An aligned step-five avoider to the right of c
forces every shorter progression through c to reach at least one
positive step, and at least five unless its step is divisible by five.
Count the possible positions of c, separately at each step and size.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADFifth
open Finset WorstPoint ReserveGrid CoverGraph
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S A : Block} {n t d : ℕ} {c u : ℤ}

def positions (t d : ℕ) : ℕ := if 5 ∣ d then t-1 else t-5

private theorem index (line : Line S d) (size : S.card = t) (hc : c ∈ S)
    {x : ℤ} (hx : x ∈ S) (right : c < x) (grid : (5:ℤ) ∣ x-c) :
    ∃ i ∈ range (positions t d), c = lo S + (i:ℤ)*d := by
  obtain ⟨m,_,eq⟩ := line.exact
  have count : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  rw [eq,mem_seqAP] at hc hx
  obtain ⟨i,_,ci⟩ := hc
  obtain ⟨j,hj,xj⟩ := hx
  have hd : (0:ℤ) < d := by exact_mod_cast line.pos
  have ij : (i:ℤ) < j := (mul_lt_mul_iff_left₀ hd).mp (by omega)
  refine ⟨i,mem_range.mpr ?_,ci.symm⟩
  unfold positions
  split
  · omega
  next nd =>
    have hcast : (↑((j-i)*d : ℕ) : ℤ) = x-c := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ j),sub_mul]
      omega
    have mul : 5 ∣ (j-i)*d := Int.natCast_dvd_natCast.mp (by rw [hcast]; exact grid)
    have div := ((show Nat.Prime 5 by decide).dvd_mul.mp mul).resolve_right nd
    have := Nat.le_of_dvd (show 0 < j-i by omega) div
    omega

private def part (F : Family) (t : ℕ) :=
  (regular F).filter (fun S => min S.card 8 = t)

private def slice (F : Family) (t d : ℕ) :=
  (byStep (regular F) d).filter (fun S => min S.card 8 = t)

def cost (n t d : ℕ) :=
  if t = 8 then StarEarly.fee n 8 d else positions t d

private theorem slice_cost (w : Witness F n c W) (high : 8 ≤ W.card)
    (ha : A ∈ F) (right : c < lo A) (grid : ∀ x ∈ A, (5:ℤ) ∣ x-c)
    (hd : 0 < d) (top : t ≤ 8) :
    (slice F t d).card ≤ cost n t d := by
  unfold cost
  split
  next ht =>
    subst t
    have sub : slice F 8 d ⊆ longProgressions F 8 d := by
      intro S hs
      obtain ⟨reg,sz⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨reg,by omega⟩
    have bound := step_capacity w (by decide : 2 ≤ 8) hd
    have := card_le_card sub
    unfold StarEarly.fee
    omega
  next ht =>
    have info (S : Block) (hs : S ∈ slice F t d) : Line S d ∧ S.card = t := by
      obtain ⟨row,sz⟩ := mem_filter.mp hs
      exact ⟨byStep_line (F := F) Subset.rfl row,by omega⟩
    rw [← card_range (positions t d)]
    apply count_cert (fun (S : Block) (i : ℕ) => c = lo S + (i:ℤ)*d)
    · intro S hs
      obtain ⟨line,size⟩ := info S hs
      have hf : S ∈ F := step_sub Subset.rfl d (mem_filter.mp hs).1
      have hc : c ∈ S := by
        by_contra miss
        have := w.lower S (mem_avoids.mpr ⟨hf,miss⟩)
        omega
      obtain ⟨x,hx,hit⟩ := w.good.hits hf ha line.ne
      exact index line size hc hx (right.trans_le (lo_le hit)) (grid x hit)
    intro S hs T ht' i _ cs ct
    obtain ⟨ls,ns⟩ := info S hs
    obtain ⟨lt,nt⟩ := info T ht'
    have ws := ls.width
    have wt := lt.width
    rw [ns] at ws
    rw [nt] at wt
    exact ls.ext lt (by omega) (by omega)

def fifthPrice (n t : ℕ) :=
  if 3 ≤ t then ADFinal.total (cost n t) ((n-1)/(t-1)) else 0

def budget (n : ℕ) := ADFinal.total (fifthPrice n) 8

theorem regular_bound (w : Witness F n c W) (hr : Right F c) (high : 8 ≤ W.card)
    (act : 5 ∈ StarEarly.active F c) : (regular F).card ≤ budget n := by
  obtain ⟨_,aligned,occupied⟩ := mem_filter.mp act
  obtain ⟨D,hd⟩ := card_pos.mp (show 0 < (visitors F c 5).card from occupied)
  obtain ⟨row,miss⟩ := mem_avoids.mp hd
  have on := aligned D row
  obtain ⟨reg,step_eq⟩ := mem_byStep.mp row
  have line := byStep_line (F := F) Subset.rfl row
  have right := hr D reg (by rw [step_eq]; exact on) miss
  rw [budget,ADFinal.total_eq]
  have cover : (regular F).card ≤ ∑ t ∈ Icc 3 8, (part F t).card := by
    apply count_cover (part F)
    intro S hs
    have := (mem_regular.mp hs).2.2
    exact ⟨min S.card 8,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,rfl⟩⟩
  refine cover.trans (le_trans ?_ (sum_le_sum_of_subset
    (show Icc (3:ℕ) 8 ⊆ Icc 1 8 from fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega))))
  apply sum_le_sum
  intro t ht
  obtain ⟨low,top⟩ := mem_Icc.mp ht
  rw [fifthPrice,ite_eq_left low,ADFinal.total_eq]
  have parts : (part F t).card ≤ ∑ d ∈ Icc 1 ((n-1)/(t-1)), (slice F t d).card := by
    apply count_cover (slice F t)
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
  exact parts.trans (sum_le_sum fun d dh => slice_cost w high (regular_sub _ reg)
    right (fun _ hx => on.divides line hx) (mem_Icc.mp dh).1 top)

private def test (n : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+budget n ≤ n+(n-1)/4+UnequalHigh.pairCount (n-1-11))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem tests : StarIntervalTable.scan (fun i => test (150+i)) 10 = true := by
  decide +kernel

theorem bound (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 150 ≤ n) (hu : n ≤ 159) (low : 8 ≤ W.card)
    (high : W.card ≤ 11) (act : 5 ∈ StarEarly.active F c) : F.card ≤ szabo n := by
  have pass := StarIntervalTable.scan_block (f := test) (start := 150) (len := 10)
    tests hn (by omega : n < 150+10)
  simp only [test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have sizes := Nat.choose_le_choose 2 (show n-1-11 ≤ n-1-W.card by omega)
  have reg := regular_bound w hr low act
  have avoid := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w (by omega))
    (by omega)).1
  have roots := PairRay.rooted w.good w.inside w.point w.misses
  have partn := UnequalHigh.partition w r hk
  have decomp := base_decomp w.point
  rw [links_card w.point,card_board] at decomp
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADFifth
