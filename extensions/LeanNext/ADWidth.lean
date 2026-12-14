module

public import LeanNext.ADSmall

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-regular.
The index of the pivot in a short progression must satisfy both the
divisibility restrictions from aligned avoiders and the two endpoint
bounds. Keep the smaller of their separate counts. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADWidth
open Finset WorstPoint ReserveGrid
open ADMultiDirect (reach)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {n t h d k a b : ℕ} {c u : ℤ}

def indices (c : ℤ) (n d t a b : ℕ) :=
  Ico (t-1-((n:ℤ)-c).toNat/d) (min (t-reach a b d) ((c-1).toNat/d+1))

theorem width (hc : c ∈ board n) (hd : 0 < d) (t a b : ℕ) :
    (indices c n d t a b).card ≤ min (t-reach a b d) ((n-1)/d+2-t) := by
  have span : (c-1).toNat/d + ((n:ℤ)-c).toNat/d ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (c-1).toNat d
    have := Nat.div_mul_le_self ((n:ℤ)-c).toNat d
    have := mem_board.mp hc
    omega
  rw [indices,Nat.card_Ico]
  omega

theorem index (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (hs : S ∈ F) (line : Line S d) (size : S.card = t) (hc : c ∈ S) :
    ∃ i ∈ indices c n d t a b, lo S + (i:ℤ)*d = c := by
  obtain ⟨m,endpt,eq⟩ := line.exact
  have count : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  rw [eq,mem_seqAP] at hc
  obtain ⟨i,hindex,ci⟩ := hc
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
  have bounds := line.bounds (w.inside hs)
  have left : i ≤ (c-1).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑(i*d : ℕ) : ℤ) = c-lo S := by rw [Nat.cast_mul]; omega
    omega
  have right : m-i ≤ ((n:ℤ)-c).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑((m-i)*d : ℕ) : ℤ) = hi S-c := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ m),sub_mul]
      omega
    omega
  unfold indices reach
  exact ⟨i,mem_Ico.mpr (by omega),ci⟩

private def part (F : Family) (k t : ℕ) :=
  (regular F).filter (fun S => min S.card k = t)

private def slice (F : Family) (k t d : ℕ) :=
  (byStep (regular F) d).filter (fun S => min S.card k = t)

def cost (n k a b t d : ℕ) :=
  if t = k then StarEarly.fee n k d else min (t-reach a b d) ((n-1)/d+2-t)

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
    refine le_trans ?_ (width w.point hd t a b)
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


private def row (n : ℕ) : Bool :=
  test n 9 9 5 5 && (test n 9 9 6 6 && test n 9 9 3 4)

section
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
private theorem block1 : scan (fun j => row (124+j)) 8 = true := by decide +kernel
private theorem block2 : scan (fun j => row (132+j)) 8 = true := by decide +kernel
private theorem low : ∀ i ∈ range 12, ADNine.test (128+i) 8 6 = true := by decide +kernel
end

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 139) (hm : W.card = 9) :
    F.card ≤ szabo n := by
  have pass : row n = true := by
    by_cases h : n < 132
    · exact scan_block (f := row) (start := 124) (len := 8) block1 hn h
    exact scan_block (f := row) (start := 132) (len := 8) block2 (by omega) (by omega)
  simp only [row,Bool.and_eq_true] at pass
  have use_pair {i j : ℕ} (hi : i ∈ StarEarly.active F c) (hj : j ∈ StarEarly.active F c)
      (test_ok : test n 9 9 i j = true) : F.card ≤ szabo n := by
    apply from_test (k := 9) w hr r hk (by omega) (by omega) hi hj (by decide) (by omega)
    rwa [hm]
  by_cases five : 5 ∈ StarEarly.active F c
  · exact use_pair five five pass.1
  by_cases six : 6 ∈ StarEarly.active F c
  · exact use_pair six six pass.2.1
  by_cases three : 3 ∈ StarEarly.active F c
  case neg => exact ADSmall.no_three_or_four w hr r hk hn hu hm five six (.inl three)
  by_cases four : 4 ∈ StarEarly.active F c
  · exact use_pair three four pass.2.2
  exact ADSmall.no_three_or_four w hr r hk hn hu hm five six (.inr four)

theorem nine (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 124 ≤ n) (hu : n ≤ 139) (hm : W.card = 9) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact oriented w h r hk hn hu hm
  have rev := oriented (UnequalCentre.reverse_witness w) h (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using hm)
  rwa [reflect_card] at rev

theorem eight (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 128 ≤ n) (hu : n ≤ 139) (hm : W.card = 8) :
    F.card ≤ szabo n := by
  have pass := low (n-128) (mem_range.mpr (by omega))
  rw [show 128+(n-128)=n by omega,← hm] at pass
  exact ADNine.of_test w r hk (by omega) (by omega) (by omega) (by omega) pass

end
end Conjectures.Erdos272.Middle.ADWidth
