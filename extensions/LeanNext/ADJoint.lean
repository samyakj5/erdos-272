module

public import LeanNext.ADExtended

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. Charge lengths at least four jointly by step.
If a short row occurs, all rows at this step are in the pivot residue.
The least right endpoint is a second common point, shared by the short
and the long rows. We retain that point when counting both lengths. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJoint
open Finset WorstPoint ReserveGrid
open ADSeries (Occupied)
open ADMultiDirect (reach)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y S : Block} {n h a b d j t x y span : ℕ} {c u : ℤ}

private theorem right_end (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (hs : S ∈ byStep (regular F) d) (hc : c ∈ S) :
    ∃ l : ℕ, reach a b d ≤ l ∧ l < S.card ∧ hi S = c+(l:ℤ)*d := by
  have line := byStep_line (F := F) Subset.rfl hs
  obtain ⟨i,hi',eq⟩ := ADExtended.index w hr ha hb
    (step_sub Subset.rfl d hs) line rfl hc
  have upper := (mem_Ico.mp hi').2
  refine ⟨S.card-1-i,by omega,by omega,?_⟩
  have width := line.width
  rw [Nat.cast_sub (by omega : i ≤ S.card-1),Nat.cast_sub (by omega : 1 ≤ S.card),
    Nat.cast_one,sub_mul]
  omega

/-- If there is a row shorter than the first avoider, the minimum
right endpoint is c+j*d. Every row contains it. This remains true when
the two occupied steps exceed six or the height. -/
theorem common (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (hs : S ∈ longProgressions F 4 d) (short : S.card < W.card) :
    ∃ j : ℕ, reach a b d ≤ j ∧ j ≤ W.card-2 ∧
      j ≤ ((n:ℤ)-c).toNat/d ∧ Star (longProgressions F 4 d) (c+(j:ℤ)*d) := by
  have row := (mem_filter.mp hs).1
  have base := step_sub Subset.rfl d row
  have line := byStep_line (F := F) Subset.rfl row
  have hd : (0:ℤ) < d := by exact_mod_cast line.pos
  have hc : c ∈ S := by
    by_contra miss
    exact (not_le.mpr short) (w.lower S (mem_avoids.mpr ⟨base,miss⟩))
  have aligned := aligned_of_meet w.good row (line.divides hc (lo_mem line.ne))
  obtain ⟨l,rl,lS,last⟩ := right_end w hr ha hb row hc
  obtain ⟨D,hD,least⟩ := exists_min_image (longProgressions F 4 d) hi ⟨S,hs⟩
  have drow := (mem_filter.mp hD).1
  have dline := byStep_line (F := F) Subset.rfl drow
  have df := step_sub Subset.rfl d drow
  have on := aligned D drow
  have first : c + (reach a b d : ℤ)*d ≤ hi D := by
    by_cases hit : c ∈ D
    · obtain ⟨l',lower,_,eq⟩ := right_end w hr ha hb drow hit
      have bound := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr lower) hd.le
      omega
    have big := w.lower D (mem_avoids.mpr ⟨df,hit⟩)
    obtain ⟨reg,step_eq⟩ := mem_byStep.mp drow
    have start := hr D reg (by rw [step_eq]; exact on) hit
    have width := dline.width
    have bound := mul_le_mul_of_nonneg_right
      (show (reach a b d : ℤ) ≤ (D.card : ℤ)-1 by omega) hd.le
    omega
  obtain ⟨z,eq⟩ := on.divides dline (hi_mem dline.ne)
  rw [mul_comm] at eq
  have low : (reach a b d : ℤ) ≤ z := (mul_le_mul_iff_left₀ hd).mp (by omega)
  have endS := least S hs
  have up : z ≤ l := (mul_le_mul_iff_left₀ hd).mp (by omega)
  have he : hi D = c+(z.toNat:ℤ)*d := by rw [Int.toNat_of_nonneg (by omega)]; omega
  refine ⟨z.toNat,by omega,by omega,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le line.pos).mpr
    have upper := (dline.bounds (w.inside df)).2.1
    have hcast : (↑(z.toNat*d : ℕ) : ℤ) = hi D-c := by rw [Nat.cast_mul]; omega
    omega
  rw [← he]
  intro T ht
  have tr := (mem_filter.mp ht).1
  have lt := byStep_line (F := F) Subset.rfl tr
  obtain ⟨v,hv,hu⟩ := w.good.hits (step_sub Subset.rfl d tr) df lt.ne
  exact (lt.mem_iff hv).mpr ⟨(lo_le hv).trans (le_hi hu),least T ht,
    dline.divides hu (hi_mem dline.ne)⟩

/-- Number of possible indices of the second common point in a row
of length t. The left and right board margins from c are at most x,y
in units of d, and their sum is at most m. For a short row, c itself
is present, so the second index is at least j. -/
def count (h m x y j t : ℕ) :=
  min (m+2-t) (min t (x+j+1) - max (if t < h then j else 0) (t-1-(y-j)))

def rows (F : Family) (d t : ℕ) :=
  (longProgressions F 4 d).filter fun S => S.card = t

private theorem offset (w : Witness F n c W)
    (star : Star (longProgressions F 4 d) (c+(j:ℤ)*d))
    (hs : S ∈ rows F d t) :
    ∃ i : ℕ, lo S+(i:ℤ)*d = c+(j:ℤ)*d ∧ i < t ∧
      i ≤ (c-1).toNat/d+j ∧ t-1-i+j ≤ ((n:ℤ)-c).toNat/d ∧ (t < W.card → j ≤ i) := by
  obtain ⟨mem,size⟩ := mem_filter.mp hs
  have row := (mem_filter.mp mem).1
  have hf := step_sub Subset.rfl d row
  have line := byStep_line (F := F) Subset.rfl row
  have hd : (0:ℤ) < d := by exact_mod_cast line.pos
  have bounds := line.bounds (w.inside hf)
  obtain ⟨m,endpt,eq⟩ := line.exact
  have card : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  have atj := star mem
  rw [eq,mem_seqAP] at atj
  obtain ⟨i,hi',ci⟩ := atj
  refine ⟨i,by omega,by omega,?_,?_,?_⟩
  · by_cases hj : j ≤ i
    · have bound : i-j ≤ (c-1).toNat/d := by
        apply (Nat.le_div_iff_mul_le line.pos).mpr
        have cast : (↑((i-j)*d : ℕ) : ℤ) = c-lo S := by
          rw [Nat.cast_mul,Nat.cast_sub hj,sub_mul]
          omega
        omega
      omega
    exact (le_of_lt (lt_of_not_ge hj)).trans (Nat.le_add_left _ _)
  · apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑((t-1-i+j)*d : ℕ) : ℤ) = hi S-c := by
      rw [show t-1 = m by omega,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : i ≤ m),
        add_mul,sub_mul]
      omega
    omega
  intro short
  have hc : c ∈ S := by
    by_contra miss
    have := w.lower S (mem_avoids.mpr ⟨hf,miss⟩)
    omega
  have low := lo_le hc
  have cmp : (j:ℤ) ≤ i := (mul_le_mul_iff_left₀ hd).mp (by omega)
  omega

theorem one_length (w : Witness F n c W) (hd : 0 < d)
    (star : Star (longProgressions F 4 d) (c+(j:ℤ)*d))
    (left : (c-1).toNat/d ≤ x) (right : ((n:ℤ)-c).toNat/d ≤ y) (t : ℕ) :
    (rows F d t).card ≤ count W.card ((n-1)/d) x y j t := by
  let X := (c-1).toNat/d
  let Y := ((n:ℤ)-c).toNat/d
  have sum : X+Y ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    unfold X Y
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (c-1).toNat d
    have := Nat.div_mul_le_self ((n:ℤ)-c).toNat d
    have := mem_board.mp w.point
    omega
  let cut := if t < W.card then j else 0
  have bound : (rows F d t).card ≤
      (Ico (max cut (t-1-(Y-j))) (min t (X+j+1))).card := by
    apply count_cert (fun (S : Block) (i : ℕ) => lo S+(i:ℤ)*d = c+(j:ℤ)*d)
    · intro S hs
      obtain ⟨i,eq,small,hi',low,short⟩ := offset w star hs
      refine ⟨i,mem_Ico.mpr ?_,eq⟩
      unfold X Y cut
      split <;> omega
    intro S hs T ht i _ cs ct
    obtain ⟨memS,ns⟩ := mem_filter.mp hs
    obtain ⟨memT,nt⟩ := mem_filter.mp ht
    have ls := byStep_line (F := F) Subset.rfl (mem_filter.mp memS).1
    have lt := byStep_line (F := F) Subset.rfl (mem_filter.mp memT).1
    have ws := ls.width
    have wt := lt.width
    rw [ns] at ws
    rw [nt] at wt
    exact ls.ext lt (by omega) (by omega)
  rw [Nat.card_Ico] at bound
  change X ≤ x at left
  change Y ≤ y at right
  change _ ≤ min ((n-1)/d+2-t) (min t (x+j+1)-max cut (t-1-(y-j)))
  have fits : j ≤ Y ∨ (rows F d t).card = 0 := by
    by_cases he : (rows F d t).Nonempty
    · obtain ⟨S,hs⟩ := he
      obtain ⟨i,_,_,_,low,_⟩ := offset w star hs
      exact .inl (by unfold Y; omega)
    exact .inr (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he))
  omega

def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | l+1 => max (f (l+1)) (peak f l)

theorem le_peak {l : ℕ} (f : ℕ → ℕ) (hj : j ≤ l) : f j ≤ peak f l := by
  induction l with
  | zero =>
    rw [show j = 0 by omega,peak]
  | succ l ih =>
    rw [peak]
    rcases eq_or_lt_of_le hj with eq|lt
    · rw [eq]
      exact le_max_left _ _
    exact (ih (by omega)).trans (le_max_right _ _)

def charge (h m x y r j : ℕ) :=
  if r ≤ j ∧ j ≤ y then
    ADFinal.total (fun t => if 4 ≤ t then count h m x y j t else 0) (m+1)
  else 0

/-- Either all rows of this step are long or they have a common point
at one of the allowed offsets. Take the maximum only after summing over
lengths, including the long lengths. The pivot offset c-1 lies in
[x,x+span) for every step simultaneously. -/
def stepPrice (n h a b x span d : ℕ) :=
  max (StarEarly.fee n h d)
    (peak (charge h ((n-1)/d) ((x+span-1)/d) ((n-1-x)/d) (reach a b d)) (h-2))

theorem step_bound (w : Witness F n c W) (hr : Right F c) (hm : 5 ≤ W.card)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (left : x ≤ (c-1).toNat) (right : (c-1).toNat < x+span) (hd : 0 < d) :
    (longProgressions F 4 d).card ≤ stepPrice n W.card a b x span d := by
  by_cases allLong : ∀ S ∈ longProgressions F 4 d, W.card ≤ S.card
  · have sub : longProgressions F 4 d ⊆ longProgressions F W.card d := by
      intro S hs
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,allLong S hs⟩
    have bound := step_capacity w (show 2 ≤ W.card by omega) hd
    refine (card_le_card sub).trans (le_trans ?_ (le_max_left _ _))
    unfold StarEarly.fee
    omega
  push Not at allLong
  obtain ⟨S,hs,short⟩ := allLong
  obtain ⟨j,low,high,far,star⟩ := common w hr ha hb hs short
  have loc := mem_board.mp w.point
  have l : (c-1).toNat/d ≤ (x+span-1)/d := Nat.div_le_div_right (by omega)
  have r : ((n:ℤ)-c).toNat/d ≤ (n-1-x)/d := Nat.div_le_div_right (by omega)
  unfold stepPrice
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_peak _ high)
  rw [charge,ite_eq_left (And.intro low (far.trans r)),ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 4 ((n-1)/d+1)) (rows F d) ?_) ?_
  · intro T ht
    obtain ⟨row,sz⟩ := mem_filter.mp ht
    have line := byStep_line (F := F) Subset.rfl row
    have width := (line.bounds (w.inside (step_sub Subset.rfl d row))).2.2
    have top : T.card-1 ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    exact ⟨T.card,mem_Icc.mpr (by omega),mem_filter.mpr ⟨ht,rfl⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset
    (show Icc 4 ((n-1)/d+1) ⊆ Icc 1 ((n-1)/d+1) from
      fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega)))
  apply sum_le_sum
  intro t ht
  rw [ite_eq_left (mem_Icc.mp ht).1]
  exact one_length w hd star l r t

def budget (n h a b x span : ℕ) :=
  ADFinal.total (stepPrice n h a b x span) ((n-1)/3)

theorem regular_bound (w : Witness F n c W) (hr : Right F c) (hm : 5 ≤ W.card)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (left : x ≤ (c-1).toNat) (right : (c-1).toNat < x+span) :
    (regular F).card ≤ (smallProgressions F 4).card + budget n W.card a b x span := by
  let G := (regular F).filter fun S => 4 ≤ S.card
  have split : (regular F).card ≤ (smallProgressions F 4).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 4 with h|h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  rw [budget,ADFinal.total_eq]
  refine split.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (count_cover (B := Icc 1 ((n-1)/3)) (longProgressions F 4) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    have top : step S ≤ (n-1)/3 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (by omega : 3 ≤ S.card-1)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨reg,rfl⟩,sz⟩⟩
  exact sum_le_sum fun _ hd => step_bound w hr hm ha hb left right (mem_Icc.mp hd).1

def atOffset (n h a b span x : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+h+budget n h a b x span ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h))

def testWidth (n h a b span : ℕ) : Bool :=
  let k := max 1 span
  scan (fun i => atOffset n h a b k (i*k)) ((n-1)/k+1)

theorem from_width (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (pass : testWidth n W.card a b span = true) : F.card ≤ szabo n := by
  let k := max 1 span
  let i := (c-1).toNat/k
  have hk' : 0 < k := le_max_left 1 span
  have loc := mem_board.mp w.point
  have hi : i < (n-1)/k+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show (c-1).toNat ≤ n-1 by omega))
  have left : i*k ≤ (c-1).toNat := Nat.div_mul_le_self _ _
  have right : (c-1).toNat < i*k+k := by
    by_contra! fail
    have h : i+1 ≤ (c-1).toNat/k :=
      (Nat.le_div_iff_mul_le hk').mpr (by rw [Nat.add_mul,Nat.one_mul]; exact fail)
    exact Nat.not_succ_le_self i h
  change scan (fun j => atOffset n W.card a b k (j*k)) ((n-1)/k+1) = true at pass
  have valid : atOffset n W.card a b k (i*k) = true :=
    scan_sound (f := fun j => atOffset n W.card a b k (j*k)) (i := i) pass hi
  rw [atOffset,decide_eq_true_eq,UnequalHigh.pair_eq] at valid
  have s := regular_bound w hr hm ha hb left right
  have g := ADNine.matching w r hk hm room
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
theorem nine101 : testWidth 101 9 5 7 3 = true := by decide +kernel

end
end Conjectures.Erdos272.Middle.ADJoint
