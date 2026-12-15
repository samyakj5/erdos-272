module

public import LeanNext.ADJoint

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. At height five we count the possible
placements of the two contacts of a four-term progression. A long
progression missing the pivot supplies an alternative list of contacts.
Where no such list can accommodate all the short rows, we charge the
long rows only for positions through the pivot. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNineShort
open Finset WorstPoint
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {S W Y : Block} {x y c u : ℤ} {n d t : ℕ}

def fours (F : Family) := (regular F).filter fun S => S.card = 4

/-- Test the positions i,j of two distinct specified points x<y. -/
def fits (n x y : ℕ) (p : Pair) : Bool :=
  let i := p.1.toNat
  let j := p.2.toNat
  let r := (y-x)/(j-i)
  decide ((j-i)*r = y-x ∧ i*r < x ∧ y+(3-j)*r ≤ n)

def slot (n x y : ℕ) (p : Pair) : ℕ := if fits n x y p then 1 else 0

def contacts (n x y : ℕ) :=
  let f := slot n x y
  f (0,1) + (f (0,2) + (f (0,3) + (f (1,2) + (f (1,3) + f (2,3)))))

private theorem cost_eq (n x y : ℕ) :
    ((pairs (Ico (0:ℤ) 4)).filter fun p => fits n x y p).card = contacts n x y := by
  have he : (∑ p ∈ pairs (Ico (0:ℤ) 4), slot n x y p) =
      ((pairs (Ico (0:ℤ) 4)).filter fun p => fits n x y p).card := by
    simp only [slot,sum_boole,Nat.cast_id]
  have positions : pairs (Ico (0:ℤ) 4) =
      ({(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)} : Pool) := by decide +kernel
  rw [← he,positions]
  iterate 5 rw [sum_insert (by decide)]
  rw [sum_singleton]
  rfl

private theorem placed (line : Line S d) (inside : S ⊆ board n) (size : S.card = 4)
    (lt : x < y) {p : Pair} (hp : p ∈ pairs (Ico (0:ℤ) 4))
    (hx : pix (lo S) d p.1 = x) (hy : pix (lo S) d p.2 = y) :
    fits n x.toNat y.toNat p = true := by
  obtain ⟨hi',hj',ij⟩ := mem_pairs.mp hp
  obtain ⟨i0,i4⟩ := mem_Ico.mp hi'
  obtain ⟨j0,j4⟩ := mem_Ico.mp hj'
  obtain ⟨first,last,_⟩ := line.bounds inside
  have width := line.width
  rw [size] at width
  norm_num at width
  unfold pix at hx hy
  have gap : y.toNat-x.toNat = (p.2.toNat-p.1.toNat)*d := by
    have eq : (↑((p.2.toNat-p.1.toNat)*d : ℕ) : ℤ) = y-x := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : p.1.toNat ≤ p.2.toNat),
        Int.toNat_of_nonneg i0,Int.toNat_of_nonneg j0]
      linarith only [hx,hy]
    have bot := mul_nonneg (Int.natCast_nonneg d) i0
    omega
  have iD : (↑(p.1.toNat*d : ℕ) : ℤ) = x-lo S := by
    rw [Nat.cast_mul,Int.toNat_of_nonneg i0]
    linarith only [hx]
  have jD : (↑((3-p.2.toNat)*d : ℕ) : ℤ) = hi S-y := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : p.2.toNat ≤ 3),Int.toNat_of_nonneg j0]
    norm_num
    linarith only [hy,width]
  have div : (y.toNat-x.toNat)/(p.2.toNat-p.1.toNat) = d := by
    rw [gap,Nat.mul_div_cancel_left _ (by omega)]
  unfold fits
  dsimp only
  rw [div,decide_eq_true_eq]
  omega

theorem fixed (hb : Inside n G) (lt : x < y) (hx : Star G x) (hy : Star G y)
    (ha : ∀ S ∈ G, AP S) (hk : ∀ S ∈ G, S.card = 4) :
    G.card ≤ contacts n x.toNat y.toNat := by
  rw [← cost_eq]
  apply count_cert (fun S p => pix (lo S) (step S) p.1 = x ∧ pix (lo S) (step S) p.2 = y)
  · intro S hs
    obtain ⟨p,hp,h1,h2⟩ := index_pair (ha S hs) (hx hs) (hy hs) lt (hk S hs)
    exact ⟨p,mem_filter.mpr ⟨hp,placed (ha S hs).line (hb hs) (hk S hs) lt hp h1 h2⟩,h1,h2⟩
  intro S hs T ht p hp h1 h2
  exact pair_determines (ha S hs) (ha T ht) ((hk S hs).trans (hk T ht).symm)
    (mem_pairs.mp (mem_filter.mp hp).1).2.2 (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

theorem pivot (w : Witness F n c W) (hm : W.card = 5)
    (hs : S ∈ F) (sz : S.card < 5) : c ∈ S := by
  by_contra miss
  have := w.lower S (mem_avoids.mpr ⟨hs,miss⟩)
  omega

def price (n c z : ℕ) :=
  if z = c then 0 else contacts n (min c z) (max c z)

def hit (F : Family) (c z : ℕ) : Family :=
  if z = c then ∅ else through (fours F) (z:ℤ)

theorem one (w : Witness F n c W) (hm : W.card = 5) (z : ℕ) :
    (hit F c.toNat z).card ≤ price n c.toNat z := by
  by_cases eq : z = c.toNat
  · simp [hit,price,eq]
  rw [hit,price,ite_eq_right eq,ite_eq_right eq]
  let G := through (fours F) (z:ℤ)
  have sub : G ⊆ fours F := through_sub _ _
  have reg : G ⊆ regular F := sub.trans (filter_subset _ _)
  have hf := reg.trans (regular_sub F)
  have hz : Star G (z:ℤ) := star_through _ _
  have sz : ∀ S ∈ G, S.card = 4 := fun _ hs => (mem_filter.mp (sub hs)).2
  have ap : ∀ S ∈ G, AP S := fun _ hs => (mem_regular.mp (reg hs)).2.1
  have hc : Star G c := fun _ hs => pivot w hm (hf hs) (by have := sz _ hs; omega)
  have loc := mem_board.mp w.point
  rcases lt_or_gt_of_ne eq with lt|lt
  · rw [min_eq_right lt.le,max_eq_left lt.le]
    simpa using fixed (w.inside.sub hf) (show (z:ℤ) < c by omega) hz hc ap sz
  rw [min_eq_left lt.le,max_eq_right lt.le]
  simpa using fixed (w.inside.sub hf) (show c < (z:ℤ) by omega) hc hz ap sz

def strip (n c d x : ℕ) :=
  ADFinal.total (fun i => price n c (x+(i-1)*d)) ((n-x)/d+1)

/-- Every four-term member must meet an arbitrary avoiding progression.
We may extend that progression to the right edge of the board, skipping
the pivot itself if necessary. -/
theorem hit_strip (w : Witness F n c W) (hm : W.card = 5)
    (hs : S ∈ avoids F c) (line : Line S d) :
    (fours F).card ≤ strip n c.toNat d (lo S).toNat := by
  obtain ⟨hf,miss⟩ := mem_avoids.mp hs
  let x := (lo S).toNat
  have loc := mem_board.mp w.point
  have bot := (line.bounds (w.inside hf)).1
  have hex : (x:ℤ) = lo S := Int.toNat_of_nonneg (by omega)
  rw [strip,ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 1 ((n-x)/d+1))
    (fun i => hit F c.toNat (x+(i-1)*d)) ?_) ?_
  · intro T ht
    have tf := regular_sub _ (mem_filter.mp ht).1
    obtain ⟨y,hy,ty⟩ := w.good.hits hf tf line.ne
    have inside := mem_board.mp (w.inside hf hy)
    have ne : y ≠ c := by rintro rfl; exact miss hy
    obtain ⟨m,_,eq⟩ := line.exact
    rw [eq,mem_seqAP] at hy
    obtain ⟨i,_,iy⟩ := hy
    have cast : (↑(x+i*d : ℕ) : ℤ) = y := by rw [Nat.cast_add,Nat.cast_mul]; omega
    have hi' : i ≤ (n-x)/d := (Nat.le_div_iff_mul_le line.pos).mpr (by omega)
    refine ⟨i+1,mem_Icc.mpr (by omega),?_⟩
    change T ∈ hit F c.toNat (x+i*d)
    rw [hit,ite_eq_right (show x+i*d ≠ c.toNat by omega),cast]
    exact mem_through.mpr ⟨ht,ty⟩
  exact sum_le_sum fun i _ => one w hm (x+(i-1)*d)

def atStep (n c d q : ℕ) :=
  scan (fun i => decide (strip n c d (i+1) ≤ q)) (n-4*d)

theorem through_step (w : Witness F n c W) (hm : W.card = 5) {q : ℕ}
    (many : q < (fours F).card) (ok : atStep n c.toNat d q = true) :
    Star (longProgressions F 4 d) c := by
  intro S hs
  have row := (mem_filter.mp hs).1
  have line := byStep_line (F := F) Subset.rfl row
  have hf := step_sub Subset.rfl d row
  by_contra miss
  have avoid := mem_avoids.mpr (show S ∈ F ∧ c ∉ S from ⟨hf,miss⟩)
  have big := w.lower S avoid
  obtain ⟨first,last,_⟩ := line.bounds (w.inside hf)
  have width := line.width
  have span := mul_le_mul_of_nonneg_right
    (show (4:ℤ) ≤ (S.card:ℤ)-1 by omega) (Int.natCast_nonneg d)
  have hi' : (lo S).toNat-1 < n-4*d := by omega
  unfold atStep at ok
  have bound := of_decide_eq_true (scan_sound ok hi')
  rw [Nat.sub_add_cancel (show 1 ≤ (lo S).toNat by omega)] at bound
  exact (not_le.mpr many) ((hit_strip w hm avoid line).trans bound)

def anchored (n c d : ℕ) :=
  ADFinal.total (fun t => if 5 ≤ t then
    ADJoint.count 5 ((n-1)/d) ((c-1)/d) ((n-c)/d) 0 t else 0) ((n-1)/d+1)

theorem through_cap (w : Witness F n c W) (hm : W.card = 5) (hd : 0 < d)
    (hc : Star (longProgressions F 4 d) c) :
    (longProgressions F 5 d).card ≤ anchored n c.toNat d := by
  have loc := mem_board.mp w.point
  have star : Star (longProgressions F 4 d) (c+((0:ℕ):ℤ)*d) := by simpa using hc
  rw [anchored,ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 5 ((n-1)/d+1)) (ADJoint.rows F d) ?_) ?_
  · intro S hs
    obtain ⟨row,sz⟩ := mem_filter.mp hs
    have line := byStep_line (F := F) Subset.rfl row
    have width := (line.bounds (w.inside (step_sub Subset.rfl d row))).2.2
    have top : S.card-1 ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    exact ⟨S.card,mem_Icc.mpr (by omega),mem_filter.mpr
      ⟨mem_filter.mpr ⟨row,by omega⟩,rfl⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset
    (show Icc 5 ((n-1)/d+1) ⊆ Icc 1 ((n-1)/d+1) from
      fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega)))
  apply sum_le_sum
  intro t ht
  rw [ite_eq_left (mem_Icc.mp ht).1,← hm]
  exact ADJoint.one_length w hd star (Nat.div_le_div_right (by omega))
    (Nat.div_le_div_right (by omega)) t

/-- Once there are more than q four-term rows, a passing contact test
at step d forces the lower, pivot-dependent ceiling there. -/
def fee (n c low q d : ℕ) : ℕ :=
  let old := StarEarly.fee n 5 d
  if low ≤ d then
    if anchored n c d < old then
      if atStep n c d q then anchored n c d else old
    else old
  else old

def budget (n c low q : ℕ) := ADFinal.total (fee n c low q) ((n-1)/4)

theorem regular_bound (w : Witness F n c W) (hm : W.card = 5) {q : ℕ}
    (many : q < (fours F).card) (low : ℕ) :
    (regular F).card ≤ (smallProgressions F 5).card + budget n c.toNat low q := by
  let G := (regular F).filter fun S => 5 ≤ S.card
  have split : (regular F).card ≤ (smallProgressions F 5).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 5 with h|h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  rw [budget,ADFinal.total_eq]
  refine split.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (count_cover (B := Icc 1 ((n-1)/4)) (longProgressions F 5) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    have top : step S ≤ (n-1)/4 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (by omega : 4 ≤ S.card-1)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,mem_filter.mpr ⟨mem_byStep.mpr ⟨reg,rfl⟩,sz⟩⟩
  apply sum_le_sum
  intro d hd
  have pos : 0 < d := (mem_Icc.mp hd).1
  have old : (longProgressions F 5 d).card ≤ StarEarly.fee n 5 d := by
    have := step_capacity w (by decide : 2 ≤ 5) pos
    unfold StarEarly.fee
    omega
  unfold fee
  dsimp only
  split
  · split
    · split
      next h => exact through_cap w hm pos (through_step w hm many h)
      exact old
    exact old
  exact old

def pass (n k b : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+5+k+b ≤ n+(n-1)/4+UnequalHigh.pairCount (n-6))

def test (n low q : ℕ) : Bool :=
  pass n q (ADNine.longCost n 5) &&
  scan (fun i => pass n 30 (budget n (i+1) low q)) n

theorem from_test (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hm : W.card = 5) (hn : 16 ≤ n) {low q : ℕ} (ok : test n low q = true) :
    F.card ≤ szabo n := by
  rw [test,Bool.and_eq_true] at ok
  have short : (smallProgressions F 5).card ≤
      (smallProgressions F 4).card + (fours F).card := by
    apply count_union
    intro S hs
    obtain ⟨reg,size⟩ := mem_filter.mp hs
    rcases lt_or_ge S.card 4 with h|h
    · exact .inl (mem_filter.mpr ⟨reg,h⟩)
    exact .inr (mem_filter.mpr ⟨reg,by omega⟩)
  have g := ADNine.matching w r hk (by omega) (by omega)
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  rw [hm,show n-1-5 = n-6 by omega] at root
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  rcases le_or_gt (fours F).card q with few|many
  · have reg := ADNine.long_bound w (by decide : 2 ≤ 5)
    have price := ok.1
    rw [pass,decide_eq_true_eq,UnequalHigh.pair_eq] at price
    omega
  have reg := regular_bound w hm many low
  have total : (fours F).card ≤ 30 := by
    have h := ADNine.fixed w (by omega : 4 < W.card)
    rw [hm,show (4:ℕ).choose 2 = 6 by decide] at h
    exact h
  have loc := mem_board.mp w.point
  have price := scan_sound ok.2 (show c.toNat-1 < n by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ c.toNat by omega),pass,
    decide_eq_true_eq,UnequalHigh.pair_eq] at price
  omega

section
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

theorem paid94 : test 94 15 26 = true := by decide +kernel

theorem paid97 : test 97 15 24 = true := by decide +kernel

end

/-- With a five-point first avoider and a three-point second witness,
the direct estimate covers the six board sizes immediately below 100. -/
theorem five (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 94 ≤ n) (hu : n ≤ 99) (hm : W.card = 5) : F.card ≤ szabo n := by
  by_cases lo : n = 94
  · subst n
    exact from_test w r hk hm (by omega) paid94
  by_cases mid : n = 97
  · subst n
    exact from_test w r hk hm (by omega) paid97
  apply ADNine.of_test (k := 5) w r hk (by omega) (by omega) (by decide) (by omega)
  rw [hm]
  have boards : n = 95 ∨ n = 96 ∨ n = 98 ∨ n = 99 := by omega
  rcases boards with rfl|rfl|rfl|rfl <;> decide +kernel

end
end Conjectures.Erdos272.Middle.ADNineShort
