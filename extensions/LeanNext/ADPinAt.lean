module

public import LeanNext.ADPin

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular and
Lemma lem:pairs-graph. Refine the short-progression part of ADPin by
retaining the same pivot interval for every step and every size. With
one position per interval this uses the exact index counts. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPinAt
open Finset WorstPoint ReserveGrid
open ADMultiDirect (reach)
open ADPin (part)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h a b t d x span : ℕ} {c u : ℤ}

/-- The pivot has offset c-1 in [x,x+span). The largest possible left
and right margins bound the two ends of the allowed index interval.
Also impose the bound on their sum from the full board. -/
def cost (n a b x span t d : ℕ) :=
  min ((n-1)/d+2-t)
    (min (t-reach a b d) ((x+span-1)/d+1) - (t-1-(n-1-x)/d))

theorem index_bound (hc : c ∈ board n) (hd : 0 < d)
    (left : x ≤ (c-1).toNat) (right : (c-1).toNat < x+span) (t a b : ℕ) :
    (ADWidth.indices c n d t a b).card ≤ cost n a b x span t d := by
  have loc := mem_board.mp hc
  have hl : (c-1).toNat/d ≤ (x+span-1)/d := Nat.div_le_div_right (by omega)
  have hr : ((n:ℤ)-c).toNat/d ≤ (n-1-x)/d := Nat.div_le_div_right (by omega)
  refine le_min ((ADWidth.width hc hd t a b).trans (min_le_right _ _)) ?_
  rw [ADWidth.indices,Nat.card_Ico]
  omega

theorem unit_cost (hc : c ∈ board n) (hd : 0 < d) (t a b : ℕ) :
    cost n a b (c-1).toNat 1 t d = (ADWidth.indices c n d t a b).card := by
  have loc := mem_board.mp hc
  have h := (ADWidth.width hc hd t a b).trans (min_le_right _ _)
  rw [ADWidth.indices,Nat.card_Ico] at h
  rw [cost,show n-1-(c-1).toNat = ((n:ℤ)-c).toNat by omega,
    show (c-1).toNat+1-1 = (c-1).toNat by omega,ADWidth.indices,Nat.card_Ico]
  exact min_eq_right h

/-- The through index determines a fixed-step, fixed-size progression. -/
theorem step_indices (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (top : t < W.card) (d : ℕ) :
    (byStep (part F t) d).card ≤ (ADWidth.indices c n d t a b).card := by
  have info (S : Block) (hs : S ∈ byStep (part F t) d) : Line S d ∧ S.card = t ∧ S ∈ F := by
    obtain ⟨ht,step⟩ := mem_byStep.mp hs
    obtain ⟨reg,sz⟩ := mem_filter.mp ht
    exact ⟨byStep_line (F := F) Subset.rfl (mem_byStep.mpr ⟨reg,step⟩),sz,regular_sub _ reg⟩
  apply count_cert (fun (S : Block) (i : ℕ) => lo S + (i:ℤ)*d = c)
  · intro S hs
    obtain ⟨line,sz,hf⟩ := info S hs
    have hc : c ∈ S := by
      by_contra miss
      have := w.lower S (mem_avoids.mpr ⟨hf,miss⟩)
      omega
    exact ADWidth.index w hr ha hb hf line sz hc
  intro S hs T ht i _ cs ct
  obtain ⟨ls,ns,_⟩ := info S hs
  obtain ⟨lt,nt,_⟩ := info T ht
  have ws := ls.width
  have wt := lt.width
  rw [ns] at ws
  rw [nt] at wt
  exact ls.ext lt (by omega) (by omega)

def portion (n h a b x span t : ℕ) :=
  if 4 ≤ t then min (h*UnequalHigh.pairCount t)
    (ADFinal.total (cost n a b x span t) ((n-1)/(t-1))) else 0

theorem one_size (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (left : x ≤ (c-1).toNat) (right : (c-1).toNat < x+span)
    (lo : 4 ≤ t) (top : t < W.card) :
    (part F t).card ≤ portion n W.card a b x span t := by
  rw [portion,ite_eq_left lo,UnequalHigh.pair_eq,ADFinal.total_eq]
  refine le_min (ADNine.fixed w top) ?_
  refine le_trans (count_cover (B := Icc 1 ((n-1)/(t-1))) (byStep (part F t)) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    rw [sz] at width
    have bound : step S ≤ (n-1)/(t-1) := by
      apply (Nat.le_div_iff_mul_le (show 0 < t-1 by omega)).mpr
      rw [Nat.mul_comm]
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,bound⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  exact sum_le_sum (fun d hd => (step_indices w hr ha hb top d).trans
    (index_bound w.point (mem_Icc.mp hd).1 left right t a b))

def budget (n h a b x span : ℕ) :=
  ADFinal.total (portion n h a b x span) (h-1)

/-- Sum all the short sizes before taking the worst pivot. -/
theorem short (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (left : x ≤ (c-1).toNat) (right : (c-1).toNat < x+span) :
    (smallProgressions F W.card).card ≤ (smallProgressions F 4).card +
      budget n W.card a b x span := by
  let G := (smallProgressions F W.card).filter fun S => 4 ≤ S.card
  have pieces : (smallProgressions F W.card).card ≤ (smallProgressions F 4).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 4 with l|l
    · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hs).1,l⟩)
    exact .inr (mem_filter.mpr ⟨hs,l⟩)
  rw [budget,ADFinal.total_eq]
  refine pieces.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (count_cover (B := Icc 4 (W.card-1)) (part F) ?_) ?_
  · intro S hs
    obtain ⟨mem,sz⟩ := mem_filter.mp hs
    obtain ⟨reg,top⟩ := mem_filter.mp mem
    exact ⟨S.card,mem_Icc.mpr (by omega),mem_filter.mpr ⟨reg,rfl⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset
    (show Icc 4 (W.card-1) ⊆ Icc 1 (W.card-1) from
      fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega)))
  apply sum_le_sum
  intro t ht
  obtain ⟨lo,top⟩ := mem_Icc.mp ht
  exact one_size w hr ha hb left right lo (by omega)

def atOffset (n h a b span x : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+h+budget n h a b x span+ADNine.longCost n h ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h))

def testWidth (n h a b span : ℕ) : Bool :=
  let k := max 1 span
  scan (fun j => atOffset n h a b k (j*k)) ((n-1)/k+1)

theorem from_width (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (pass : testWidth n W.card a b span = true) : F.card ≤ szabo n := by
  let k := max 1 span
  let j := (c-1).toNat/k
  have hk' : 0 < k := le_max_left 1 span
  have loc := mem_board.mp w.point
  have hj : j < (n-1)/k+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show (c-1).toNat ≤ n-1 by omega))
  have left : j*k ≤ (c-1).toNat := Nat.div_mul_le_self _ _
  have right : (c-1).toNat < j*k+k := by
    by_contra! fail
    have h : j+1 ≤ (c-1).toNat/k :=
      (Nat.le_div_iff_mul_le hk').mpr (by rw [Nat.add_mul,Nat.one_mul]; exact fail)
    exact Nat.not_succ_le_self j h
  change scan (fun i => atOffset n W.card a b k (i*k)) ((n-1)/k+1) = true at pass
  have valid : atOffset n W.card a b k (j*k) = true :=
    scan_sound (f := fun i => atOffset n W.card a b k (i*k)) (i := j) pass hj
  rw [atOffset,decide_eq_true_eq,UnequalHigh.pair_eq] at valid
  have s := short w hr ha hb left right
  have t := ADNine.long_bound (k := W.card) w (by omega)
  have g := ADNine.matching w r hk hm room
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

def test (n h a b : ℕ) := testWidth n h a b 6

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (pass : test n W.card a b = true) : F.card ≤ szabo n :=
  from_width (span := 6) w hr r hk hm room ha hb pass

end
end Conjectures.Erdos272.Middle.ADPinAt
