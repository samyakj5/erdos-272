module

public import LeanNext.PriceLink
public import LeanNext.TripleEnd

/-! An elementary subrange of paper/tex/pairs.tex, Proposition prop:pairs-long.
Use the matching alternative of Lemma lem:pairs-graph on all triples.
For the other alternative, each point of the cover lies in at most three
regular triples through the centre. This allows the length-four version
of eq:pairs-regular in both cases, without the clipped divisor table. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalEnd
open Finset WorstPoint CoverGraph
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {S B Y : Block} {n d H : ℕ} {c u x : ℤ}

/-- The third point is beyond either endpoint or at the midpoint. -/
def completions (c x : ℤ) : Family :=
  ({2*c-x, 2*x-c, (c+x)/2} : Block).image (fun y => ({c,x,y} : Block))

theorem completions_le (c x : ℤ) : (completions c x).card ≤ 3 := by
  unfold completions
  refine card_image_le.trans ((card_insert_le ..).trans ?_)
  have h := card_insert_le (2*x-c) ({(c+x)/2} : Block)
  rw [card_singleton] at h
  omega

set_option maxHeartbeats 500000 in
theorem completion (line : Line S d) (size : S.card = 3)
    (hc : c ∈ S) (hx : x ∈ S) (cx : c ≠ x) : S ∈ completions c x := by
  have hei : x ∈ S.erase c := mem_erase.mpr ⟨cx.symm,hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((S.erase c).erase x).card by
    rw [card_erase_of_mem hei, card_erase_of_mem hc, size]
    decide)
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨yc,hy⟩ := mem_erase.mp hy
  have eq : ({c,x,y} : Block) = S := by
    apply eq_of_subset_of_card_le (insert_subset hc (insert_subset hx (singleton_subset_iff.mpr hy)))
    simp [size,cx,yc.symm,yx.symm]
  have width : hi S - lo S = 2 * (d : ℤ) := by
    have h := line.width
    rw [size] at h
    norm_num at h
    exact h
  have loc (z : ℤ) (hz : z ∈ S) : z = lo S ∨ z = lo S + (d : ℤ) ∨ z = hi S := by
    have hl := lo_le hz
    have hr := le_hi hz
    by_cases low : z = lo S
    · exact .inl low
    by_cases top : z = hi S
    · exact .inr (.inr top)
    have := line.sep (lo_mem line.ne) hz (by omega)
    have := line.sep hz (hi_mem line.ne) (by omega)
    omega
  refine mem_image.mpr ⟨y,?_,eq⟩
  simp only [mem_insert,mem_singleton]
  have := loc c hc
  have := loc x hx
  have := loc y hy
  omega

theorem regular_triples (w : Witness F n c B) (high : 3 < B.card) :
    (smallProgressions F 4).card ≤ 3 * B.card := by
  rw [Nat.mul_comm]
  refine count_cover_le (completions c) ?_ 3 (fun x _ => completions_le c x)
  intro S hs
  obtain ⟨hr,hl⟩ := mem_filter.mp hs
  obtain ⟨hf,ap,h3⟩ := mem_regular.mp hr
  have hc := through_c w high hf (by omega)
  obtain ⟨hb,miss⟩ := mem_avoids.mp w.misses
  obtain ⟨x,hx,hxs⟩ := w.good.hits hb hf (w.good.ne w.many hb)
  exact ⟨x,hx,completion ap.line (by omega) hc hxs (fun h => miss (h ▸ hx))⟩

/-- The graph counts the regular and crooked triples together. -/
theorem all_triples (w : Witness F n c B) (high : 3 < B.card)
    (g : Graph ((board n).erase c) (adj F n c)) :
    (triples F).card + (smallProgressions F 4).card ≤
      (edges ((board n).erase c) (adj F n c)).card := by
  have dis : Disjoint (triples F) (smallProgressions F 4) := by
    apply disjoint_left.mpr
    intro S ht hr
    exact (mem_crooked.mp (mem_filter.mp ht).1).2 (mem_regular.mp (mem_filter.mp hr).1).2.1
  rw [← card_union_of_disjoint dis]
  have sub : triples F ∪ smallProgressions F 4 ⊆
      (edges ((board n).erase c) (adj F n c)).image (fun P => insert c P) := by
    intro T ht
    have hf : T ∈ F ∧ T.card = 3 := by
      rcases mem_union.mp ht with hs | hs
      · obtain ⟨hc,h3⟩ := mem_filter.mp hs
        exact ⟨(mem_crooked.mp hc).1,h3⟩
      obtain ⟨hr,hl⟩ := mem_filter.mp hs
      obtain ⟨hF,_,h3⟩ := mem_regular.mp hr
      exact ⟨hF,by omega⟩
    have hc := through_c w high hf.1 hf.2.le
    refine mem_image.mpr ⟨T.erase c,?_,insert_erase hc⟩
    have hcard : (T.erase c).card = 2 := by rw [card_erase_of_mem hc,hf.2]
    obtain ⟨a,b,ab,hpair⟩ := card_eq_two.mp hcard
    have hs : ({a,b} : Block) ⊆ (board n).erase c := by
      rw [← hpair]
      intro z hz
      obtain ⟨ne,hz'⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨ne,w.inside hf.1 hz'⟩
    rw [hpair]
    exact g.edge_mem (a := a) (b := b)
      ⟨hs (by simp),hs (by simp),ab,T,hf.1,hc,by simp [hpair]⟩
  exact (card_le_card sub).trans card_image_le

/-- Strengthen CoverGraph.triple_quadratic to include every regular triple.
This also supplies the all-triples variant in Section sec:pairs-pivot. -/
theorem all_quadratic (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (large : 2*(n-3) < (avoidRows F c).card) :
    let t := (triples F).card + (smallProgressions F 4).card
    (2*t)*(2*t) ≤ (n-1) * ((n-1) * (n-1-1) + 2*t) := by
  have g := graph w r hk high
  have h := g.quadratic (crooked_covers w) (PriceLink.universal_price w high.le)
    large (all_triples w high g)
  rw [card_erase_of_mem w.point,card_board] at h
  exact h

/-- Below the matching threshold the additional M−2 available positions
pay for the difference between 3h regular triples and h regular triples. -/
theorem graph_price (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (room : 2*B.card + 5 ≤ n) :
    (avoidRows F c).card + (smallProgressions F 4).card ≤ 4*(n-3)-4 + B.card := by
  have p := PriceLink.universal_price w high.le
  obtain ⟨lim,matchCase⟩ := CoverGraph.bounds w r hk high p (by omega)
  by_cases large : 3*(n-3)-2 < (avoidRows F c).card
  · have g := graph w r hk high
    have h := (all_triples w high g).trans
      (g.matching_card (matchCase large).1 (avoider_cover w w.misses))
    omega
  have h := regular_triples w high
  omega

def costStep (m d : ℕ) : ℕ := capacity 4 (m/d) / 4

def costPrefix (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => costPrefix m j + costStep m (j+1)

def cost (n : ℕ) := costPrefix (n-1) ((n-1)/3)

theorem prefix_eq (m j : ℕ) :
    costPrefix m j = ∑ d ∈ Icc 1 j, costStep m d := by
  induction j with
  | zero => simp [costPrefix]
  | succ j ih => rw [sum_Icc_succ_top (by omega),costPrefix,ih]

/-- Count all length-four and longer progressions, including step one,
with a separate floor on each grid. -/
theorem long_price (w : Witness F n c B) :
    (regular F).card ≤ (smallProgressions F 4).card + cost n := by
  let G := (regular F).filter (fun S => 4 ≤ S.card)
  have split : (regular F).card ≤ (smallProgressions F 4).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 4 with h | h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  refine split.trans (Nat.add_le_add_left ?_ _)
  unfold cost
  rw [prefix_eq]
  have cover : G.card ≤ ∑ d ∈ Icc 1 ((n-1)/3), (longProgressions F 4 d).card := by
    apply count_cover (longProgressions F 4)
    intro S hS
    obtain ⟨hs,size⟩ := mem_filter.mp hS
    have line := (mem_regular.mp hs).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ hs))).2.2
    have top : step S ≤ (n-1)/3 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (show 3 ≤ S.card-1 by omega)
      omega
    exact ⟨step S, mem_Icc.mpr ⟨line.pos, top⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hs,rfl⟩,size⟩⟩
  refine cover.trans (sum_le_sum fun d hd => ?_)
  have h := step_capacity w (show 2 ≤ 4 by decide) (show 0 < d from (mem_Icc.mp hd).1)
  unfold costStep
  omega

/-- Any valid height cap can be used. No numerical restriction on the
ambient board is required by this inequality. -/
theorem family_price (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (room : 2*B.card + 5 ≤ n) (hh : B.card ≤ H) :
    F.card + (n-1-H).choose 2 ≤
      1 + min (TripleEnd.apCost n) (cost n + H) + (4*(n-3)-4) + (n-1).choose 2 := by
  have hg := graph_price w r hk high room
  have hl := long_price w
  have ha := TripleEnd.regular_price w
  have hu := (CoverGraph.bounds w r hk high (PriceLink.universal_price w high.le) (by omega)).1
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have hm := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-B.card by omega)
  have ht := (TwoPairs.three_le_second_iff w r).mp hk.ge
  have hd := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext S
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq] at hd
  omega

/-- The sufficient comparison after cancelling the off-centre pair count. -/
def comparison (n h : ℕ) : Bool :=
  let j := n-1-h
  decide (2 * (1 + cost n + h + (4*(n-3)-4)) + j ≤ 2 * (n + (n-1)/4) + j*j)

theorem of_comparison (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (room : 2*B.card + 5 ≤ n) (hh : B.card ≤ H)
    (test : comparison n H = true) : F.card ≤ szabo n := by
  have hp := family_price w r hk high room hh
  have hmin := min_le_right (TripleEnd.apCost n) (cost n + H)
  have hb := base_decomp w.point
  rw [links_card w.point,card_board] at hb
  have hc := pairs_card (board (n-1-H))
  rw [card_pairs,card_board] at hc
  unfold comparison at test
  have ht := of_decide_eq_true test
  unfold szabo
  omega

def heightCap (n : ℕ) : ℕ := 4 + (n-92)/12

def checks (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => comparison (start+j) (heightCap (start+j)) && checks start j

theorem checks_sound {start j : ℕ} (h : checks start j = true)
    (hl : start ≤ n) (hu : n < start+j) : comparison n (heightCap n) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [checks,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : n ≤ start+j) with he | he
    · subst n
      exact h.1
    exact ih h.2 he

section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem checks92 : checks 92 58 = true := by decide +kernel
theorem checks150 : checks 150 50 = true := by decide +kernel
theorem checks200 : checks 200 50 = true := by decide +kernel
theorem checks250 : checks 250 50 = true := by decide +kernel

end

theorem checked (hn : 92 ≤ n) (hu : n ≤ 299) : comparison n (heightCap n) = true := by
  by_cases h1 : n < 150
  · exact checks_sound checks92 hn h1
  by_cases h2 : n < 200
  · exact checks_sound checks150 (by omega) h2
  by_cases h3 : n < 250
  · exact checks_sound checks200 (by omega) h3
  exact checks_sound checks250 (by omega) (by omega)

/-- Proposition prop:pairs-long for k = 3 and 4 ≤ h ≤ 4 + ⌊(n−92)/12⌋. -/
theorem unequal_three (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (hh : B.card ≤ 4 + (n-92)/12)
    (hn : 92 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n :=
  of_comparison w r hk high (by omega) hh (checked hn hu)

theorem height_four (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hh : B.card = 4) (hn : 92 ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n :=
  unequal_three w r hk (by omega) (by omega) hn hu

end
end Conjectures.Erdos272.Middle.UnequalEnd
