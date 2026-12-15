module

public import LeanNext.ADWidth

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. At every size below the minimum avoider,
retain the cheaper of the index bound and the first contact bound.
Include triples directly in the graph bound by the matching alternative. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADPin
open Finset WorstPoint ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h a b t d : ℕ} {c u : ℤ}

def part (F : Family) (t : ℕ) := (regular F).filter fun S => S.card = t

def portion (n h a b t : ℕ) :=
  if 4 ≤ t then min (h*t.choose 2) (ADWidth.sizeCost n h a b t) else 0

theorem step_count (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (top : t < W.card) (hd : 0 < d) :
    (byStep (part F t) d).card ≤ ADWidth.cost n W.card a b t d := by
  have info (S : Block) (hs : S ∈ byStep (part F t) d) : Line S d ∧ S.card = t ∧ S ∈ F := by
    obtain ⟨ht,step⟩ := mem_byStep.mp hs
    obtain ⟨reg,sz⟩ := mem_filter.mp ht
    exact ⟨byStep_line (F := F) Subset.rfl (mem_byStep.mpr ⟨reg,step⟩),sz,regular_sub _ reg⟩
  rw [ADWidth.cost,ite_eq_right top.ne]
  refine le_trans ?_ (ADWidth.width w.point hd t a b)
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

theorem one_size (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (lo : 4 ≤ t) (top : t < W.card) :
    (part F t).card ≤ portion n W.card a b t := by
  rw [portion,ite_eq_left lo]
  refine le_min (ADNine.fixed w top) ?_
  rw [ADWidth.sizeCost,ite_eq_left (show 3 ≤ t by omega),ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 1 ((n-1)/(t-1))) (byStep (part F t)) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    rw [sz] at width
    have span : step S ≤ (n-1)/(t-1) := by
      apply (Nat.le_div_iff_mul_le (show 0 < t-1 by omega)).mpr
      rw [Nat.mul_comm]
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,span⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  exact sum_le_sum (fun _ hd => step_count w hr ha hb top (mem_Icc.mp hd).1)

theorem short (w : Witness F n c W) (hr : Right F c)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c) :
    (smallProgressions F W.card).card ≤ (smallProgressions F 4).card +
      ADFinal.total (portion n W.card a b) (W.card-1) := by
  let G := (smallProgressions F W.card).filter fun S => 4 ≤ S.card
  have cases' : (smallProgressions F W.card).card ≤ (smallProgressions F 4).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card 4 with l|l
    · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hs).1,l⟩)
    exact .inr (mem_filter.mpr ⟨hs,l⟩)
  rw [ADFinal.total_eq]
  refine cases'.trans (Nat.add_le_add_left ?_ _)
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
  exact one_size w hr ha hb lo (by omega)

def test (n h a b : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+h+ADFinal.total (portion n h a b) (h-1)+ADNine.longCost n h ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h))

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : a ∈ StarEarly.active F c) (hb : b ∈ StarEarly.active F c)
    (pass : test n W.card a b = true) : F.card ≤ szabo n := by
  rw [test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have s := short w hr ha hb
  have t := ADNine.long_bound (k := W.card) w (by omega)
  have g := ADNine.matching w r hk hm room
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADPin
