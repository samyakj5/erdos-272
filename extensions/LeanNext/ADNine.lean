module

public import LeanNext.ADFinal

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. With a variable length cutoff, charge a
short regular member through the pivot to its contact with the first
avoider. Treat triples separately by the matching alternative. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADNine
open Finset WorstPoint CoverGraph UnequalHigh
open scoped BigOperators Classical
noncomputable section

variable {n h k : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

theorem fixed (w : Witness F n c W) (small : k < W.card) :
    ((regular F).filter fun S => S.card = k).card ≤ W.card*k.choose 2 := by
  let G := (regular F).filter fun S => S.card = k
  have star : Star G c := by
    intro S hs
    obtain ⟨hr,hk⟩ := mem_filter.mp hs
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨regular_sub _ hr,h⟩)
    omega
  obtain ⟨hw,miss⟩ := mem_avoids.mp w.misses
  refine count_cover_le (through G) ?_ (k.choose 2) ?_
  · intro S hs
    obtain ⟨x,hx,hxs⟩ := w.good.hits hw (regular_sub _ (mem_filter.mp hs).1)
      (w.good.ne w.many hw)
    exact ⟨x,hx,mem_through.mpr ⟨hs,hxs⟩⟩
  intro x hx
  have ne : c ≠ x := fun e => miss (e ▸ hx)
  have a : Star (through G x) c := star.sub (through_sub G x)
  have b := star_through G x
  have ap : ∀ S ∈ through G x, AP S := fun _ hs =>
    (mem_regular.mp (mem_filter.mp (mem_through.mp hs).1).1).2.1
  have size : ∀ S ∈ through G x, S.card = k := fun _ hs =>
    (mem_filter.mp (mem_through.mp hs).1).2
  rcases lt_or_gt_of_ne ne with h|h
  · exact short_fixed h a b ap size
  exact short_fixed h b a ap size

theorem short_bound (w : Witness F n c W) (lo : 4 ≤ k) (hi : k ≤ W.card) :
    (smallProgressions F k).card ≤
      (smallProgressions F 4).card + W.card*(k.choose 3-4) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k+1 = 4
    · rw [eq]
      exact Nat.le_add_right _ _
    have hprev := ih (by omega) (by omega)
    have hnext : (smallProgressions F (k+1)).card ≤ (smallProgressions F k).card +
        ((regular F).filter fun S => S.card = k).card := by
      apply count_union
      intro S hs
      obtain ⟨hr,hk⟩ := mem_filter.mp hs
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he|he
      · exact .inr (mem_filter.mpr ⟨hr,he⟩)
      exact .inl (mem_filter.mpr ⟨hr,he⟩)
    have enough : 4 ≤ k.choose 3 :=
      (show 4 ≤ (4:ℕ).choose 3 by decide).trans (Nat.choose_le_choose 3 (by omega))
    have eq' : (k+1).choose 3-4 = k.choose 2 + (k.choose 3-4) := by
      rw [Nat.choose_succ_succ]
      change k.choose 2+k.choose 3-4 = k.choose 2+(k.choose 3-4)
      omega
    rw [eq',Nat.mul_add]
    have fixedk := fixed (k := k) w (by omega)
    omega

def longCost (n k : ℕ) := ADFinal.total (StarEarly.fee n k) ((n-1)/(k-1))

theorem long_bound (w : Witness F n c W) (lo : 2 ≤ k) :
    (regular F).card ≤ (smallProgressions F k).card + longCost n k := by
  let G := (regular F).filter fun S => k ≤ S.card
  have split : (regular F).card ≤ (smallProgressions F k).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card k with h|h
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  refine split.trans (Nat.add_le_add_left ?_ _)
  rw [longCost,ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 1 ((n-1)/(k-1))) (longProgressions F k) ?_) ?_
  · intro S hs
    obtain ⟨hr,hsize⟩ := mem_filter.mp hs
    have line := (mem_regular.mp hr).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ hr))).2.2
    have top : step S ≤ (n-1)/(k-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      rw [Nat.mul_comm]
      have := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right hsize 1)
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,top⟩,
      mem_filter.mpr ⟨mem_byStep.mpr ⟨hr,rfl⟩,hsize⟩⟩
  apply sum_le_sum
  intro d hd
  have h := step_capacity w lo (show 0 < d from (mem_Icc.mp hd).1)
  unfold StarEarly.fee
  omega

theorem matching (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (room : 2*W.card+6 ≤ n) :
    (avoidRows F c).card + (smallProgressions F 4).card ≤ 4*(n-4)-4 + W.card := by
  have p := CoreDivisors.price_lt w high
  obtain ⟨lim,matchCase⟩ := CoverGraph.bounds w r hk (by omega) p (by omega)
  by_cases large : 3*(n-4)-2 < (avoidRows F c).card
  · have g := graph w r hk (by omega)
    have h := (UnequalEnd.all_triples w (by omega) g).trans
      (g.matching_card (matchCase large).1 (avoider_cover w w.misses))
    omega
  have h := UnequalEnd.regular_triples w (by omega)
  omega

def test (n h k : ℕ) : Bool :=
  decide (1+longCost n k+h+h*(k.choose 3-4)+(4*(n-4)-4) ≤
    n+(n-1)/4+pairCount (n-1-h))

theorem of_test (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (room : 2*W.card+6 ≤ n) (lo : 4 ≤ k) (hi : k ≤ W.card)
    (pass : test n W.card k = true) : F.card ≤ szabo n := by
  have h1 := short_bound w lo hi
  have h2 := long_bound (k := k) w (by omega)
  have h3 := matching w r hk high room
  have h4 := UnequalHigh.partition w r hk
  have h5 := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  rw [test,decide_eq_true_eq,pair_eq] at pass
  unfold szabo
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
private theorem block : ∀ i ∈ range 10, test (150+i) 9 6 = true := by decide +kernel

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 150 ≤ n) (hu : n ≤ 159) (hm : W.card = 9) : F.card ≤ szabo n := by
  have pass := block (n-150) (mem_range.mpr (by omega))
  rw [show 150+(n-150)=n by omega,← hm] at pass
  exact of_test w r hk (by omega) (by omega) (by omega) (by omega) pass

end
end Conjectures.Erdos272.Middle.ADNine
