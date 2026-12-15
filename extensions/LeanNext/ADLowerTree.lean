module

public import LeanNext.ADTree

/-! Lower extension of the mask-tree argument. The graph threshold
satisfies the required strict quadratic inequality on every board:
(N+157)(N+133) - 576N = (N-143)^2 + 432. Use this in the middle
avoidance branch, retaining the same row and charge tests. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerTree
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph UnequalHigh
open ADDepth (Valid)
open ADDepthCharge (Can test testAt)
open ADTree (tree row feasible advance)
open StarIntervalTable (scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n g k M E fuel : ℕ} {c u : ℤ}
  {C : ℕ → ℕ} {leaf : ℕ → ℕ → Bool}

private theorem root_bound {N e : ℕ} (price : N*(N+157) < 24*e) :
    N*(N*(N-1)+e) < e*e := by
  have h : (N:ℤ)*((N:ℤ)+157) < 24*(e:ℤ) := by exact_mod_cast price
  have pos : 0 < 24*(e:ℤ) + (N:ℤ)*((N:ℤ)+157) - 24*(N:ℤ) := by
    nlinarith only [h,Int.natCast_nonneg N,sq_nonneg (N:ℤ)]
  have diff := mul_pos (sub_pos.mpr h) pos
  have sq := sq_nonneg ((N:ℤ)*((N:ℤ)-143))
  have strict : (N:ℤ)*((N:ℤ)*(N:ℤ)+(e:ℤ)) < (e:ℤ)*(e:ℤ) := by
    nlinarith only [diff,sq,sq_nonneg (N:ℤ)]
  have raw : N*(N*N+e) < e*e := by exact_mod_cast strict
  exact lt_of_le_of_lt (Nat.mul_le_mul_left N
    (Nat.add_le_add_right (Nat.mul_le_mul_left N (Nat.sub_le N 1)) e)) raw

theorem quadratic (n : ℕ) : quadraticTest n = true := by
  unfold quadraticTest
  apply decide_eq_true
  apply root_bound
  unfold edgeLimit
  omega

theorem priced_bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 3 < W.card)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 2 ≤ M)
    (checks : ADSharpHigh.Checks n W.card E M) : F.card ≤ szabo n := by
  obtain ⟨first,second,last⟩ := checks
  by_cases many : 2*M < (avoidRows F c).card
  · by_cases large : 3*M-2 < (avoidRows F c).card
    · have graph := CoverGraph.bounds w r hk high p hm
      exact ADWideGraph.finish w r hk charge graph.1 (ADWideGraph.saved w (graph.2 large).2) last
    have few : (triples F).card ≤ edgeLimit n := by
      have g := graph w r hk high
      by_contra! bad
      have ht : edgeLimit n + 1 ≤ (triples F).card := bad
      have quad := g.quadratic (crooked_covers w) p many (ht.trans (triples_le_edges w high g))
      rw [card_erase_of_mem w.point,card_board] at quad
      have test := quadratic n
      unfold quadraticTest at test
      exact (of_decide_eq_true test).not_ge quad
    exact ADWideGraph.finish w r hk charge (le_of_not_gt large)
      (ADWideGraph.saved w few) second
  have root := PairRay.rooted w.good w.inside w.point w.misses
  exact ADWideGraph.finish w r hk charge (le_of_not_gt many) (J := 2*(n-1-W.card).choose 2)
    (by omega) first

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (_hn : 80 ≤ n) (hu : n ≤ 299) (hm : 4 ≤ W.card)
    (room : g ≤ n) (v : Valid F c g k) (can : Can F n c g C)
    (p : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (ok : test C g k n W.card M = true) : F.card ≤ szabo n := by
  simp only [test,testAt,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact priced_bound w r hk hm
    (ADDepthCharge.charge w hr hu (by omega) room v can ok.2) p enough (ADSharpHigh.test_ok ok.1)

variable (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y) (hk : Y.card = 3)
  (hn : 80 ≤ n) (hu : n ≤ 299) (hm : 5 ≤ W.card)
  (p : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
  (can : ∀ g, 6 ≤ g → g ≤ 10 → Can F n c g C)
  (finish : ∀ g k, 6 ≤ g → g ≤ 10 → Valid F c g k → leaf g k = true → F.card ≤ szabo n)

include w hr r hk hn hu hm p enough can finish

private theorem of_paid (lo : 6 ≤ g) (top : g ≤ 10) (v : Valid F c g k)
    (ok : ADTree.paid C leaf n W.card M g k = true) : F.card ≤ szabo n := by
  simp only [ADTree.paid,feasible w hr v,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (bill|⟨_,pos,room,t,interval,pass⟩)|done
  · exact from_test w hr r hk hn hu (by omega) (by omega)
      v (can g lo top) p enough bill
  · obtain ⟨a,b⟩ := mem_Icc.mp interval
    exact ADDepthCount.from_test w hr r hk v pos hm room a b pass
  exact finish g k lo top v done

theorem of_tree (lo : 6 ≤ g) (top : g+fuel ≤ 10)
    (bound : k < 2^(g-1)+1) (v : Valid F c g k)
    (ok : tree C leaf n W.card M fuel g k = true) : F.card ≤ szabo n := by
  induction fuel generalizing k g with
  | zero =>
    rw [tree] at ok
    exact of_paid w hr r hk hn hu hm p enough can finish lo (by omega) v ok
  | succ f ih =>
    rw [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with done|⟨a,b⟩
    · exact of_paid w hr r hk hn hu hm p enough can finish lo (by omega) v done
    rcases advance (by omega) bound v with ⟨hi,vi⟩|⟨hi,vi⟩
    · exact ih (by omega : 6 ≤ g+1) (by omega) hi vi a
    exact ih (by omega : 6 ≤ g+1) (by omega) hi vi b

theorem of_row (ok : row C leaf n W.card M = true) : F.card ≤ szabo n := by
  obtain ⟨k,hk',v⟩ := ADDepth.classify F c 6
  exact of_tree w hr r hk hn hu hm p enough can finish (by decide : 6 ≤ 6)
    (by decide : 6+4 ≤ 10) hk' v (scan_sound ok hk')

end
end Conjectures.Erdos272.Middle.ADLowerTree
