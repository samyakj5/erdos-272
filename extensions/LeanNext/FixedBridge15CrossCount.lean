module

public import LeanNext.FixedBridge15CrossPairs
public import LeanNext.FixedBridge16Top

/-!
Savings for the one-label bill of Section lg:one, applicable from
threshold fifteen. A family with second occurrences on the smaller
steps and first occurrences on the larger ones must miss most of
one position in each tested pair. The final pair only enters when
the twentieth step is billed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Cross
open Finset CloseRows ShortBound WorstPoint
open FixedBridgeCross (part loss₁ first second)
open scoped BigOperators Classical
noncomputable section

variable {n k d : ℕ} {A G F : Family} {W : Block} {a c : ℤ}

def loss₂ (n k : ℕ) (G : Family) (d : ℕ) :=
  FixedBridgeTiers.second n k d n - (second n d G).card

theorem step_price (w : Witness F n c W) (top : W.card ≤ 21) (sub : G ⊆ F)
    (l : Data n k A G a) (hk : 6 ≤ k) (hd : 0 < d) :
    (atStep G 1 d).card + loss₁ n G d + loss₂ n k G d ≤
      FixedBridgeTiers.stepCost n k d n := by
  have base (X : Block) (hx : X ∈ atStep G 1 d) : fringe X ⊆ first n d G := by
    intro z hz
    exact mem_filter.mpr ⟨w.inside (sub (part hx)) (mem_sdiff.mp hz).1,X,hx,hz⟩
  have again (x r : ℤ) (many : 2 ≤ (fans (column (atStep G 1 d) d r) x).card) :
      x ∈ second n d G := by
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (fans (column (atStep G 1 d) d r) x).card by omega)
    obtain ⟨sm,sx⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨(mem_filter.mp (base _ (column_sub _ _ _ sm) sx)).1,r,many⟩
  have price := FixedBridgeTiers.counted w top sub l hk hd base again
  have v : (first n d G).card ≤ n := (card_filter_le ..).trans_eq (card_board n)
  have u : (second n d G).card ≤ FixedBridgeTiers.second n k d n := by
    rw [FixedBridgeTiers.second]
    split
    · exact (card_filter_le ..).trans_eq (card_board n)
    next no =>
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨_,r,many⟩ := mem_filter.mp hz
      have h := l.make (by omega : 3*1+2 ≤ k) hd
      have label := SmallBridgeFans.repeat_mark (j := 1) l h part hk r many
      rw [SevenBridge.marks,ite_eq_right no] at label
      exact notMem_empty z label
  unfold loss₁ loss₂ FixedBridgeTiers.stepCost
  omega

def saving (n m : ℕ) := if 20 ≤ m then 6*(n-3) else 5*(n-3)

private theorem pick {m : ℕ} (f g : ℕ → ℕ) (hm : 18 ≤ m)
    (p5 : n ≤ f 5 + g 10 + 3) (p6 : n ≤ g 6 + f 12 + 3)
    (p7 : n ≤ g 7 + f 14 + 3) (p8 : n ≤ f 8 + f 16 + 3)
    (p9 : n ≤ f 9 + f 18 + 3) (p10 : n ≤ f 10 + f 20 + 3) :
    saving n m ≤ (∑ d ∈ Icc 1 m, f d) + (∑ d ∈ Icc 1 m, g d) := by
  have inc : Icc 1 18 ⊆ Icc 1 m := Icc_subset_Icc le_rfl hm
  have y : (∑ d ∈ ({6,7,10} : Finset ℕ), g d) ≤
      ∑ d ∈ Icc 1 m, g d := sum_le_sum_of_subset
      ((show ({6,7,10} : Finset ℕ) ⊆ Icc 1 18 by decide).trans inc)
  rw [saving]
  split
  next top =>
    have inc' : Icc 1 20 ⊆ Icc 1 m := Icc_subset_Icc le_rfl top
    have x : (∑ d ∈ ({5,8,9,10,12,14,16,18,20} : Finset ℕ), f d) ≤
        ∑ d ∈ Icc 1 m, f d := sum_le_sum_of_subset
        ((show ({5,8,9,10,12,14,16,18,20} : Finset ℕ) ⊆ Icc 1 20 by decide).trans inc')
    simp at x y
    omega
  have x : (∑ d ∈ ({5,8,9,12,14,16,18} : Finset ℕ), f d) ≤
      ∑ d ∈ Icc 1 m, f d := sum_le_sum_of_subset
      ((show ({5,8,9,12,14,16,18} : Finset ℕ) ⊆ Icc 1 18 by decide).trans inc)
  simp at x y
  omega

theorem six (l : Data n 15 A G a) (hn : 234 ≤ n) (hu : n ≤ 279) :
    saving n (n/13) ≤ (∑ d ∈ Icc 1 (n/13), loss₁ n G d) +
      (∑ d ∈ Icc 1 (n/13), loss₂ n 15 G d) := by
  have ordinary (i : ℕ) (hi : 8 ≤ i) :
      n ≤ loss₁ n G i + loss₁ n G (2*i) + 3 := by
    have lim : n/(2*i) ≤ n/16 := Nat.div_le_div_left (by omega) (by omega)
    have cost : (first n i G).card + (first n (2*i) G).card ≤ n + 3 :=
      pair l (by decide) (by omega : 0 < i) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper =>
          no_single l (by decide) (by omega : 0 < i) (by omega) lower upper)
    unfold loss₁
    omega
  have grid : 10 ≤ SevenBridge.limit n 15 1 := by
    change 10 ≤ n/23
    omega
  have early (i : ℕ) (hi : 6 ≤ i) (top : i ≤ 10) :
      n ≤ loss₂ n 15 G i + loss₁ n G (2*i) + 3 := by
    have lim : n/(2*i) ≤ n/12 := Nat.div_le_div_left (by omega) (by omega)
    have cost : (second n i G).card + (first n (2*i) G).card ≤ n + 3 :=
      pair l (by decide) (by omega : 0 < i) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper =>
          no_low l (by decide) (by omega : 0 < i) (by omega) lower upper)
    rw [loss₂,loss₁,FixedBridgeTiers.second,ite_eq_left (top.trans grid)]
    omega
  have late : n ≤ loss₁ n G 5 + loss₂ n 15 G 10 + 3 := by
    have cost : (first n 5 G).card + (second n 10 G).card ≤ n + 3 :=
      pair l (by decide) (by decide : 0 < 5) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper =>
          no_high l (by decide) (by decide : 0 < 5) (by omega) lower upper)
    rw [loss₂,loss₁,FixedBridgeTiers.second,ite_eq_left grid]
    omega
  exact pick _ _ (by omega : 18 ≤ n/13) late (early 6 (by decide) (by decide))
    (early 7 (by decide) (by decide)) (ordinary 8 (by decide)) (ordinary 9 (by decide))
    (ordinary 10 (by decide))

theorem count (w : Witness F n c W) (top : W.card ≤ 21) (hn : 234 ≤ n) (hu : n ≤ 279)
    (sub : G ⊆ F) (bad : ∀ X ∈ G, ¬ AP X) (big : ∀ X ∈ G, 15 ≤ X.card) :
    (near G 1).card ≤ FixedBridgeTiers.total n 15 - saving n (n/13) := by
  obtain ⟨a,l⟩ := FixedBridgeTiers.data w sub bad big
  have cover := l.range_cover (by decide : 3*1+2 ≤ 15)
  rw [FixedBridgeTiers.sum_steps (fun d => (atStep G 1 d).card),ADFinal.total_eq] at cover
  change (near G 1).card ≤ ∑ d ∈ Icc 1 (n/13), (atStep G 1 d).card at cover
  have bound := six l hn hu
  have price := sum_le_sum (s := Icc 1 (n/13))
    (fun d hd => step_price w top sub l (by decide) (mem_Icc.mp hd).1)
  rw [sum_add_distrib,sum_add_distrib] at price
  rw [FixedBridgeTiers.total,ADFinal.total_eq]
  change (near G 1).card ≤
    (∑ d ∈ Icc 1 (n/13), FixedBridgeTiers.stepCost n 15 d n) - saving n (n/13)
  omega

end
end Conjectures.Erdos272.Middle.FixedBridge15Cross
