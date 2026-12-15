module

public import LeanNext.FixedBridgeCrossPairs
public import LeanNext.FixedBridge16Price
public import LeanNext.SevenBridgeMixed

/-!
For the one-label bill of Section lg:one, pair the first position of
step five with the second position of step ten. Pair the second
positions of steps six and seven with the first positions at twice
these steps. Pair first positions at steps eight through ten with
first positions at their doubles. Each position is charged at most once.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeCross
open Finset CloseRows ShortBound WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {A G F : Family} {V U W : Block} {a c : ℤ}

private theorem pair (l : Data n 16 A G a) (hd : 0 < d)
    (v : V ⊆ board n) (u : U ⊆ board n)
    (no : ∀ ⦃z⦄, z ∈ V → z ∈ U → ¬ compatible G d z) :
    V.card + U.card ≤ n + 12 := by
  have mixed : (V ∩ U).card ≤ 12 := by
    apply SevenBridgeMixed.bound l (by decide) hd
    intro z hz
    by_contra bad
    apply no (mem_inter.mp hz).1 (mem_inter.mp hz).2
    intro X hx zx Y hy zy
    by_contra ne
    exact bad ⟨X,hx,zx,Y,hy,zy,ne⟩
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add ((card_le_card (union_subset v u)).trans_eq (card_board n)) mixed

def loss₁ (n : ℕ) (G : Family) (d : ℕ) := n - (first n d G).card

def loss₂ (n : ℕ) (G : Family) (d : ℕ) :=
  FixedBridgeTiers.second n 16 d n - (second n d G).card

theorem step_price (w : Witness F n c W) (top : W.card ≤ 21) (sub : G ⊆ F)
    (l : Data n 16 A G a) (hd : 0 < d) :
    (atStep G 1 d).card + loss₁ n G d + loss₂ n G d ≤
      FixedBridgeTiers.stepCost n 16 d n := by
  have base (X : Block) (hx : X ∈ atStep G 1 d) : fringe X ⊆ first n d G := by
    intro z hz
    exact mem_filter.mpr ⟨w.inside (sub (part hx)) (mem_sdiff.mp hz).1,X,hx,hz⟩
  have again (x r : ℤ) (many : 2 ≤ (fans (column (atStep G 1 d) d r) x).card) :
      x ∈ second n d G := by
    obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (fans (column (atStep G 1 d) d r) x).card by omega)
    obtain ⟨sm,sx⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨(mem_filter.mp (base _ (column_sub _ _ _ sm) sx)).1,r,many⟩
  have price := FixedBridgeTiers.counted w top sub l (by decide) hd base again
  have v : (first n d G).card ≤ n := (card_filter_le ..).trans_eq (card_board n)
  have u : (second n d G).card ≤ FixedBridgeTiers.second n 16 d n := by
    rw [FixedBridgeTiers.second]
    split
    · exact (card_filter_le ..).trans_eq (card_board n)
    next no =>
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨_,r,many⟩ := mem_filter.mp hz
      have h := l.make (by decide : 3*1+2 ≤ 16) hd
      have label := SmallBridgeFans.repeat_mark (j := 1) l h part (by decide) r many
      rw [SevenBridge.marks,ite_eq_right no] at label
      exact notMem_empty z label
  unfold loss₁ loss₂ FixedBridgeTiers.stepCost
  omega

private theorem pick {m : ℕ} (f g : ℕ → ℕ) (hm : 20 ≤ m)
    (p5 : n ≤ f 5 + g 10 + 12) (p6 : n ≤ g 6 + f 12 + 12)
    (p7 : n ≤ g 7 + f 14 + 12) (p8 : n ≤ f 8 + f 16 + 12)
    (p9 : n ≤ f 9 + f 18 + 12) (p10 : n ≤ f 10 + f 20 + 12) :
    6*(n-12) ≤ (∑ d ∈ Icc 1 m, f d) + (∑ d ∈ Icc 1 m, g d) := by
  have inc : Icc 1 20 ⊆ Icc 1 m := Icc_subset_Icc le_rfl hm
  have x : (∑ d ∈ ({5,8,9,10,12,14,16,18,20} : Finset ℕ), f d) ≤
      ∑ d ∈ Icc 1 m, f d := sum_le_sum_of_subset
      ((show ({5,8,9,10,12,14,16,18,20} : Finset ℕ) ⊆ Icc 1 20 by decide).trans inc)
  have y : (∑ d ∈ ({6,7,10} : Finset ℕ), g d) ≤
      ∑ d ∈ Icc 1 m, g d := sum_le_sum_of_subset
      ((show ({6,7,10} : Finset ℕ) ⊆ Icc 1 20 by decide).trans inc)
  simp at x y
  omega

theorem six (l : Data n 16 A G a) (hn : 285 ≤ n) (hu : n ≤ 299) :
    6*(n-12) ≤ (∑ d ∈ Icc 1 (n/14), loss₁ n G d) +
      (∑ d ∈ Icc 1 (n/14), loss₂ n G d) := by
  have ordinary (i : ℕ) (hi : 8 ≤ i) :
      n ≤ loss₁ n G i + loss₁ n G (2*i) + 12 := by
    have cost : (first n i G).card + (first n (2*i) G).card ≤ n + 12 :=
      pair l (by omega : 0 < i) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper => no_single l hu hi lower upper)
    unfold loss₁
    omega
  have grid : 10 ≤ SevenBridge.limit n 16 1 := by
    change 10 ≤ n/25
    omega
  have early (i : ℕ) (hi : 6 ≤ i) (top : i ≤ 10) :
      n ≤ loss₂ n G i + loss₁ n G (2*i) + 12 := by
    have cost : (second n i G).card + (first n (2*i) G).card ≤ n + 12 :=
      pair l (by omega : 0 < i) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper => no_low l hu hi lower upper)
    rw [loss₂,loss₁,FixedBridgeTiers.second,ite_eq_left (top.trans grid)]
    omega
  have late : n ≤ loss₁ n G 5 + loss₂ n G 10 + 12 := by
    have cost : (first n 5 G).card + (second n 10 G).card ≤ n + 12 :=
      pair l (by decide : 0 < 5) (filter_subset ..) (filter_subset ..)
        (fun _ lower upper => no_high l hu (by decide : 5 ≤ 5) lower upper)
    rw [loss₂,loss₁,FixedBridgeTiers.second,ite_eq_left grid]
    omega
  exact pick _ _ (by omega : 20 ≤ n/14) late (early 6 (by decide) (by decide))
    (early 7 (by decide) (by decide)) (ordinary 8 (by decide)) (ordinary 9 (by decide))
    (ordinary 10 (by decide))

theorem count (w : Witness F n c W) (top : W.card ≤ 21) (hn : 285 ≤ n) (hu : n ≤ 299)
    (sub : G ⊆ F) (bad : ∀ X ∈ G, ¬ AP X) (big : ∀ X ∈ G, 16 ≤ X.card) :
    (near G 1).card ≤ FixedBridgeTiers.total n 16 - 6*(n-12) := by
  obtain ⟨a,l⟩ := FixedBridgeTiers.data w sub bad big
  have cover := l.range_cover (by decide : 3*1+2 ≤ 16)
  rw [FixedBridgeTiers.sum_steps (fun d => (atStep G 1 d).card),ADFinal.total_eq] at cover
  change (near G 1).card ≤ ∑ d ∈ Icc 1 (n/14), (atStep G 1 d).card at cover
  have bound := six l hn hu
  have price := sum_le_sum (s := Icc 1 (n/14))
    (fun d hd => step_price w top sub l (mem_Icc.mp hd).1)
  rw [sum_add_distrib,sum_add_distrib] at price
  rw [FixedBridgeTiers.total,ADFinal.total_eq]
  change (near G 1).card ≤
    (∑ d ∈ Icc 1 (n/14), FixedBridgeTiers.stepCost n 16 d n) - 6*(n-12)
  omega

end
end Conjectures.Erdos272.Middle.FixedBridgeCross

namespace Conjectures.Erdos272.Middle.FixedBridge16Top
open WorstPoint
noncomputable section

variable {n : ℕ} {F : Family} {W Y : Block} {c x : ℤ}

theorem upper (w : Witness F n c W) (r : Second F c x Y)
    (hn : 285 ≤ n) (hu : n ≤ 299) (hk : 16 ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases top : W.card ≤ 21
  · have raw := FixedBridgeCross.count w top hn hu (FixedBridge.sub F c 16)
      (FixedBridge.bad F c 16) (FixedBridge.large w r hk)
    exact FixedBridge16Price.conclude w r hn hu hk top raw
  exact FixedBridge16.high w r (by omega) hu hk top

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : FixedBridge16.threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases small : n ≤ 284
  · exact FixedBridge16.bound w r hn small hk
  have eq : FixedBridge16.threshold n = 16 := by
    unfold FixedBridge16.threshold FixedBridgeThirdRange.threshold
    split_ifs <;> omega
  exact upper w r (by omega) hu (eq ▸ hk)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : 16 ≤ Y.card) :
    F.card ≤ szabo n :=
  bound w r hn hu ((min_le_left ..).trans hk)

end
end Conjectures.Erdos272.Middle.FixedBridge16Top
