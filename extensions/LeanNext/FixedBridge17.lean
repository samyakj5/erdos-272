module

public import LeanNext.FixedBridgeOne17
public import LeanNext.FixedBridgeThirdRange
public import LeanNext.LargeHeightSeventeen
public import LeanNext.LargeHeightFastComplete
public import LeanNext.HeightConclusion

/-!
Proposition lg:high of paper/tex/large.tex. At minimum seventeen, pay
all long crooked members at 144. The one-label allowance already
includes the doubled-grid restriction. For larger fringes the only
rebate is on the on-grid gap-two family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge17
open Finset TriplePrice CloseRows ShortBound WorstPoint
open StarIntervalTable (scan scan_block)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {n : ℕ} {c x : ℤ} {W Y : Block}

theorem several (hf : Good G) (hb : Inside n G) (hu : n ≤ 299)
    (sz : ∀ X ∈ G, 17 ≤ X.card) (more : ∀ X ∈ G, ¬ f X ≤ 1) :
    144*G.card ≤ FixedBridgeOne17.mass G + 20*LargeHeightCap.nearCount n 16 := by
  have one (X : Block) (hx : X ∈ G) :
      144 ≤ (privateSet X).card + (if HeightSeventeenLabels.Near X then 20 else 0) := by
    have size := sz X hx
    have boardX : X ⊆ board 299 := by
      intro z hz
      have := mem_board.mp (hb hx hz)
      exact mem_board.mpr ⟨this.1,by omega⟩
    have rest : ¬ (fringe X).card ≤ 1 := more X hx
    have len := core_card X
    exact LargeHeightSeventeen.sharp
      (core_longest (card_pos.mp (show 0 < X.card by omega))) (by omega) boardX size
  have total := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul,mul_comm _ 20] at total
  exact total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (HeightSeventeenLabels.bound hf hb)) _)

def cost (n : ℕ) :=
  FixedBridgeOne17.cost n + 20*LargeHeightCap.nearCount n 16

theorem charge (w : Witness F n c W) (hu : n ≤ 299) (top : W.card ≤ 21)
    (sub : G ⊆ F) (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, 17 ≤ X.card) :
    144*G.card ≤ FixedBridgeOne17.mass G + cost n := by
  let A := G.filter fun X => f X ≤ 1
  let D := G.filter fun X => ¬ f X ≤ 1
  have a : A ⊆ G := filter_subset ..
  have d : D ⊆ G := filter_subset ..
  have left := FixedBridgeOne17.singles w hu top (a.trans sub)
    (fun X hx => cr X (a hx)) (fun X hx => sz X (a hx)) (fun _ hx => (mem_filter.mp hx).2)
  have right := several (w.good.sub (d.trans sub)) (w.inside.sub (d.trans sub)) hu
    (fun X hx => sz X (d hx)) (fun _ hx => (mem_filter.mp hx).2)
  have count : A.card + D.card = G.card := card_filter_add_card_filter_not _
  have rest : FixedBridgeOne17.mass A + FixedBridgeOne17.mass D = FixedBridgeOne17.mass G :=
    FixedBridgeOne17.pair_sum G (fun X => f X ≤ 1)
  unfold cost
  omega

def row (n : ℕ) := FixedBridgeBill.passes n 17 144 (cost n)

section
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

private theorem a : scan (fun i => row (214+i)) 43 = true := by decide +kernel
private theorem b : scan (fun i => row (257+i)) 43 = true := by decide +kernel

end

theorem check (hn : 214 ≤ n) (hu : n ≤ 299) : row n = true := by
  by_cases i : n < 257
  · exact scan_block (f := row) (start := 214) (len := 43) a hn i
  exact scan_block (f := row) (start := 257) (len := 43) b (by omega) (by omega)

theorem upper (w : Witness F n c W) (r : Second F c x Y)
    (hn : 214 ≤ n) (hu : n ≤ 299) (hk : 17 ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases top : W.card ≤ 21
  · have bill := charge w hu top (FixedBridge.sub F c 17)
      (FixedBridge.bad F c 17) (FixedBridge.large w r hk)
    exact FixedBridgeBill.paid w r (by decide : 4 ≤ 17) (by omega) hk hk bill (check hn hu)
  by_contra! bad
  have high : LargeHeightFastComplete.limit Y.card ≤ W.card := by
    rw [LargeHeightFastComplete.limit,ite_eq_left (show 10 ≤ Y.card by omega)]
    omega
  exact bad.not_ge (LargeHeightFastComplete.uniform w r (by omega) hu (by omega) high
    (HeightConclusion.height w bad))

def threshold (n : ℕ) := min 17 (FixedBridgeThirdRange.threshold n)

theorem bound (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : threshold n ≤ Y.card) :
    F.card ≤ szabo n := by
  by_cases small : n ≤ 213
  · apply FixedBridgeThirdRange.bound w r hn (by omega)
    have cutoff : FixedBridgeThirdRange.threshold n ≤ 17 := by
      unfold FixedBridgeThirdRange.threshold
      split_ifs <;> omega
    rw [threshold,min_eq_right cutoff] at hk
    exact hk
  have eq : threshold n = 17 := by
    unfold threshold FixedBridgeThirdRange.threshold
    split_ifs <;> omega
  exact upper w r (by omega) hu (eq ▸ hk)

theorem uniform (w : Witness F n c W) (r : Second F c x Y)
    (hn : 100 ≤ n) (hu : n ≤ 299) (hk : 17 ≤ Y.card) :
    F.card ≤ szabo n :=
  bound w r hn hu ((min_le_left ..).trans hk)

end
end Conjectures.Erdos272.Middle.FixedBridge17
