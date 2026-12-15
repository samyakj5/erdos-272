module

public import LeanNext.SmallBridgeDensePrice

/-! Close the two lowest height cases with the global separator. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeDense
open Finset WorstPoint Holes
open SmallHeight (basic_hit short_six twin_hit wide_hit)
open StarIntervalTable (scan scan_block)
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Family} {B Y : Block} {c u : ℤ}


def wideTest (n h : ℕ) :=
  let P := regularCap n 6+4
  let R := 4*(SmallHeight.pairs n+1+(n-1)/4)
  let U := (22+h)*(n+1)-(22+h)*4
  let T := (22+h)*(n+4)+144-(22+h)*4
  let q := (n+6)/7
  SmallBridgeTail.ready n q && decide (P+4*U+8*q*(n+1-2*q) ≤ R+(n+1)^2 ∧
    2*P+4*T+4*(n-2)+16*q+56*(n/4)+(P+4*U-R) ≤ 2*R)

private theorem retain (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) {D : Block}
    (size : D.card ≤ 6) {q : ℕ} (ok : SmallBridgeTail.ready n q = true)
    (many : 2*q*(n+1-2*q) < (ordinary F).card) :
    8*(crooked F).card ≤ 4*PairRay.Hit.totalHit D (crooked F) 2 + 4*(n-2)+
      16*q+3*deficit n (ordinary F)+56*(n/4) := by
  let K := mainRows F 6
  let L := (crooked F).filter fun S => ¬6 ≤ S.card
  have sub : L ⊆ crooked F := filter_subset ..
  have fee (S : Block) (hs : S ∈ L) : 1 ≤ PairRay.Hit.raised D 2 S := by
    obtain ⟨sf,no⟩ := mem_crooked.mp (sub hs)
    unfold PairRay.Hit.raised
    split
    · exact le_min (by decide) (card_pos.mpr (fringe_ne (w.good.ne w.many sf) no))
    decide
  have cost : L.card ≤ PairRay.Hit.totalHit D L 2 := by
    simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using sum_le_sum fee
  have split : K.card+L.card = (crooked F).card := card_filter_add_card_filter_not _
  have eq : PairRay.Hit.totalHit D K 2 + PairRay.Hit.totalHit D L 2 =
      PairRay.Hit.totalHit D (crooked F) 2 :=
    sum_filter_add_sum_filter_not (crooked F) (fun S => 6 ≤ S.card) (PairRay.Hit.raised D 2)
  obtain ⟨a,data⟩ := w.main_data (k := 6)
  have bill := clip data size ok many
  have rem : (crooked F).card ≤ n-2+K.card := short_six w r six
  have transfer : 4*(crooked F).card + 2*PairRay.Hit.totalHit D K 2 ≤
      4*K.card + 2*PairRay.Hit.totalHit D (crooked F) 2 + 2*(n-2) := by omega
  unfold K at transfer
  linarith only [bill,transfer]

set_option maxHeartbeats 1800000 in
theorem wide_six (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (six : Y.card = 6) (lo : 12 ≤ n) (hi : n ≤ 368)
    (wide : WorstPoint.Gram.Wide F n Y.card)
    (pass : wideTest n B.card = true) : F.card ≤ szabo n := by
  obtain ⟨I,_,first⟩ := wide_hit w r hk six lo wide (show crooked F ⊆ F from filter_subset ..)
    (PairRay.Ridge.single n)
  rw [Nat.add_zero (n+1)] at first
  have count := basic_hit w (G := crooked F) Subset.rfl I
  have small : (crooked F).card ≤ (22+B.card)*(n+1)-(22+B.card)*4 := by omega
  obtain ⟨J,hj,second⟩ := wide_hit w r hk six lo wide
    (show crooked F ⊆ F from filter_subset ..)
    (PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide))
  change PairRay.Hit.totalHit J (crooked F) 2 + (22+B.card)*4 ≤
    (22+B.card)*(n+4)+144 at second
  have fee : PairRay.Hit.totalHit J (crooked F) 2 ≤
      (22+B.card)*(n+4)+144-(22+B.card)*4 := by omega
  simp only [wideTest,Bool.and_eq_true] at pass
  have reg := r.regular_cap w (show 2 ≤ 6 by decide) (by omega) hk
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have family := split_regular F
  by_contra! bad
  unfold szabo base at bad
  have pay := of_decide_eq_true pass.2
  unfold SmallHeight.pairs at pay
  simp only [← Nat.choose_two_right] at pay
  obtain ⟨a,data⟩ := w.data
  have grid := data.atlas.eq
  let q := (n+6)/7
  have plenty : 2*q*(n+1-2*q) < (ordinary F).card := by
    have eq : 8*q*(n+1-2*q) = 4*(2*q*(n+1-2*q)) := by ring
    unfold q at *
    omega
  have price := retain w r six hj pass.1 plenty
  unfold q at *
  omega

def row (n : ℕ) (h : ℕ) := wideTest n h && SmallBridgeLow.sparseTest n h

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem b224 : scan (fun i => row (224+i) 6) 30 = true := by decide +kernel
theorem b230 : scan (fun i => row (230+i) 7) 18 = true := by decide +kernel
end

def start (h : ℕ) := if h = 6 then 224 else if h = 7 then 230 else SmallBridgeTail.start h

theorem bridge (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 6)
    (hm : 6 ≤ B.card) (height : B.card ≤ 15) (hn : start B.card ≤ n) (hu : n ≤ 299) :
    F.card ≤ szabo n := by
  by_cases old : SmallBridgeTail.start B.card ≤ n
  · exact SmallBridgeTail.bridge w r hk hm height old hu
  have options : B.card = 6 ∨ B.card = 7 := by unfold start at hn; split_ifs at hn <;> omega
  have ok : row n B.card = true := by
    rcases options with h|h
    · rw [h] at hn old ⊢
      have lo : 224 ≤ n := hn
      rw [show SmallBridgeTail.start 6 = 254 by decide] at old
      exact scan_block (f:=fun i => row i 6) (start:=224) (len:=30) b224 lo (by omega)
    rw [h] at hn old ⊢
    have lo : 230 ≤ n := hn
    rw [show SmallBridgeTail.start 7 = 248 by decide] at old
    exact scan_block (f:=fun i => row i 7) (start:=230) (len:=18) b230 lo (by omega)
  have lo : 12 ≤ n := by unfold start at hn; split_ifs at hn <;> omega
  simp only [row,Bool.and_eq_true] at ok
  rcases WorstPoint.Gram.split w r (by omega) (by omega) with hw | hs
  · exact wide_six w r (by omega) hk lo (by omega) hw ok.1
  exact SmallBridgeLow.sparse_six w r (by omega) hk lo (by omega) hs ok.2

end
end Conjectures.Erdos272.Middle.SmallBridgeDense
