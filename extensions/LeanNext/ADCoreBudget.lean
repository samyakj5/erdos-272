module

public import LeanNext.UnequalAdvance
public import LeanNext.ADCoreDeficit

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and
Section sec:pairs-pivot. A counterexample in the final forty sizes
requires a wide ordinary endpoint rectangle. Use its actual extent in
the through progression bound before paying for the extra nonedges. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCoreBudget
open Finset WorstPoint CoverGraph UnequalHigh UnequalGap UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K : Block} {n p b h j M V : ℕ} {c u : ℤ} {E : Pool}

def edge (n h : ℕ) := if 20*h ≤ 9*n then 7*n/10 else 63*n/100

def test (n h : ℕ) :=
  let s := edge n h
  if h ≤ n/2+1 then
    decide (UnequalAdaptive.Pay n h 7 (UnequalAdvance.rate n 7) (s*s/4) s ∧
      1000*evenAllowance n h ≤ 6*(n*n))
  else true

def byHeight (n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => test n (floorHeight n+j) && byHeight n j

def byBoard (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => byHeight (a+j) 32 && byBoard a j

theorem height_sound (hs : byHeight n j = true) (lo : floorHeight n ≤ h)
    (hi : h < floorHeight n+j) : test n h = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [byHeight,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show h ≤ floorHeight n+j by omega) with e|e
    · subst h
      exact hs.1
    exact ih hs.2 e

theorem board_sound {a : ℕ} (hs : byBoard a j = true) (lo : a ≤ n)
    (hi : n < a+j) : byHeight n 32 = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [byBoard,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ a+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem band260 : byBoard 260 20 = true := by decide +kernel
theorem band280 : byBoard 280 20 = true := by decide +kernel

end

theorem verified (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*h) (cap : h ≤ 1+n/2) :
    UnequalAdaptive.Pay n h 7 (UnequalAdvance.rate n 7) (edge n h * edge n h/4) (edge n h) ∧
      1000*evenAllowance n h ≤ 6*(n*n) := by
  have hs : byHeight n 32 = true := by
    by_cases h : n < 280
    · exact board_sound band260 hn h
    exact board_sound band280 (by omega) (by omega)
  have ht := height_sound (h := h) hs (by unfold floorHeight; omega)
    (by unfold floorHeight; omega)
  simp only [test,ite_eq_left (show h ≤ n/2+1 by omega)] at ht
  exact of_decide_eq_true ht

theorem position (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (big : szabo n < F.card) :
    71 < p ∧ 8*(c-1).toNat < p+10 ∧ 63*n ≤ 100*(p+b) ∧
      (20*B.card ≤ 9*n → 7*n ≤ 10*(p+b)) := by
  obtain ⟨hp,ext⟩ := UnequalAdvance.restrict w f r hk hn hu tall big
  have cap := HeightConclusion.height w big
  have cost := (UnequalAdvance.usable hn hu tall cap (k := 7) (by decide) (by decide)).1
  have test := (verified hn hu tall cap).1
  have span : edge n B.card < p+b := by
    by_contra! narrow
    have room := f.room w
    have hs := OpeningRectangle.bound w f.bounds room.2.2.1 room.2.2.2.1
    have ho : (avoids (ordinary F) c).card ≤ p*b := by
      rw [mul_assoc] at hs
      omega
    have area := ho.trans (_root_.Conjectures.Erdos272.product_bound p b)
    have intervals := area.trans (Nat.div_le_div_right (Nat.mul_le_mul narrow narrow))
    have slack : 7*(c-1).toNat < p+UnequalAdvance.gap n 7 := by
      change 7*(c-1).toNat < p+4
      omega
    exact big.not_ge (UnequalAdaptive.settled w f r hk (by omega) hu tall
      (show 0 < 7 by decide) (show 1 ≤ UnequalAdvance.start 7 by decide)
      (show 69 < p by omega) slack cost intervals (by omega) test)
  unfold edge at span
  split at span <;> omega

/-- The linear term costs the actual width outside the forced span,
not the width of the board. -/
theorem area (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hu : n ≤ 299) :
    3*(longRoot F c).card ≤ 5*((c-1).toNat*(n-1-(c-1).toNat-p)) +
      16*(n-1-p)+297 := by
  let L := (c-1).toNat
  let R := n-1-L-p
  have hc := mem_board.mp w.point
  have room := f.room w
  have hstart := f.start
  have len : L+R = n-1-p := by unfold R L; omega
  have span (S : Block) (hs : S ∈ longRoot F c) : lo S ≤ c ∧ lo H ≤ hi S := by
    have ht := mem_through.mp (regular_sub _ (mem_filter.mp hs).1)
    obtain ⟨x,hx,hx'⟩ := w.good.hits (ordinary_sub _ _ f.last) ht.1 (ordinary_line f.last).ne
    exact ⟨lo_le ht.2,(lo_le hx).trans (le_hi hx')⟩
  let G := longRoot F c
  have sub : G ⊆ regular (through F c) := filter_subset ..
  have st : G ⊆ through F c := sub.trans (regular_sub _)
  have sf := st.trans (through_sub F c)
  have a : G.card ≤ ∑ d ∈ Icc 1 99, (byStep G d).card := by
    apply count_cover (byStep G)
    intro S hs
    have size : 4 ≤ S.card := (mem_filter.mp hs).2
    have line := (mem_regular.mp (sub hs)).2.1.line
    have width := (line.bounds (w.inside (sf hs))).2.2
    have := Nat.mul_le_mul_right (step S) (show 3 ≤ S.card-1 by omega)
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,by omega⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  have slice (d : ℕ) (_hd : d ∈ Icc 1 99) :
      (byStep G d).card ≤ (L/d+1)*(R/d+1) := by
    have cut := byStep_sub G d
    refine rectangle (w.inside.sub (cut.trans sf)) (c := c) ?_
      (fun _ hs => byStep_line sub hs) (fun S hs => span S (cut hs))
      (by unfold L; omega) (by unfold R L; omega)
    exact fun _ hs => star_through F c (st (cut hs))
  have bd := a.trans (sum_le_sum slice)
  have h := sum_le_sum (s := Icc 1 99)
    (fun d hd => UnequalGap.product_bound L R d (mem_Icc.mp hd).1)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
    sum_const,smul_eq_mul,Nat.card_Icc] at h
  have sq := Nat.mul_le_mul_right (L*R) squares
  have lin := Nat.mul_le_mul_right (L+R) harmonic
  rw [UnequalGap.prefix_eq] at sq lin
  change 3*G.card ≤ 5*(L*R)+16*(n-1-p)+297
  omega

theorem identity (l p b : ℕ) (hp : 0 < p) (hb : 0 < b) :
    2*((l+p-1).choose 2+(l+b-1).choose 2) + 3*(p+b) + 5*l =
      2*l.choose 2 + p*p+b*b+2*l*(p+b)+l*l+4 := by
  have a := choose_shift (l+p) (by omega)
  have d := choose_shift (l+b) (by omega)
  nlinarith only [a,d,choose_eq l]

/-- A strict numerical obstruction, expressed without any natural
subtraction of the ordinary count or the extra nonedge count. -/
theorem necessary (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (extra : ADCoreDeficit.Extra F n c H K E)
    (other : (avoids (regular F) c).card ≤ (avoids (ordinary F) c).card + V)
    (big : szabo n < F.card) :
    let L := (c-1).toNat
    30*(p*p+b*b+2*L*(p+b)+L*L+2*E.card)+304*p <
      60*(avoids (ordinary F) c).card + 472*n + 4319 + 120*V +
      95*(L*(n-1-L-p))+150*(p+b)+150*L := by
  have low : (avoidRows F c).card ≤ lowBound n := by
    by_contra! high
    exact big.not_ge (large_graph w r hk (by omega) hu tall high)
  have room := f.room w
  have h := ADCoreDeficit.charge w f r hk (by omega) extra other
  have ar := area w f hu
  have eq := identity (c-1).toNat p b room.1 room.2.1
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  have hc := mem_board.mp w.point
  unfold szabo at big
  unfold lowBound at low
  dsimp only at h ⊢
  unfold exceptional at h
  omega

end
end Conjectures.Erdos272.Middle.ADCoreBudget
