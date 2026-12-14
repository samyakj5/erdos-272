module

public import Conjectures.Erdos272.CoprimeMarks
public import Conjectures.Erdos272.DescentGridPrice

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {M A R X : Block} {l w f p n i j q s u : ℕ}

def Budget (M A R X : Block) : Prop :=
  rho/2*volume M.card A.card R.card X.card -
    3/5*((M.card:ℚ)+A.card+R.card+X.card) - 194/5 ≤ (supply M A R X:ℚ)

def Back (M : Block) : Prop :=
  rho/2*(M.card:ℚ)^2 - 3/5*M.card - 47/5 ≤ ((sift (pairs M)).card:ℚ)

theorem combine (hc : Checked n) (hm : Back M) (h : i ≤ j) (g : q ≤ s) (t : s ≤ u)
    (hq : 1 ≤ q) (hj : j ≤ n) (hu : u ≤ n) :
    Budget M (seg i j) (seg q u) (seg s u) := by
  have h1 := product_lower hc h t hj hu
  have h2 := terminal_lower hc g t hq hu
  unfold tally at h1
  unfold Back at hm
  unfold Budget supply volume
  rw [Nat.cast_add,Nat.cast_add]
  linarith only [hm,h1,h2]

theorem pure_budget (hm : Back M) : Budget M ∅ ∅ ∅ := by
  unfold Budget volume supply
  simp only [card_empty,Nat.cast_add,Nat.cast_zero]
  unfold Back at hm
  linarith only [hm, Nat.cast_nonneg (α:=ℚ) (sift ((∅:Block) ×ˢ (∅:Block))).card,
    Nat.cast_nonneg (α:=ℚ) (sift (touching ∅ ∅)).card]

def qm (p : ℚ) := 3*p/2+12
def qt (p : ℚ) := p+24
def rate (p : ℚ) := 10*rho-p/4

def Works (p f : ℕ) : Prop :=
  let a := rate p
  let b := (f:ℚ)-776-p*9/4
  0 < 4*a ∧ qt p ≤ qm p + 12 ∧
    (qm p + 12)^2 ≤ 4*a*b ∧ (qm p)^2 + (qt p)^2 ≤ 4*a*b

theorem works21 : Works 21 2050 := by norm_num [Works,qm,qt,rate,rho]
theorem works22 : Works 22 2680 := by norm_num [Works,qm,qt,rate,rho]

theorem maximum {m y t : ℚ} (hw : Works p f) (ht : 0 ≤ t) (hy : 0 ≤ y) (hm : y ≤ m) :
    qm p*m + 12*y + qt p*t - rate p*(m^2+2*y*t+t^2) ≤ (f:ℚ)-776-p*9/4 := by
  obtain ⟨hr,h1',h2',h3'⟩ := hw
  rcases le_total (2*rate p*t) 12 with he|he
  · have h1 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr he)
    have h2 := mul_le_mul_of_nonneg_right h1' ht
    apply le_of_mul_le_mul_left _ hr
    have h3 := mul_nonneg hr.le h1
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    linarith only [h3,h4,h2',sq_nonneg (2*rate p*(m+t)-(qm p+12))]
  have h1 := mul_nonneg hy (sub_nonneg.mpr he)
  apply le_of_mul_le_mul_left _ hr
  have h2 := mul_nonneg hr.le h1
  linarith only [h2,h3',sq_nonneg (2*rate p*m-qm p),sq_nonneg (2*rate p*t-qt p)]

set_option maxHeartbeats 600000 in
theorem pricing {P : ℕ} (hw : Works p f) (hs : Budget M A R X)
    (hb : X ⊆ R) (ha : A.card+R.card ≤ M.card+X.card)
    (hc : (P:ℚ) ≤ volume M.card A.card R.card X.card/4+3/2*M.card+X.card+9/4) :
    p*P ≤ 20*supply M A R X + f := by
  have h1 : (A.card:ℚ)+R.card ≤ (M.card:ℚ)+X.card := by exact_mod_cast ha
  have h2 : (X.card:ℚ) ≤ (A.card:ℚ)+R.card := by
    exact_mod_cast (card_le_card hb).trans (Nat.le_add_left _ A.card)
  have hh := maximum hw (Nat.cast_nonneg X.card) (sub_nonneg.mpr h2) (sub_le_iff_le_add.mpr h1)
  have hv := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg p)
  unfold Budget volume at hs
  unfold volume at hv
  unfold qm qt rate at hh
  have he : (p:ℚ)*P ≤ 20*supply M A R X + f := by linarith only [hh,hs,hv]
  exact_mod_cast he

theorem price (hw : Works p f) (hs : Budget M A R X)
    (hx : X ⊆ R) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    p*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + f := by
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast card_le_card hx
  have hc := Refined.shifted_box (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  exact pricing hw hs hx (by omega) (by push_cast; exact hc)

end
end Conjectures.Erdos272.ReserveGrid.Plane

