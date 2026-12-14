module

public import Conjectures.Erdos272.DescentLimit740

/-! An extra unit of payment for the ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined.Acorn
variable {v c n b : ℕ} {M A R X : Block}

def qm (h : ℚ) := 33+20*(11/12+h/2-453/1000)
def qt (h : ℚ) := 22+20*(11/12+3*h/2-906/1000)
def qy (h : ℚ) := 20*(1/6+h-453/1000)
def rate : ℚ := 223/900

abbrev Works (h w : ℚ) : Prop :=
  qt h ≤ qm h + qy h ∧
  (qm h + qy h)^2 ≤ 4*rate*w ∧
  (qm h)^2 + (qt h)^2 ≤ 4*rate*w

theorem maximum {m y t h w : ℚ} (hw : Works h w) (ht : 0 ≤ t) (hy : 0 ≤ y) (hm : y ≤ m) :
    qm h*m + qy h*y + qt h*t - rate*(m^2+2*y*t+t^2) ≤ w := by
  have hr : 0 < 4*rate := by unfold rate; norm_num
  apply le_of_mul_le_mul_left _ hr
  rcases le_total (2*rate*t) (qy h) with he|he
  · have h1 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr he)
    have h2 := mul_le_mul_of_nonneg_right hw.1 ht
    have h3 := mul_nonneg hr.le h1
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    linarith only [h3,h4,hw.2.1,sq_nonneg (2*rate*(m+t)-(qm h+qy h))]
  have h1 := mul_nonneg hy (sub_nonneg.mpr he)
  have h2 := mul_nonneg hr.le h1
  linarith only [h2,hw.2.2,sq_nonneg (2*rate*m-qm h),sq_nonneg (2*rate*t-qt h)]

theorem pricing {m a t b c h f P : ℚ}
    (hw : Works h (f-20*c-168)) (ht : 0 ≤ t) (hb : t ≤ a+b) (ha : a+b ≤ m+t)
    (hc : P ≤ volume m a b t/4+3/2*m+t+9/4)
    (hs : form m (a+b) t + (quad m (a+b) t/36-5/12*(m+t)-(a+b-t)/6-4) ≤
      (v:ℚ) + (cost m (a+b) t*(453/1000)+edge m (a+b) t*h+c)) :
    22*P ≤ 20*(v:ℚ)+f := by
  have hh := maximum hw ht (sub_nonneg.mpr hb) (sub_le_iff_le_add.mpr ha)
  unfold form cost quad edge at hs
  unfold volume at hc
  unfold qm qy qt rate at hh
  linarith only [hh,hs,hc]

set_option maxHeartbeats 800000 in
theorem bill_price {h f : ℕ} (hw : Works ((h:ℚ)/100) (f-20*(c:ℚ)-168))
    (hp : Check b h c) (hn : n ≤ b) (hu : n ≤ 999) (hl : 3 ≤ n)
    (h6 : DenseSix M) (h6a : Six A) (h6r : Six R) (h6x : Six X)
    (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) (hX : Thin n X)
    (hm : Shifted M) (ha : Shifted A) (hr : Shifted R) (hx : Shifted X)
    (hs : X ⊆ R) (l w : ℕ) (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    22*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 20*supply M A R X + f := by
  have hh := charged hl hs hM hA hR
  have hv := lower_six h6 h6a h6r h6x hX hs
  have hd := upper_sum hu hm ha hr hx hs (by omega)
  obtain ⟨hh',hc'⟩ := hp.sound hn
  have he : 0 ≤ edge M.card ((A.card:ℚ)+R.card) X.card := by
    unfold edge
    linarith only [show (0:ℚ) ≤ M.card from Nat.cast_nonneg _,show (0:ℚ) ≤ A.card from Nat.cast_nonneg _,
      show (0:ℚ) ≤ R.card from Nat.cast_nonneg _,show (0:ℚ) ≤ X.card from Nat.cast_nonneg _]
  have hk := mul_le_mul_of_nonneg_left hh' he
  have hc'' : ((fine n).card:ℚ) ≤ c := by exact_mod_cast hc'
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast card_le_card hs
  have hc := shifted_box (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hb' h2' h1'
  have ha' : (A.card:ℚ)+R.card ≤ (M.card:ℚ)+X.card := by
    exact_mod_cast (show A.card+R.card ≤ M.card+X.card by omega)
  have hq := pricing (v:=supply M A R X) hw (Nat.cast_nonneg _) (span hs A) ha' hc
    (by unfold bill at hh; linarith only [hh,hv,hd,hk,hc''])
  exact_mod_cast hq

set_option maxHeartbeats 4000000 in
theorem really_works : Works ((220:ℚ)/100) (16500-20*(168:ℚ)-168) := by
  norm_num [Works,qm,qt,qy,rate]

end ReserveGrid.Refined.Acorn
end
end Conjectures.Erdos272

