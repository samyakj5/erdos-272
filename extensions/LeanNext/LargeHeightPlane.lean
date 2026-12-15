module

public import Conjectures.Erdos272.CoprimeApply

/-!
The mixed price in Proposition lg:high and Proposition prop:pairs-long,
equation eq:pairs-window of paper/tex/pairs.tex.
Express prices in hundredths of a reserved pair. This allows slopes
between successive integer slopes of CoprimeExtreme. The supply
estimates and the window reduction are unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPlane
open Finset ReserveGrid
open ReserveGrid.Plane (rho Strong Checked seg vacant strong)
open scoped Classical
noncomputable section

variable {n l r p f : ℕ} {M A R X : Block}

def rate (x : ℚ) := 50*rho-x/4

def Eligible (p f : ℕ) : Prop :=
  let x := (p:ℚ)
  100*rho ≤ x ∧ x ≤ 120 ∧ 0 < 4*rate x ∧
  (x+120)^2 ≤ (4*rate x)*(f-3560-x) ∧
  (x/2)^2 + (x+120)^2 ≤ (4*rate x)*(f-3040-9*x/4)

theorem elig117 : Eligible 117 16600 := by norm_num [Eligible,rate,rho]
theorem elig118 : Eligible 118 20100 := by norm_num [Eligible,rate,rho]
theorem elig119 : Eligible 119 26800 := by norm_num [Eligible,rate,rho]

theorem single (hp : Eligible p f) (m : ℚ) :
    (p+120:ℚ)*m - rate p*m^2 ≤ (f:ℚ)-3560-p := by
  apply le_of_mul_le_mul_left _ hp.2.2.1
  linarith only [hp.2.2.2.1,sq_nonneg (2*rate p*m-((p:ℚ)+120))]

theorem paired (hp : Eligible p f) (m t : ℚ) :
    (p:ℚ)/2*m + (p+120:ℚ)*t - rate p*(m^2+t^2) ≤ (f:ℚ)-3040-9*p/4 := by
  apply le_of_mul_le_mul_left _ hp.2.2.1
  linarith only [hp.2.2.2.2,sq_nonneg (2*rate p*m-(p:ℚ)/2),
    sq_nonneg (2*rate p*t-((p:ℚ)+120))]

def expense (p : ℕ) (l a w j t : ℚ) :=
  (p:ℚ)*((l+1)*w+(a+1)*(j+t+1)) + 60*(a+j+2*t) - 50*rho*volume (l+a+w) a (j+t) t

private theorem right (hp : Eligible p f) {a w t : ℚ} (ha : 0 ≤ a) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    expense p 0 a w w t ≤ (f:ℚ)-3040 := by
  have h1 := single hp (a+w+t)
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((a+2)-(w+t+1)))
  have h3 := mul_nonneg (sub_nonneg.mpr hp.2.1) (add_nonneg ha (add_nonneg hw ht))
  have h4 := mul_nonneg (show (0:ℚ) ≤ p-60 by
    have := hp.1; unfold rho at this; linarith) ht
  have h5 := hp.2.1
  unfold expense volume
  unfold rate at h1
  linarith only [h1,h2,h3,h4,h5]

private theorem left (hp : Eligible p f) {l w t : ℚ} :
    expense p l 0 w 0 t ≤ (f:ℚ)-3040 := by
  have h1 := paired hp (l+w) t
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((l+1)-w))
  unfold expense volume
  unfold rate at h1
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg t),
    show (0:ℚ) ≤ p from Nat.cast_nonneg _]

set_option maxHeartbeats 1500000 in
theorem charge (hp : Eligible p f) {l a w j t : ℚ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hj : 0 ≤ j) (ht : 0 ≤ t) (he : j ≤ w) : expense p l a w j t ≤ (f:ℚ)-3040 := by
  have hw := hj.trans he
  have h0 := add_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) ht) (by norm_num : (0:ℚ) ≤ 60)
  have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (by norm_num : (0:ℚ) ≤ 1)
  by_cases hu : 100*rho*t ≤ (p:ℚ)*(a+1)+60
  · apply le_trans _ (right hp (add_nonneg hl ha) hw ht)
    have h2 := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu)
    have h3 := mul_nonneg hl (add_nonneg h0 h1)
    unfold expense volume
    linarith only [h2,h3]
  have h2 := mul_nonneg hj (sub_nonneg.mpr (le_of_not_ge hu))
  by_cases hv : (p:ℚ)*(t+1)+60 ≤ p*w+100*rho*t
  · apply le_trans _ (left (l := l+a) (w := w) (t := t) hp)
    have h3 := mul_nonneg ha (sub_nonneg.mpr hv)
    unfold expense volume
    linarith only [h2,h3]
  apply le_trans _ (right hp (add_nonneg (add_nonneg hl ha) hw) le_rfl ht)
  have h3 := mul_nonneg hl (sub_nonneg.mpr (le_of_not_ge hv))
  have h4 := mul_nonneg hw h0
  unfold expense volume
  linarith only [h2,h3,h4]

theorem vacant_price (hp : Eligible p f)
    (hb : rho/2*(A.card+R.card:ℚ)^2 - 6/5*(A.card+R.card:ℚ) - 178/5 ≤
        (supply A A R R:ℚ)) :
    p*((A.card+1)*(R.card+1)) ≤ 100*supply A A R R + f := by
  have h1 := single hp (A.card+R.card:ℚ)
  unfold rate at h1
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((A.card:ℚ)-R.card))
  have he : (p:ℚ)*((A.card+1:ℚ)*(R.card+1:ℚ)) ≤ 100*supply A A R R + f := by
    linarith only [hb,h1,h2]
  exact_mod_cast he

set_option maxHeartbeats 1500000 in
theorem strong_price {w : ℕ} (hp : Eligible p f) (hs : Strong M A R X) (hx : X ⊆ R)
    (h1 : l+A.card+w ≤ M.card) (h2 : R.card ≤ w+X.card) :
    p*((l+1)*w+(A.card+1)*(R.card+1)) ≤ 100*supply M A R X + f := by
  have h1' : (l:ℚ)+A.card+w ≤ M.card := by exact_mod_cast h1
  have h2' : (R.card:ℚ) ≤ (w:ℚ)+X.card := by exact_mod_cast h2
  have hb' : (X.card:ℚ) ≤ R.card := by exact_mod_cast card_le_card hx
  have hh := charge hp (Nat.cast_nonneg l) (Nat.cast_nonneg A.card)
    (sub_nonneg.mpr hb') (Nat.cast_nonneg X.card) (sub_le_iff_le_add.mpr h2')
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h1' 2)
    (show 0 ≤ rho by unfold rho; norm_num)
  unfold expense volume at hh
  unfold Strong volume at hs
  have he : (p:ℚ)*((l+1:ℚ)*w+(A.card+1:ℚ)*(R.card+1:ℚ)) ≤ 100*supply M A R X + f := by
    linarith only [hs,hh,h3]
  exact_mod_cast he

variable {G V : Pool} {α s q β : ℤ}

theorem payment (h : ReserveGrid.Frame V G α s q β l r) (hc : Checked n) (hr : Eligible p f)
    (hw : l+r ≤ n) (hb : β ≤ n) (ha : 100 ≤ p) :
    p*(V.card+G.card) + 100*(spare G α s q β).card ≤
      100*(bills V l r ∪ reserved G α s q β).card + f := by
  have h1 : p*((ReserveGrid.candidates s l r).card + (ReserveGrid.rect α s q β).card) ≤
      100*supply (ReserveGrid.foot α s l r) (Ico α s) (Ioc q β) (ReserveGrid.far q β r) + f := by
    rw [ReserveGrid.candidate_card,h.window_card]
    have h1 := h.win.pos
    have h2 := h.win.lower
    have h3 := h.win.middle
    have h4 := h.win.upper
    have e : Ico α s = seg (α-1).toNat (s-1).toNat := by
      ext x
      simp only [seg,mem_Ioc,mem_Ico]
      omega
    have g : Ioc q β = seg q.toNat β.toNat := by
      ext x
      simp only [seg,mem_Ioc]
      omega
    have j : ReserveGrid.far q β r = seg (min β (max q (r:ℤ))).toNat β.toNat := by
      ext x
      simp only [ReserveGrid.far,seg,mem_Ioc]
      omega
    by_cases he : r = 0
    · subst r
      have heq : ReserveGrid.far q β 0 = Ioc q β := by
        unfold ReserveGrid.far
        rw [max_eq_left (by omega)]
      have hz : ReserveGrid.width s 0 = 0 := by unfold ReserveGrid.width; omega
      rw [hz,mul_zero,zero_add,heq,ReserveGrid.foot,ite_eq_left rfl,e,g]
      exact vacant_price hr (vacant hc (by omega) (by omega) (by omega) (by omega))
    have hs : Strong (ReserveGrid.foot α s l r) (Ico α s) (Ioc q β) (ReserveGrid.far q β r) := by
      rw [ReserveGrid.foot,ite_eq_right he,e,g,j]
      exact strong hc hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact strong_price hr hs (ReserveGrid.far_sub ..) h.sizes.1 h.sizes.2
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  have hh : V.card+G.card ≤ (ReserveGrid.candidates s l r).card + (ReserveGrid.rect α s q β).card := by omega
  have h5 := Nat.mul_le_mul_right ((ReserveGrid.candidates s l r).card + (ReserveGrid.rect α s q β).card - (V.card+G.card)) ha
  rw [Nat.mul_sub,Nat.mul_sub] at h5
  have h6 := Nat.mul_le_mul_left p hh
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightPlane
