module

public import Conjectures.Erdos272.CoprimeFrame

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n l r : ℕ}

def Eligible (p f : ℕ) : Prop :=
  let x := (p:ℚ)
  20*rho ≤ x ∧ x ≤ 24 ∧ 0 < 4*rate x ∧
  (x+24)^2 ≤ (4*rate x)*(f-712-x) ∧
  (x/2)^2 + (x+24)^2 ≤ (4*rate x)*(f-608-9*x/4)

theorem elig21 : Eligible 21 1350 := by norm_num [Eligible,rate,rho]
theorem elig22 : Eligible 22 1665 := by norm_num [Eligible,rate,rho]

variable {p f : ℕ}
theorem parabola (hp : Eligible p f) (m : ℚ) :
    (p+24:ℚ)*m - rate p*m^2 ≤ (f:ℚ)-712-p := by
  apply le_of_mul_le_mul_left _ hp.2.2.1
  linarith only [hp.2.2.2.1,sq_nonneg (2*rate p*m-((p:ℚ)+24))]

theorem two_terms (hp : Eligible p f) (m t : ℚ) :
    (p:ℚ)/2*m + (p+24:ℚ)*t - rate p*(m^2+t^2) ≤ (f:ℚ)-608-9*p/4 := by
  apply le_of_mul_le_mul_left _ hp.2.2.1
  linarith only [hp.2.2.2.2,sq_nonneg (2*rate p*m-(p:ℚ)/2),
    sq_nonneg (2*rate p*t-((p:ℚ)+24))]

def expense (p : ℕ) (l a w j t : ℚ) :=
  (p:ℚ)*((l+1)*w+(a+1)*(j+t+1)) + 12*(a+j+2*t) - 10*rho*volume (l+a+w) a (j+t) t

theorem last_right (hp : Eligible p f) {a w t : ℚ} (ha : 0 ≤ a) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    expense p 0 a w w t ≤ (f:ℚ)-608 := by
  have h1 := parabola hp (a+w+t)
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((a+2)-(w+t+1)))
  have h3 := mul_nonneg (sub_nonneg.mpr hp.2.1) (add_nonneg ha (add_nonneg hw ht))
  have h4 := mul_nonneg (show (0:ℚ) ≤ p-12 by
    have := hp.1; unfold rho at this; linarith) ht
  have h5 := hp.2.1
  unfold expense volume
  unfold rate at h1
  linarith only [h1,h2,h3,h4,h5]

theorem last_left (hp : Eligible p f) {l w t : ℚ} (_hl : 0 ≤ l) (_hw : 0 ≤ w) (_ht : 0 ≤ t) :
    expense p l 0 w 0 t ≤ (f:ℚ)-608 := by
  have h1 := two_terms hp (l+w) t
  have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg ((l+1)-w))
  unfold expense volume
  unfold rate at h1
  linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (sq_nonneg t), show (0:ℚ) ≤ p from Nat.cast_nonneg _]

set_option maxHeartbeats 900000 in
theorem charge (hp : Eligible p f) {l a w j t : ℚ} (hl : 0 ≤ l) (ha : 0 ≤ a)
    (hj : 0 ≤ j) (ht : 0 ≤ t) (he : j ≤ w) : expense p l a w j t ≤ (f:ℚ)-608 := by
  have hw := hj.trans he
  have h0 := add_nonneg (mul_nonneg (sub_nonneg.mpr hp.1) ht) (by norm_num : (0:ℚ) ≤ 12)
  have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) (by norm_num : (0:ℚ) ≤ 1)
  by_cases hu : 20*rho*t ≤ (p:ℚ)*(a+1)+12
  · apply le_trans _ (last_right hp (add_nonneg hl ha) hw ht)
    have h2 := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu)
    have h3 := mul_nonneg hl (add_nonneg h0 h1)
    unfold expense volume
    linarith only [h2,h3]
  have h2 := mul_nonneg hj (sub_nonneg.mpr (le_of_not_ge hu))
  by_cases hv : (p:ℚ)*(t+1)+12 ≤ p*w+20*rho*t
  · apply le_trans _ (last_left hp (add_nonneg hl ha) hw ht)
    have h3 := mul_nonneg ha (sub_nonneg.mpr hv)
    unfold expense volume
    linarith only [h2,h3]
  apply le_trans _ (last_right hp (add_nonneg (add_nonneg hl ha) hw) le_rfl ht)
  have h3 := mul_nonneg hl (sub_nonneg.mpr (le_of_not_ge hv))
  have h4 := mul_nonneg hw h0
  unfold expense volume
  linarith only [h2,h3,h4]

end
end Conjectures.Erdos272.ReserveGrid.Plane

