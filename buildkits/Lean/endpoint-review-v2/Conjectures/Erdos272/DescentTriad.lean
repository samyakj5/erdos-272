module

public import Conjectures.Erdos272.DescentShift

/-! Simultaneous counts on the three parts of a step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined

def form (m u t : ℚ) := m*(m-1)/2+u*t-t*(t+1)/2
def quad (m u t : ℚ) := m^2/2+u*t-t^2/2
def cost (m u t : ℚ) := quad m u t-m-u-t+4
def edge (m u t : ℚ) := m/2+u+t/2

variable {m u t M U T v : ℚ}

theorem cost_nonneg (ht : 0 ≤ t) (hu : t ≤ u) (hw : u ≤ m+t) : 0 ≤ cost m u t := by
  have he := mul_nonneg ht (sub_nonneg.mpr hu)
  unfold cost quad
  linarith only [sq_nonneg (m-2),sq_nonneg (t-2),he,hw]

theorem round_m (hM : 0 ≤ M) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hh : M ≤ 1+(m-1)*v) :
    M*(M-1) ≤ (1+(m-1)*v)*(m-1)*v + v := by
  by_cases h : 1 ≤ 1+(m-1)*v
  · have h1 := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1+(m-1)*v+M-1 by linarith)
    linarith only [h1,hv]
  have h1 := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ m*v+M by positivity)
  have h2 := mul_nonneg (show 0 ≤ 1-(1+(m-1)*v-M) by linarith) hv
  linarith only [h1,h2]

theorem round_u (hT : 0 ≤ T) (hu : t ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 1/2)
    (ha : U ≤ 2+(u-2)*v) (hx : T ≤ 1+(t-1)*v) :
    U*T-T*(T+1)/2 ≤ (2+(u-2)*v)*(1+(t-1)*v)-(1+(t-1)*v)*(2+(t-1)*v)/2 := by
  have h1 := mul_le_mul_of_nonneg_right ha hT
  have h2 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*(2+(u-2)*v)-(1+(t-1)*v)-T-1 by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) hv,hv',hx])
  linarith only [h1,h2]

theorem upper (hM : 0 ≤ M) (hm : 0 ≤ m) (hT : 0 ≤ T) (hu : t ≤ u)
    (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hh : M ≤ 1+(m-1)*v)
    (ha : U ≤ 2+(u-2)*v) (hx : T ≤ 1+(t-1)*v) :
    form M U T ≤ cost m u t * v^2 + edge m u t * v + 1 := by
  unfold cost quad edge form
  linarith only [round_m hM hm hv hh,round_u hT hu hv hv' ha hx,hv,sq_nonneg v]

theorem lower (hm : 0 ≤ m) (hT : 0 ≤ T) (hu : t ≤ u)
    (hh : m ≤ 6*M+12) (ha : u ≤ 6*U+12) (hx : t ≤ 6*T+6) (hx' : T ≤ t/6+1) :
    quad m u t /36 - 5/12*(m+t) - (u-t)/6 - 4 ≤ form M U T := by
  have h1 := mul_le_mul_of_nonneg_left hh hm
  have h2 := mul_le_mul_of_nonneg_right ha hT
  have h3 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)
  have h4 := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')
  unfold form quad
  linarith only [h1,h2,h3,h4,sq_nonneg (M-1/2-m/6),hx']

end ReserveGrid.Refined
end
end Conjectures.Erdos272
