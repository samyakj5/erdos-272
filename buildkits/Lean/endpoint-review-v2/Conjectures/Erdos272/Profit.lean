module

public import Conjectures.Erdos272.PrimitiveArea

/-! Bounding the number of rooted progressions after charging primitive pairs that meet an interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


def profit (N b L R : ℚ) := max (L^2/5) (L*R-27/50*b*(N-b/2))

theorem profit_nonneg (N b L R : ℚ) : 0 ≤ profit N b L R :=
  (div_nonneg (sq_nonneg L) (by norm_num : (0:ℚ) ≤ 5)).trans (le_max_left ..)

theorem low_overlap {U V W L : ℚ}
    (hl : U ≤ L) (hv : 0 ≤ V) (hw : U+V ≤ W) :
    U*V ≤ L^2/5+27/50*area W V := by
  have h1 := mul_le_mul_of_nonneg_right hl hv
  have h2 := mul_le_mul_of_nonneg_right hw hv
  unfold area
  linarith only [h1,h2,sq_nonneg (27*V-23*L),sq_nonneg L]

theorem profit_upper {U V W N b L R : ℚ}
    (hb : 0 ≤ b) (hv : 0 ≤ V) (hl : U ≤ L) (hr : V ≤ R)
    (hn : L+R ≤ N) (hw : U+(N-L-R)+V ≤ W) :
    U*V ≤ profit N b L R + 27/50*area W (min V b) := by
  rcases le_total V b with h|h
  · rw [min_eq_left h]
    exact (low_overlap hl hv (by linarith)).trans
      (add_le_add (le_max_left ..) le_rfl)
  rw [min_eq_right h]
  have h1 := mul_le_mul_of_nonneg_right hl (show 0 ≤ V-27/50*b by linarith only [h,hb])
  have h2 := mul_le_mul_of_nonneg_right hw hb
  unfold profit
  rcases le_total (27/50*b) L with hx|hx
  · apply le_trans _ (add_le_add (le_max_right ..) le_rfl)
    have h3 := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hx)
    unfold area
    linarith only [h1,h2,h3]
  apply le_trans _ (add_le_add (le_max_left ..) le_rfl)
  have h3 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
  have h4 := low_overlap (le_refl L) hb (show L+b ≤ N-R+b by linarith only [hn])
  unfold area at *
  linarith only [h1,h2,h3,h4]

theorem round_area {W H V D : ℚ}
    (hw : 0 ≤ W) (hh : 0 ≤ H) (hl : H ≤ W)
    (hd : 0 ≤ D) (hv : V ≤ H+D) :
    area W V ≤ area W H + W*D := by
  rcases le_total V H with h|h
  · exact (area_mono h hl).trans (le_add_of_nonneg_right (mul_nonneg hw hd))
  have h1 := pow_le_pow_left₀ hh h 2
  have h2 := mul_le_mul_of_nonneg_left hv hw
  unfold area
  linarith only [h1,h2]

theorem scaled_profit {u v w h N b L R D : ℚ}
    (hd : 0 < D) (hv : 0 ≤ v) (hh : 0 ≤ h) (hhw : h ≤ w)
    (hb : 0 ≤ b) (hl : u*D ≤ L) (hr : v*D ≤ R)
    (hn : L+R ≤ N) (hw : u*D+(N-L-R)+v*D ≤ w*D)
    (ho : min (v*D) b ≤ h*D+D) :
    u*v ≤ profit N b L R * (1/D^2) + 27/50*area w h + w := by
  have hw' := hh.trans hhw
  have h1 := profit_upper hb (mul_nonneg hv hd.le) hl hr hn hw
  have h2 := round_area (mul_nonneg hw' hd.le) (mul_nonneg hh hd.le)
    (mul_le_mul_of_nonneg_right hhw hd.le) hd.le ho
  rw [area_scale] at h2
  have h3 := mul_nonneg hw' (sq_nonneg D)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  rw [add_mul,add_mul,mul_assoc (profit ..),one_div,inv_mul_cancel₀ (by positivity),mul_one]
  linarith only [h1,h2,h3]

def maximumProfit (n c p : ℕ) (B : Block) : ℚ :=
  profit n (extent B) c ((n:ℚ)-p)

theorem Scene.frame_profit (h : Scene F n t c p B) (hb : step B = 1)
    (hg : Frame (byStep (rootedAP F c) d) c p d l m r) (hd : 0 < d) :
    (l:ℚ)*((r-m:ℕ):ℚ) ≤ maximumProfit n c p B * wt d +
      27/50*area (l+r) (overlap c d l r B).card + ((l:ℚ)+r) := by
  have hh := h.interval_overlap hb hg hd
  have ha := h.inside.sub ((byStep_sub (rootedAP F c) d).trans (rooted_sub _ _))
  have hh' := hg.widths ha
  have hl : (l:ℚ)*d ≤ c := by exact_mod_cast hh'.1
  have hr : ((r-m:ℕ):ℚ)*d ≤ (n:ℚ)-p := by
    rw [← Nat.cast_sub h.top]
    exact_mod_cast hh'.2.1
  have hm : (p:ℚ) ≤ (c:ℚ)+d*m := by
    have hh := hg.pivot
    unfold pix at hh
    exact_mod_cast hh
  have hc : (c:ℚ) ≤ p := by exact_mod_cast h.cut
  have hw : (l:ℚ)*d+((n:ℚ)-c-(n-p))+((r-m:ℕ):ℚ)*d ≤ ((l:ℚ)+r)*d := by
    rw [Nat.cast_sub hg.order]
    linarith only [hm]
  have hv : ((overlap c d l r B).card:ℚ) ≤ (l:ℚ)+r := by exact_mod_cast overlap_le c d l r B
  have ho : min (((r-m:ℕ):ℚ)*d) (extent B:ℚ) ≤ ((overlap c d l r B).card:ℚ)*d+d := by
    have hu := Nat.lt_div_mul_add (a := min ((r-m)*d) (extent B)) hd
    exact_mod_cast hu.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d hh) _)
  exact scaled_profit (by exact_mod_cast hd) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hv (Nat.cast_nonneg _) hl hr (by linarith only [hc]) hw ho

end
end Conjectures.Erdos272
