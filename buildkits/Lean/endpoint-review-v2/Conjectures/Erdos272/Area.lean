module

public import Conjectures.Erdos272.Triangle

/-! Rational area estimates and explicit rounding errors for discrete endpoint rectangles. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {i j b m n d L P M : ℕ}

def gap (N b : ℚ) := max (N/2-b) 0
def cap (N b : ℚ) := tri N b - gap N b ^ 2
def slant (n b d : ℕ) : ℚ := (max ((n:ℚ)/d-b) 0)^2 / 2

theorem gap_nonneg (N b : ℚ) : 0 ≤ gap N b := le_max_right .. 

theorem div_floor (n : ℕ) (hd : 0 < d) :
    ((n/d:ℕ):ℚ) ≤ (n:ℚ)/d ∧ (n:ℚ)/d ≤ ((n/d:ℕ):ℚ)+1 := by
  have h : 0 < (d:ℚ) := by exact_mod_cast hd
  rw [le_div_iff₀ h,div_le_iff₀ h,add_mul,one_mul]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,
    by exact_mod_cast (Nat.lt_div_mul_add (a := n) hd).le⟩

theorem err_le (n d : ℕ) : (roundErr n d : ℚ) ≤ (n:ℚ)+1 := by
  unfold roundErr; exact_mod_cast Nat.succ_le_succ (Nat.div_le_self n d)

theorem err_floor (n : ℕ) (hd : 0 < d) :
    (n:ℚ)/d ≤ roundErr n d := by
  simpa [roundErr] using (div_floor n hd).2

theorem pos_square_le (i b : ℕ) :
    (max ((i:ℚ)-b) 0)^2 ≤ ((i+1-b:ℕ):ℚ)*(((i+1-b:ℕ):ℚ)+1) := by
  have h : max ((i:ℚ)-b) 0 ≤ ((i+1-b:ℕ):ℚ) := by
    refine max_le ?_ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast (show i ≤ i+1-b+b by omega)
  rw [sq]
  exact mul_le_mul h (by linarith only [h]) (le_max_right ..) (by positivity)

theorem gap_square (x y b : ℚ) :
    2*gap (x+y) b ^ 2 ≤ (max (x-b) 0)^2+(max (y-b) 0)^2 := by
  set X := max (x-b) 0
  set Y := max (y-b) 0
  have h1 : 2*gap (x+y) b ≤ X+Y := by
    have hx : x-b ≤ X := le_max_left ..
    have hy : y-b ≤ Y := le_max_left ..
    have hx' : 0 ≤ X := le_max_right ..
    have hy' : 0 ≤ Y := le_max_right ..
    unfold gap
    rcases le_total ((x+y)/2-b) 0 with h|h
    · rw [max_eq_right h]; linarith
    rw [max_eq_left h]; linarith
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) (gap_nonneg ..)) h1 2
  linarith only [hh,sq_nonneg (X-Y)]

theorem corner_rational (i j b : ℕ) :
    2*((corner i j b).card:ℚ) + ((i+1-b:ℕ):ℚ)*(((i+1-b:ℕ):ℚ)+1) +
      ((j+1-b:ℕ):ℚ)*(((j+1-b:ℕ):ℚ)+1) =
        ((i+j+2-b:ℕ):ℚ)*(((i+j+2-b:ℕ):ℚ)+1) := by exact_mod_cast corner_area i j b

theorem corner_above (hb : b ≤ i+j) :
    2*((corner i j b).card:ℚ) + (max ((i:ℚ)-b) 0)^2 + (max ((j:ℚ)-b) 0)^2 ≤
      ((i:ℚ)+j-b)^2 + 6*(i+j+1) := by
  have h := corner_rational i j b
  rw [Nat.cast_sub (show b ≤ i+j+2 by omega)] at h
  push_cast at h
  linarith only [h,pos_square_le i b,pos_square_le j b,Nat.cast_nonneg (α:=ℚ) b,
    Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) j]

theorem corner_cap (hb : b ≤ i+j) :
    ((corner i j b).card:ℚ) ≤ cap (i+j) b + 3*(i+j+1) := by
  unfold cap tri
  linarith only [corner_above hb,gap_square i j b]

theorem corner_slant (hd : 0 < d) (hi : i+j ≤ n/d) (hb : b ≤ n/d) :
    ((corner i j b).card:ℚ) ≤ slant n b d + 3*roundErr n d := by
  have he := corner_rational i j b
  have hk : ((i+j+2-b:ℕ):ℚ) ≤ ((n/d:ℕ):ℚ)+2-b := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show i+j+2-b+b ≤ n/d+2 by omega)
  have hs : (b:ℚ) ≤ ((n/d:ℕ):ℚ) := by exact_mod_cast hb
  have hu := div_floor n hd
  have hh : ((n/d:ℕ):ℚ)-b ≤ max ((n:ℚ)/d-b) 0 :=
    (show ((n/d:ℕ):ℚ)-b ≤ (n:ℚ)/d-b by linarith only [hu.1]).trans (le_max_left ..)
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hs) hh 2
  have hp := mul_le_mul hk (add_le_add_left hk 1)
    (show 0 ≤ ((i+j+2-b:ℕ):ℚ)+1 by positivity) (show 0 ≤ ((n/d:ℕ):ℚ)+2-b by linarith)
  unfold slant roundErr
  push_cast
  linarith only [he,hp,hsq,Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) (n/d),
    show (0:ℚ) ≤ ((i+1-b:ℕ):ℚ)*(((i+1-b:ℕ):ℚ)+1) by positivity,
    show (0:ℚ) ≤ ((j+1-b:ℕ):ℚ)*(((j+1-b:ℕ):ℚ)+1) by positivity]

theorem corner_weight {x : ℚ} (hx : 0 ≤ x) (hm : M ≤ P) (he : x*P = (M:ℚ))
    (hd : 0 < d) (j b : ℕ) :
    ((corner (M/d) j b).card:ℚ) ≤ x*(corner (P/d) j b).card + (j+1) := by
  have hm' : M/d ≤ P/d := Nat.div_le_div_right hm
  have h1 : (((P/d:ℕ):ℚ)+1)*(corner (M/d) j b).card ≤
      (((M/d:ℕ):ℚ)+1)*(corner (P/d) j b).card := by
    exact_mod_cast corner_chord hm' j b
  have h2 : ((corner (P/d) j b).card:ℚ) ≤ (((P/d:ℕ):ℚ)+1)*(j+1) := by
    exact_mod_cast corner_rectangle (P/d) j b
  have h3 : ((M/d:ℕ):ℚ) ≤ x*(((P/d:ℕ):ℚ)+1) := by
    apply (div_floor M hd).1.trans
    rw [← he,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_floor P hd).2 hx
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℚ) (corner (P/d) j b).card)
  apply (mul_le_mul_iff_right₀ (show 0 < ((P/d:ℕ):ℚ)+1 by positivity)).mp
  linarith only [h1,h2,h4]

end
end Conjectures.Erdos272
