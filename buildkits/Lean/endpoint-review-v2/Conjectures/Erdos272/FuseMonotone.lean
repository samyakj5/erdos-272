module

public import Conjectures.Erdos272.SparkCheck

/-! Monotonicity of the column alternatives for a supplied numerical choice. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Fuse
open Spark
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}


open Crest

theorem upper {x y j : ℕ} (h : x ≤ y) : up x j ≤ up y j :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem dist (P Q j : ℕ) (hj : 0 < j) :
    (P+1-Q)/j ≤ (P-Q)/j + 1 := by
  have he := Nat.lt_mul_div_succ (P-Q) hj
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hj, Nat.succ_mul]
  rw [mul_comm j] at he
  omega

theorem credit_step (m s g P L : ℕ) (hm : 2 ≤ m) :
    credit m s g (P+1) L ≤ credit m s g P L + 1 := by
  have h := dist P (running earlier s*g) (m-1) (by omega)
  unfold credit
  omega

theorem adjust (hw : 256 ≤ w) (hc : B ≤ A+1) (p z : ℕ) :
    up (z+(w-128)*p-128*A) w ≤ up (z+(w-128)*(p+1)-128*B) w := by
  apply upper
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem line_mono {m : ℕ} (hr : 6 ≤ r) (hv : 8 ≤ v) (hm : 2 ≤ m) (hp : P ≤ Q) :
    Crest.line v s r g u P (credit m s g P L) ≤ Crest.line v s r g u Q (credit m s g Q L) := by
  have hw : 256 ≤ (16*r-64)*v :=
    (show 256 ≤ 32*8 by decide).trans (Nat.mul_le_mul (by omega) hv)
  induction Q, hp using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih => exact ih.trans (adjust hw (credit_step m s g q L hm) q _)

theorem arc_mono (hs : 3 ≤ s) (hp : P ≤ Q) :
    Crest.arc k s g u P L ≤ Crest.arc k s g u Q L := by
  have hv : 8 ≤ Pine.units k s := by
    unfold Pine.units Pine.factor
    split <;> omega
  have hm : 2 ≤ max 5 (Crest.rate k s) := by omega
  unfold Crest.arc
  exact min_le_min le_rfl
    (min_le_min (line_mono (by decide) hv hm hp)
      (min_le_min (line_mono (by decide) hv hm hp) (line_mono (by decide) hv hm hp)))

end ShortBound.Fuse
end
end Conjectures.Erdos272
