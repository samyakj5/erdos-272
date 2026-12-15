module

public import LeanNext.SevenBridgeSeparator
public import LeanNext.GramBridgeRate

/-!
Numerical bounds for each small step in Proposition lg:seven. The
unseen portion of the board is kept in a separate band. It raises
the possible cost of hidden cores but reduces the number of missing
ordinary intervals inside the visible region.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset ShortBound Holes CloseRows
open scoped Classical BigOperators
noncomputable section

variable {n k d b D o p : ℕ} {A G : Family} {a : ℤ}

def radius (n D o : ℕ) := Nat.sqrt (D-o*(2*n+2-o))/2

def midSize (n d D o p : ℕ) :=
  let r := radius n D o
  let t := r+3*d
  if 2*t ≤ n-p ∧ 4*t*(n-o+1-t)+D < (n+1)^2 then 2*r+1 else n

private theorem budget {x y R : ℕ} (xle : o ≤ x) (xn : x ≤ n)
    (bill : (n+1)^2 ≤ 4*y + D) (radius_eq : R = radius n D o) :
    (n-x+1)^2 < 4*y+4*(R+1)^2 := by
  have calc₁ : (n-x+1)^2 + o*(2*n+2-o) ≤ (n+1)^2 := by
    have mono := Nat.pow_le_pow_left (show n-x+1 ≤ n-o+1 by omega) 2
    apply (Nat.add_le_add_right mono _).trans
    have no : o ≤ n := xle.trans xn
    have eq₁ : n-o+o = n := Nat.sub_add_cancel no
    have eq₂ : 2*n+2-o+o = 2*n+2 := Nat.sub_add_cancel (by omega)
    nlinarith only [eq₁,eq₂,congrArg (fun z => z*o) eq₂,
      congrArg (fun z => z^2) eq₁,congrArg (fun z => z*o) eq₁]
  let U := D-o*(2*n+2-o)
  have sq : U < (Nat.sqrt U+1)*(Nat.sqrt U+1) := Nat.lt_succ_sqrt _
  have rr : R = Nat.sqrt U/2 := radius_eq
  have sub : Nat.sqrt U + 1 ≤ 2*(R+1) := by omega
  have sm : U < 4*(R+1)^2 := sq.trans_le
    ((Nat.mul_le_mul sub sub).trans_eq (by ring))
  unfold U at sm
  omega

theorem mid_ok (l : Atlas n A a) (dd : deficit n A ≤ D)
    (ol : o ≤ (exterior n A).card) (oh : (exterior n A).card ≤ p) :
    Hides n d (midSize n d D o p) A := by
  have cut := l.cut
  have money : deficit n A + 4*A.card = (n+1)^2 := l.eq
  unfold midSize
  dsimp only
  split
  · rename_i check
    obtain ⟨geo,room⟩ := check
    refine .inr ⟨radius n D o,le_rfl,by omega,?_,budget ol (by omega) (by omega) rfl⟩
    let t := radius n D o + 3*d
    have sub := Nat.mul_le_mul_left (4*t)
      (show n-(exterior n A).card+1-t ≤ n-o+1-t by omega)
    rw [mul_assoc] at sub
    change t*(n-(exterior n A).card+1-t) < A.card
    change 4*t*(n-o+1-t)+D < (n+1)^2 at room
    omega
  exact .inl le_rfl

def missed (n d D : ℕ) :=
  let t := n+1-4*d
  let u := t-Nat.sqrt (t*t-D)
  if 4*d ≤ n ∧ u < t ∧ D ≤ u*(2*t-u) then 1+D/(2*t-u) else n

theorem missed_ok (l : Atlas n A a) (hd : 0 < d) (dd : deficit n A ≤ D) :
    (GramBridge.failed n d A a).card ≤ missed n d D := by
  let t := n+1-4*d
  let u := t-Nat.sqrt (t*t-D)
  unfold missed
  dsimp only
  split
  · rename_i check
    obtain ⟨narrow,small,cap⟩ := check
    change u < t at small
    have bound := GramBridge.failure_rate l hd narrow small (dd.trans cap)
    change (2*t-u)*(GramBridge.failed n d A a).card ≤ deficit n A+(2*t-u) at bound
    have pay : ((GramBridge.failed n d A a).card-1) ≤ D/(2*t-u) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*t-u)).mpr
      rw [mul_comm,Nat.mul_sub,mul_one]
      omega
    change _ ≤ 1+D/(2*t-u)
    omega
  exact (card_filter_le ..).trans_eq (card_board n)

def lowPrice (n k b d D o p : ℕ) :=
  let v := missed n d D
  min (2*b*v) (Pine.units k 2*v+16*b) +
    (if p < (k-6)*d then 0 else midSize n d D o p*(p/(k-5)))

theorem low_price (l : Data n k A G a) (base : Hit.Base G b) (low : 9 ≤ k)
    (hd : 0 < d) (dd : deficit n A ≤ D)
    (ol : o ≤ (exterior n A).card) (oh : (exterior n A).card ≤ p) :
    (atStep G 2 d).card ≤ lowPrice n k b d D o p := by
  have sub : atStep G 2 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have cut := low_step l (l.make (by omega : 3*2+2 ≤ k) hd) sub
    (base.sub sub) (by omega) (.inr (mid_ok l.atlas dd ol oh)) (missed_ok l.atlas hd dd)
  apply cut.trans
  unfold lowPrice
  apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  rename_i no
  rw [ite_eq_right (show ¬ p < (k-6)*d by omega)]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right oh)

end
end Conjectures.Erdos272.Middle.SevenBridge
