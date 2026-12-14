module

public import LeanNext.StarBoxes

/-!
paper/tex/pairs.tex, (eq:pairs-window) and Proposition pairs-pre.
Certification of the width table used at price leaves. For a fixed
right extent the maximum through price, before the deletion at zero,
is convex in the left active width. Certify that each affine function
lies below the table by checking the point of least slack and its two
neighbors. The remaining comparisons separate by the two active widths.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSplit
open StarBoxes StarWidths
noncomputable section

structure Data where
  root : ℕ → ℕ → ℕ
  within : ℕ → ℕ → ℕ
  across : ℕ → ℕ → ℕ

structure Hull where
  y : ℕ → ℕ → ℕ
  pick : ℕ → ℕ → ℕ
  clip : ℕ → ℕ → ℕ

def dataLoss (D : Data) : Loss :=
  ⟨D.root,fun a b => D.within a a + D.within b b + D.across a b,
    fun a b t => D.within b t + D.across a t⟩

def offset : ℕ := 2^24
def packed (bits : ℕ) (rows : ℕ → ℕ) (i j : ℕ) := rows i / 2^(bits*j) % 2^bits

def allFrom (f : ℕ → Bool) (first : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => allFrom f first k && f (first+k)

def Pass (f : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i : ℕ, start ≤ i → i < stop → f i = true

variable {f : ℕ → Bool} {start mid stop len N l r i j a b v : ℕ}
  {D : Data} {H : Hull} {S : Sheet}

theorem checked (h : allFrom f start len = true) (size : stop ≤ start+len) :
    Pass f start stop := by
  induction len generalizing stop with
  | zero =>
    intro i hl hu
    omega
  | succ k ih =>
    rw [allFrom,Bool.and_eq_true] at h
    intro i hl hu
    by_cases he : i = start+k
    · exact he.symm ▸ h.2
    have hs : i < start+k := by omega
    exact ih h.1 le_rfl i hl hs

theorem combine (left : Pass f start mid) (right : Pass f mid stop) : Pass f start stop := by
  intro i hl hu
  rcases lt_or_ge i mid with h|h
  · exact left i hl h
  exact right i h hu

/-- The one-dimensional lemma used to certify an entire row of
supporting inequalities from one local minimum. -/
theorem minimum (F : ℕ → ℕ)
    (convex : ∀ j, j+2 < r → 2*F (j+1) ≤ F j + F (j+2))
    (hi : i < r) (left : i = 0 ∨ F i ≤ F (i-1))
    (right : r ≤ i+1 ∨ F i ≤ F (i+1)) (hj : j < r) : F i ≤ F j := by
  rcases le_total i j with h|h
  · have step (k : ℕ) (hk : i ≤ k) : k+1 < r → F k ≤ F (k+1) := by
      induction k, hk using Nat.le_induction with
      | base => omega
      | succ k _ ih =>
        intro hu
        have := ih (by omega)
        have := convex k hu
        change F (k+1) ≤ F (k+2)
        omega
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by omega)).trans (step k hk hj)
  have prev (k : ℕ) (hk : k < i) : F (k+1) ≤ F k := by
    by_contra! bad
    have inc (x : ℕ) (hx : k ≤ x) : x < i → F x < F (x+1) := by
      induction x, hx using Nat.le_induction with
      | base => exact fun _ => bad
      | succ x _ ih =>
        intro hlt
        have := ih (by omega)
        have := convex x (by omega)
        change F (x+1) < F (x+2)
        omega
    have contra := inc (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at contra
    omega
  have walk (k : ℕ) (hk : j ≤ k) : k ≤ i → F k ≤ F j := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hlt => (prev k (by omega)).trans (ih (by omega))
  exact walk i h le_rfl

def tilt (H : Hull) (l r a : ℕ) := H.y r a + 105*(l+1)*a

def pickOK (D : Data) (H : Hull) (r l : ℕ) : Bool :=
  let i := H.pick l r
  let v := tilt H l r i
  decide (i < r ∧ (i = 0 ∨ v ≤ tilt H l r (i-1)) ∧
    (r ≤ i+1 ∨ v ≤ tilt H l r (i+1)) ∧
    offset + 105*(l+1)*r ≤ v + 100 * D.root l r)

def checkRoot (D : Data) (H : Hull) (N r : ℕ) : Bool :=
  allFrom (fun j => decide (2 * H.y r (j+1) ≤ H.y r j + H.y r (j+2))) 0 (r-2) &&
    allFrom (pickOK D H r) 0 (N-r+1)

theorem root_bound (ok : checkRoot D H N r = true) (hl : l+r ≤ N) (ha : a < r) :
    offset + 105*(l+1)*(r-a) ≤ H.y r a + 100 * D.root l r := by
  rw [checkRoot,Bool.and_eq_true] at ok
  have conv (j : ℕ) (hj : j+2 < r) :
      2 * tilt H l r (j+1) ≤ tilt H l r j + tilt H l r (j+2) := by
    have h := of_decide_eq_true (checked ok.1 le_rfl j (Nat.zero_le _) (by omega))
    unfold tilt
    rw [Nat.mul_add (105*(l+1)) j 1,Nat.mul_add (105*(l+1)) j 2]
    omega
  have hp := checked ok.2 le_rfl l (Nat.zero_le _) (by omega)
  simp only [pickOK,decide_eq_true_eq] at hp
  obtain ⟨hi,left,right,hprice⟩ := hp
  have hmin := minimum (tilt H l r) conv hi left right ha
  have split : 105*(l+1)*r = 105*(l+1)*(r-a) + 105*(l+1)*a := by
    rw [← Nat.mul_add,Nat.sub_add_cancel ha.le]
  rw [split] at hprice
  unfold tilt at hprice hmin
  omega

def deleted (a : ℕ) := if a = 0 then 105 else 0

def checkClip (H : Hull) (N a : ℕ) : Bool :=
  decide (H.y (a+1) a ≤ H.clip a 0 + deleted a) &&
  (allFrom (fun v => decide (H.y (a+v+2) a ≤ H.clip a v + deleted a)) 0 (N-a-1) &&
   allFrom (fun v => decide (H.clip a (v+1) ≤ H.clip a v)) 0 (N-a-2))

theorem clip_bound (ok : checkClip H N a = true)
    (hn : r ≤ N) (hr : a+1 ≤ r) (hv : 0 < v → a+v+2 ≤ r) :
    H.y r a ≤ H.clip a v + deleted a := by
  simp only [checkClip,Bool.and_eq_true] at ok
  by_cases low : r = a+1
  · have he : v = 0 := by omega
    rw [low,he]
    exact of_decide_eq_true ok.1
  let k := r-a-2
  have hk : k ≤ N-a-2 := by unfold k; omega
  have vk : v ≤ k := by unfold k; omega
  have anti (j : ℕ) (hj : v ≤ j) : j ≤ N-a-2 → H.clip a j ≤ H.clip a v := by
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hu
      exact (of_decide_eq_true (checked ok.2.2 le_rfl j (Nat.zero_le _) (by omega))).trans
        (ih (by omega))
  have h := of_decide_eq_true (checked ok.2.1 le_rfl k (Nat.zero_le _) (by omega))
  rw [show a+k+2 = r by unfold k; omega] at h
  exact h.trans (Nat.add_le_add_right (anti k vk hk) _)

theorem deletion (hr : a+1 ≤ r) :
    105 * cellsAt a l r + deleted a = 105*(l+1)*(r-a) := by
  unfold cellsAt deleted
  rw [Nat.mul_assoc]
  have hpos := Nat.mul_pos (show 0 < l+1 by omega) (show 0 < r-a by omega)
  by_cases ha : a = 0
  · rw [ite_eq_left ha,ite_eq_left ha]
    omega
  rw [ite_eq_right ha,ite_eq_right ha]
  omega

theorem clipped_root (roots : Pass (checkRoot D H N) 1 (N+1))
    (clips : Pass (checkClip H N) 0 (N-1))
    (ha : a+2 ≤ N) (hl : l+r ≤ N) (hr : a+1 ≤ r)
    (hv : 0 < v → a+v+2 ≤ r) :
    offset + 105 * cellsAt a l r ≤ H.clip a v + 100 * D.root l r := by
  have hx := root_bound (roots r (by omega) (by omega)) hl (show a < r by omega)
  have hy := clip_bound (clips a (Nat.zero_le _) (by omega)) (by omega) hr hv
  have hz := deletion (l:=l) hr
  omega

def checkPair (D : Data) (H : Hull) (S : Sheet) (a b : ℕ) : Bool :=
  let c := S.cap (a+b) (max a b)
  let V := 105*((a+1)*(b+1))
  decide (V ≤ c + 100 * (D.within a a + D.within b b + D.across a b)) &&
  allFrom (fun v => decide (V + H.clip a v ≤
    c + offset + 100 * (D.within b (b-v) + D.across a (b-v)))) 0 (b+1)

def checkWidth (D : Data) (H : Hull) (S : Sheet) (a : ℕ) : Bool :=
  allFrom (checkPair D H S a) 0 (S.top-a-1)

def checkMono (S : Sheet) (s : ℕ) : Bool :=
  allFrom (fun t => decide (max (S.cap (s-1) t) (S.cap s (t-1)) ≤ S.cap s t)) 0 (S.top+1)

theorem price (roots : Pass (checkRoot D H S.top) 1 (S.top+1))
    (clips : Pass (checkClip H S.top) 0 (S.top-1))
    (widths : Pass (checkWidth D H S) 0 (S.top-1)) (size : a+b+2 ≤ S.top) :
    Price (dataLoss D) S.top 105 a b (S.cap (a+b) (max a b) : ℤ) := by
  have hw := widths a (Nat.zero_le _) (by omega)
  unfold checkWidth at hw
  have hp := checked hw le_rfl b (Nat.zero_le _) (by omega)
  simp only [checkPair,Bool.and_eq_true,decide_eq_true_eq] at hp
  have V : volume 105 a b = ((105*((a+1)*(b+1)) : ℕ) : ℤ) := by
    exact (Nat.cast_mul (105:ℕ) ((a+1)*(b+1))).symm
  constructor
  · rw [V]
    change ((105*((a+1)*(b+1)) : ℕ) : ℤ) -
      100 * ((D.within a a + D.within b b + D.across a b : ℕ) : ℤ) ≤ _
    have := hp.1
    omega
  intro v hv l r hl hr hclip
  have ht := of_decide_eq_true (checked hp.2 le_rfl v (Nat.zero_le _) (by omega))
  have hu := clipped_root roots clips (by omega) hl hr hclip
  rw [V,StarWidths.base]
  have hc : (↑(105:ℕ) : ℤ) * (cellsAt a l r : ℤ) = ((105*cellsAt a l r : ℕ) : ℤ) :=
    (Nat.cast_mul _ _).symm
  rw [hc]
  change ((105*((a+1)*(b+1)) : ℕ) : ℤ) +
      (((105*cellsAt a l r : ℕ) : ℤ) - 100 * (D.root l r : ℤ)) -
      100 * ((D.within b (b-v) + D.across a (b-v) : ℕ) : ℤ) ≤ _
  omega

theorem prefix_le (mono : Pass (checkMono S) 0 (S.top-1))
    {s t : ℕ} (hs : s+2 ≤ S.top) (ht : t ≤ S.top) (hi : i ≤ s) (hj : j ≤ t) :
    S.cap i j ≤ S.cap s t := by
  have step (p q : ℕ) (hp : p+2 ≤ S.top) (hq : q ≤ S.top) :
      max (S.cap (p-1) q) (S.cap p (q-1)) ≤ S.cap p q := by
    have h := mono p (Nat.zero_le _) (by omega)
    unfold checkMono at h
    exact of_decide_eq_true (checked h le_rfl q (Nat.zero_le _) (by omega))
  apply le_trans (b := S.cap s j)
  · induction s, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ x _ ih =>
      have hx := (max_le_iff.mp (step (x+1) j hs (hj.trans ht))).1
      exact (ih (by omega)).trans hx
  induction t, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
    have hy := (max_le_iff.mp (step s (y+1) hs ht)).2
    exact (ih (by omega)).trans hy

theorem certified (safe : StarWidths.Safe S.top (dataLoss D))
    (roots : Pass (checkRoot D H S.top) 1 (S.top+1))
    (clips : Pass (checkClip H S.top) 0 (S.top-1))
    (widths : Pass (checkWidth D H S) 0 (S.top-1))
    (mono : Pass (checkMono S) 0 (S.top-1)) : Certified S := by
  refine ⟨dataLoss D,safe,prefix_bounds ?_ ?_⟩
  · intro i j s t
    exact prefix_le mono
  intro a b
  exact price roots clips widths

end
end Conjectures.Erdos272.Middle.StarSplit
