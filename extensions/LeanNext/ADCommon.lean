module

public import LeanNext.StarIntervalTable

/-!
paper/tex/pairs.tex, (eq:pairs-window). The left active interval and
the untouched right suffix have one common relative position. Their
primitive cross-pairs therefore cost at least the minimum over whole
rectangles. The left interval ends at p−1 and the right begins after
q ≥ p, so the two offsets satisfy the strict inequality x+a < y.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADCommon
open Finset ReserveGrid PairWindow StarInterval
open StarIntervalTable (Table whole clipped fastRect fastSame withinRow scan scan_sound scan_block)
open scoped Classical BigOperators
noncomputable section

variable {N start len x a y b t r : ℕ} {D : Table} {α p q β : ℤ}

/-- A bound for the whole left interval against one right suffix.
This interface does not prescribe how the bound is certified. -/
structure Ready (N : ℕ) (D : Table) : Prop where
  bound : N ≤ 574
  inside : ∀ t ≤ N, withinRow N D t = true
  across : ∀ x a y t, x+a < y → y+t ≤ N → D.across a t ≤ rectangle x a y t

/-- y = x+a+1+z traverses all permitted offsets of the right suffix. -/
def band (N : ℕ) (D : Table) (t a : ℕ) :=
  if D.across a t = 0 then true else
    scan (fun x => scan (fun z =>
      decide (D.across a t ≤ fastRect x a (x+a+1+z) t)) (N-t-a-x)) (N-t-a)

def acrossRow (N : ℕ) (D : Table) (t : ℕ) := scan (band N D t) (N-t)

def row (N : ℕ) (D : Table) (t : ℕ) :=
  withinRow N D t && acrossRow N D t

def checks (N : ℕ) (D : Table) (start len : ℕ) :=
  scan (fun j => row N D (start+j)) len

theorem checked (h : checks N D start len = true) (hl : start ≤ t)
    (hu : t < start+len) : row N D t = true :=
  scan_block (f := row N D) h hl hu

/-- Long rows may be checked in contiguous blocks of left lengths. -/
def part (N : ℕ) (D : Table) (t start len : ℕ) :=
  scan (fun i => band N D t (start+i)) len

def Piece (N : ℕ) (D : Table) (t lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → band N D t i = true

theorem piece (h : part N D t start len = true) : Piece N D t start (start+len) := by
  intro i hi hl
  exact scan_block (f := band N D t) (start := start) (len := len) h hi hl

theorem merge {m : ℕ} (left : Piece N D t a m) (right : Piece N D t m b) :
    Piece N D t a b := by
  intro i hi hu
  rcases lt_or_ge i m with h|h
  · exact left i hi h
  exact right i h hu

private theorem full_scan {f : ℕ → Bool} {n : ℕ} (h : ∀ i < n, f i = true) :
    scan f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

theorem complete (hi : withinRow N D t = true) (hc : Piece N D t 0 (N-t)) :
    row N D t = true := by
  rw [row,Bool.and_eq_true]
  exact ⟨hi,full_scan (f := band N D t) (n := N-t) (fun i => hc i (Nat.zero_le i))⟩

structure Exact (N : ℕ) (D : Table) : Prop where
  bound : N ≤ 574
  valid : ∀ t ≤ N, row N D t = true

theorem fast_eq (hx : x+a ≤ 574) (hy : y+b ≤ 574) :
    fastRect x a y b = rectangle x a y b := by
  have h1 : x ≤ 574 := by omega
  have h2 : y ≤ 574 := by omega
  rw [fastRect, Plane.verified Plane.checked hx hy, Plane.verified Plane.checked h1 h2,
    Plane.verified Plane.checked h1 hy, Plane.verified Plane.checked hx h2]
  rfl

private theorem fastSame_eq (h : x+b ≤ 574) : fastSame x b = same x b := by
  rw [fastSame, fast_eq h h, same]

theorem Exact.ready (h : Exact N D) : Ready N D := by
  refine ⟨h.bound,?_,?_⟩
  · intro t ht
    have hv := h.valid t ht
    rw [row,Bool.and_eq_true] at hv
    exact hv.1
  intro x a y t gap span
  have hv := h.valid t (by omega)
  rw [row,Bool.and_eq_true] at hv
  have ha := hv.2
  unfold acrossRow at ha
  have hx := scan_sound ha (show a < N-t by omega)
  by_cases z : D.across a t = 0
  · rw [z]
    exact Nat.zero_le _
  rw [band,ite_eq_right z] at hx
  have hz := scan_sound hx (show x < N-t-a by omega)
  have hc : D.across a t ≤ fastRect x a (x+a+1+(y-(x+a+1))) t :=
    of_decide_eq_true (scan_sound hz (show y-(x+a+1) < N-t-a-x by omega))
  have := h.bound
  rwa [Nat.add_sub_of_le (show x+a+1 ≤ y by omega),fast_eq (by omega) (by omega)] at hc

theorem across_le (h : Ready N D) (gap : x+a < y) (span : y+t ≤ N) :
    D.across a t ≤ rectangle x a y t := h.across x a y t gap span

theorem within_le (h : Ready N D) (span : y+b ≤ N) (ht : t ≤ b) :
    D.within b t + same y (b-t) ≤ same y b := by
  have hv := h.inside t (by omega)
  unfold withinRow at hv
  have hr := scan_sound hv (show b-t < N-t+1 by omega)
  rw [Nat.sub_add_cancel ht] at hr
  have he : D.within b t ≤ fastSame y b - fastSame y (b-t) :=
    of_decide_eq_true (scan_sound hr (show y < N-b+1 by omega))
  have := h.bound
  rw [fastSame_eq (by omega),fastSame_eq (by omega)] at he
  have mono : same y (b-t) ≤ same y b := by
    rw [same_eq,same_eq]
    have sub : stripe y (b-t) ⊆ stripe y b := by
      intro i hi
      simp only [stripe,Plane.seg,mem_Ioc] at hi ⊢
      omega
    exact card_le_card (filter_subset_filter _ (pairs_mono sub))
  omega

/-- Partition the cross-pairs into those already visible and those
whose right endpoint remains in the terminal suffix. -/
theorem cut (x a y : ℕ) (ht : t ≤ b) :
    rectangle x a y b = rectangle x a y (b-t) + rectangle x a (y+(b-t)) t := by
  have join : stripe y (b-t) ∪ stripe (y+(b-t)) t = stripe y b := by
    ext i
    simp only [stripe,Plane.seg,mem_Ioc,mem_union]
    omega
  have sep : Disjoint (stripe y (b-t)) (stripe (y+(b-t)) t) := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [stripe,Plane.seg,mem_Ioc] at hi hj
    omega
  rw [rectangle_eq,rectangle_eq,rectangle_eq,← join]
  exact Plane.split_right sep _

theorem empty_lower (h : Ready N D) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q)
    (hb : q ≤ β) (hn : β ≤ N) :
    whole D (p-α).toNat (β-q).toNat ≤ primitiveCount (active α p q β) := by
  rw [active_exact ha hp hq hb,whole]
  have left := within_le (y := (α-1).toNat) (b := (p-α).toNat) h (by omega) le_rfl
  have right := within_le (y := q.toNat) (b := (β-q).toNat) h (by omega) le_rfl
  have cross := h.across (α-1).toNat (p-α).toNat q.toNat (β-q).toNat (by omega) (by omega)
  omega

theorem visitor_lower (h : Ready N D) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q)
    (hb : q ≤ β) (hn : β ≤ N) (hr : p ≤ (r:ℤ)) :
    clipped D (p-α).toNat (β-q).toNat (β-max q (r:ℤ)).toNat +
        primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) ≤ primitiveCount (active α p q β) := by
  rw [clipped_exact ha hp hq hb hr,active_exact ha hp hq hb,clipped]
  have ht : (β-max q (r:ℤ)).toNat ≤ (β-q).toNat := by omega
  rw [show (min β (r:ℤ)-q).toNat = (β-q).toNat - (β-max q (r:ℤ)).toNat by omega]
  have right := within_le (y := q.toNat) h (by omega) ht
  have cross := h.across (α-1).toNat (p-α).toNat
    (q.toNat + ((β-q).toNat - (β-max q (r:ℤ)).toNat)) (β-max q (r:ℤ)).toNat
    (by omega) (by omega)
  have split := cut (α-1).toNat (p-α).toNat q.toNat ht
  omega

end
end Conjectures.Erdos272.Middle.ADCommon
