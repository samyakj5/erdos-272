module

public import LeanNext.StarInterval
public import Conjectures.Erdos272.CoprimeChecked

/-!
paper/tex/pairs.tex, (eq:pairs-window), the primitive-pair charges.
Check lower bounds for StarInterval's sliding minima using local
inequalities on the previously verified coprime plane. A prefix of
point charges requires only its two consecutive values at each test.
Rows may be checked in disjoint blocks, without trusting their packing.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarIntervalTable
open Finset ReserveGrid PairWindow StarInterval
open scoped BigOperators

structure Table where
  points : ℕ → ℕ → ℕ
  within : ℕ → ℕ → ℕ
  across : ℕ → ℕ → ℕ

def entry (row j : ℕ) := (row >>> (16*j)) % 65536

def packed (points within across : ℕ → ℕ) : Table where
  points t i := entry (points t) i
  within b t := entry (within t) b
  across a t := entry (across t) a

def packedRoot (rows : ℕ → ℕ) (l r : ℕ) := entry (rows r) l

def whole (D : Table) (a b : ℕ) := D.within a a + D.within b b + D.across a b
def clipped (D : Table) (a b t : ℕ) := D.within b t + D.across a t

def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && scan f i

variable {N start len a b t l r x y i : ℕ} {D : Table} {rows : ℕ → ℕ}
  {α p q β : ℤ}

theorem scan_sound {f : ℕ → Bool} (h : scan f len = true) (hi : i < len) :
    f i = true := by
  induction len with
  | zero => omega
  | succ j ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : i ≤ j) with he|he
    · exact he.symm ▸ h.1
    exact ih h.2 he

theorem scan_block {f : ℕ → Bool} (h : scan (fun j => f (start+j)) len = true)
    (hl : start ≤ i) (hu : i < start+len) : f i = true := by
  have he := scan_sound h (show i-start < len by omega)
  rwa [Nat.add_sub_of_le hl] at he

noncomputable section

def root (l r : ℕ) :=
  Plane.atCell l l / 2 + Plane.atCell r r / 2 + Plane.atCell l r

def rootRow (N : ℕ) (rows : ℕ → ℕ) (r : ℕ) :=
  scan (fun l => packedRoot rows l r == root l r) (N-r+1)

def rootChecks (N : ℕ) (rows : ℕ → ℕ) (start len : ℕ) :=
  scan (fun j => rootRow N rows (start+j)) len

def RootReady (N : ℕ) (rows : ℕ → ℕ) : Prop := ∀ r ≤ N, rootRow N rows r = true

theorem rootChecked (h : rootChecks N rows start len = true)
    (hl : start ≤ r) (hu : r < start+len) : rootRow N rows r = true :=
  scan_block (f := rootRow N rows) h hl hu

theorem packedRoot_eq (h : RootReady N rows) (l r : ℕ) (hsize : l+r ≤ N) :
    packedRoot rows l r = root l r := by
  have he := h r (by omega)
  unfold rootRow at he
  have hcell := scan_sound he (show l < N-r+1 by omega)
  exact beq_iff_eq.mp hcell

def fastRect (x a y b : ℕ) :=
  Plane.atCell (x+a) (y+b) + Plane.atCell x y -
    (Plane.atCell x (y+b) + Plane.atCell (x+a) y)

def fastSame (x b : ℕ) := fastRect x b x b / 2

/-- Point j+1 may use any suffix starting strictly after j+1. -/
def pointsRow (N : ℕ) (D : Table) (t : ℕ) :=
  scan (fun j =>
    scan (fun z => decide (D.points t (j+1) ≤ D.points t j + fastRect j 1 (j+1+z) t))
      (N-t-j)) (N-t)

def withinRow (N : ℕ) (D : Table) (t : ℕ) :=
  scan (fun v =>
    scan (fun y => decide (D.within (v+t) t ≤ fastSame y (v+t) - fastSame y v))
      (N-(v+t)+1)) (N-t+1)

def acrossRow (N : ℕ) (D : Table) (t : ℕ) :=
  scan (fun a =>
    scan (fun x => decide (D.across a t + D.points t x ≤ D.points t (x+a)))
      (N-t-a+1)) (N-t+1)

def row (N : ℕ) (D : Table) (t : ℕ) :=
  pointsRow N D t && (withinRow N D t && acrossRow N D t)

def checks (N : ℕ) (D : Table) (start len : ℕ) :=
  scan (fun j => row N D (start+j)) len

structure Ready (N : ℕ) (D : Table) : Prop where
  bound : N ≤ 574
  valid : ∀ t ≤ N, row N D t = true

theorem checked (h : checks N D start len = true) (hl : start ≤ t)
    (hu : t < start+len) : row N D t = true :=
  scan_block (f := row N D) h hl hu

private theorem fast_eq (hx : x+a ≤ 574) (hy : y+b ≤ 574) :
    fastRect x a y b = rectangle x a y b := by
  have h1 : x ≤ 574 := by omega
  have h2 : y ≤ 574 := by omega
  rw [fastRect, Plane.verified Plane.checked hx hy, Plane.verified Plane.checked h1 h2,
    Plane.verified Plane.checked h1 hy, Plane.verified Plane.checked hx h2]
  rfl

private theorem fastSame_eq (h : x+b ≤ 574) : fastSame x b = same x b := by
  rw [fastSame, fast_eq h h, same]

private theorem using_min {n : ℕ} (f : ℕ → ℕ) {P : ℕ → Prop}
    (h : ∀ i ≤ n, P (f i)) : P (leastAt n f) := by
  have hm : leastAt n f ∈ (range (n+1)).image f := min'_mem _ _
  obtain ⟨i, hi, he⟩ := mem_image.mp hm
  exact he ▸ h i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem point_step (h : Ready N D) (hi : i+1+t ≤ N) :
    D.points t (i+1) ≤ D.points t i + pointCost N t (i+1) := by
  have hv := h.valid t (by omega)
  rw [row, Bool.and_eq_true] at hv
  have hs := hv.1
  unfold pointsRow at hs
  have hr := scan_sound hs (show i < N-t by omega)
  unfold pointCost
  refine using_min _ (P := fun z => D.points t (i+1) ≤ D.points t i + z) ?_
  intro z hz
  have he : D.points t (i+1) ≤ D.points t i + fastRect i 1 (i+1+z) t :=
    of_decide_eq_true (scan_sound hr (show z < N-t-i by omega))
  have := h.bound
  rw [fast_eq (by omega) (by omega)] at he
  exact he

theorem point_sum (h : Ready N D) (hx : x+a+t ≤ N) :
    D.points t (x+a) ≤ D.points t x + ∑ i ∈ stripe x a, pointCost N t i.toNat := by
  induction a with
  | zero =>
    have he : stripe x 0 = ∅ := by simp [stripe, Plane.seg]
    rw [he, sum_empty, Nat.add_zero, Nat.add_zero]
  | succ a ih =>
    have he : stripe x (a+1) = insert ((x+a+1:ℕ):ℤ) (stripe x a) := by
      ext i
      simp only [stripe, Plane.seg, mem_Ioc, mem_insert]
      omega
    have hn : ((x+a+1:ℕ):ℤ) ∉ stripe x a := by
      simp only [stripe, Plane.seg, mem_Ioc]
      omega
    rw [he, sum_insert hn, Int.toNat_natCast, ← Nat.add_assoc x a 1]
    have := point_step (i := x+a) (t := t) h (by omega)
    have := ih (by omega)
    omega

theorem within_le (h : Ready N D) (hb : b ≤ N) (ht : t ≤ b) :
    D.within b t ≤ within N b t := by
  have hv := h.valid t (by omega)
  rw [row, Bool.and_eq_true, Bool.and_eq_true] at hv
  have hs := hv.2.1
  unfold withinRow at hs
  have hr := scan_sound hs (show b-t < N-t+1 by omega)
  rw [Nat.sub_add_cancel ht] at hr
  unfold within
  refine using_min _ (P := fun z => D.within b t ≤ z) ?_
  intro y hy
  have he : D.within b t ≤ fastSame y b - fastSame y (b-t) :=
    of_decide_eq_true (scan_sound hr (show y < N-b+1 by omega))
  have := h.bound
  rwa [fastSame_eq (by omega), fastSame_eq (by omega)] at he

theorem across_le (h : Ready N D) (ha : a+t ≤ N) : D.across a t ≤ across N a t := by
  have hv := h.valid t (by omega)
  rw [row, Bool.and_eq_true, Bool.and_eq_true] at hv
  have hs := hv.2.2
  unfold acrossRow at hs
  have hr := scan_sound hs (show a < N-t+1 by omega)
  unfold across
  refine using_min _ (P := fun z => D.across a t ≤ z) ?_
  intro x hx
  have he : D.across a t + D.points t x ≤ D.points t (x+a) :=
    of_decide_eq_true (scan_sound hr (show x < N-t-a+1 by omega))
  have := point_sum (x := x) h (show x+a+t ≤ N by omega)
  omega

private theorem first (l : ℕ) (hl : l ≤ 574) : Plane.atCell l l / 2 = same 0 l := by
  rw [Plane.verified Plane.checked hl hl, same, rectangle_eq]
  simp only [Plane.pref, ordered, stripe, Nat.zero_add]

theorem root_lower (h : Ready N D) (l r : ℕ) (hsize : l+r ≤ N) :
    root l r ≤ (prim l r).card := by
  have := h.bound
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  have ht := StarInterval.root_lower l r hsize
  rw [StarInterval.rootPrice, ite_eq_left hsize] at ht
  rw [root, first l hl, first r hr, Plane.verified Plane.checked hl hr]
  exact ht

theorem whole_le (h : Ready N D) (hs : a+b ≤ N) : whole D a b ≤ emptyPrice N a b :=
  Nat.add_le_add (Nat.add_le_add (within_le h (by omega) le_rfl)
    (within_le h (by omega) le_rfl)) (across_le h hs)

theorem clipped_le (h : Ready N D) (hs : a+b ≤ N) (ht : t ≤ b) :
    clipped D a b t ≤ visitorPrice N a b t :=
  Nat.add_le_add (within_le h (by omega) ht) (across_le h (by omega))

theorem empty_lower (h : Ready N D) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q)
    (hb : q ≤ β) (hn : β ≤ N) :
    whole D (p-α).toNat (β-q).toNat ≤ primitiveCount (active α p q β) :=
  (whole_le h (by omega)).trans (StarInterval.empty_lower ha hp hq hb hn)

theorem visitor_lower (h : Ready N D) (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q)
    (hb : q ≤ β) (hn : β ≤ N) (hr : p ≤ (r:ℤ)) :
    clipped D (p-α).toNat (β-q).toNat (β-max q (r:ℤ)).toNat +
        primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) ≤ primitiveCount (active α p q β) :=
  (Nat.add_le_add_right (clipped_le h (by omega) (by omega)) _).trans
    (StarInterval.visitor_lower ha hp hq hb hn hr)

end
end Conjectures.Erdos272.Middle.StarIntervalTable
