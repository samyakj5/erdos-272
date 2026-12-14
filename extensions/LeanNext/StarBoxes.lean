module

public import LeanNext.StarRanges
public import LeanNext.StarInterval
public import LeanNext.StarSieve

/-!
paper/tex/pairs.tex, Proposition pairs-pre, the finite test for a
positive star. A box certificate is a binary tree splitting the
board, minimum avoider size or common progression length. The executable
checker needs only integer comparisons and lookups in a sheet of width
prices. Each sheet requires one separate mathematical certification.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarBoxes
open Finset StarWidths StarRanges
open scoped BigOperators
noncomputable section

variable {N n m g A lo hi : ℕ} {D : Loss}

def interval (N : ℕ) : Loss :=
  ⟨StarInterval.rootPrice N,StarInterval.emptyPrice N,StarInterval.visitorPrice N⟩

def sieve (N : ℕ) : Loss :=
  ⟨fun l r => StarSieve.rootPrice (l+r),StarSieve.emptyPrice N,StarSieve.visitorPrice N⟩

theorem interval_safe (N : ℕ) : StarWidths.Safe N (interval N) :=
  ⟨fun l r h => StarInterval.root_lower l r h,
   fun _ _ _ _ => StarInterval.empty_lower,fun _ _ _ _ _ => StarInterval.visitor_lower⟩

theorem sieve_safe (N : ℕ) : StarWidths.Safe N (sieve N) :=
  ⟨fun l r _ => StarSieve.root_lower l r,
   fun _ _ _ _ => StarSieve.empty_lower,fun _ _ _ _ _ => StarSieve.visitor_lower⟩

structure Sheet where
  top : ℕ
  cap : ℕ → ℕ → ℕ

abbrev Book := ℕ → Sheet

def Bounds (S : Sheet) (D : Loss) : Prop :=
  ∀ s t a b : ℕ, s+2 ≤ S.top → t ≤ S.top → a+b ≤ s → max a b ≤ t →
    Price D S.top 105 a b (S.cap s t : ℤ)

def Certified (S : Sheet) : Prop := ∃ D, StarWidths.Safe S.top D ∧ Bounds S D

theorem by_interval {S : Sheet} (h : Bounds S (interval S.top)) : Certified S :=
  ⟨_,interval_safe _,h⟩

theorem by_sieve {S : Sheet} (h : Bounds S (sieve S.top)) : Certified S :=
  ⟨_,sieve_safe _,h⟩

theorem raise_price {u a b : ℕ} {x y : ℤ} (h : Price D N u a b x) (le : x ≤ y) :
    Price D N u a b y :=
  ⟨h.empty.trans le,fun v hv l r hl hr ht => (h.visible v hv l r hl hr ht).trans le⟩

/-- An alternative way to certify a sheet uses prefix monotonicity
and only one price proof per pair of active widths. -/
theorem prefix_bounds {S : Sheet}
    (mono : ∀ i j s t, s+2 ≤ S.top → t ≤ S.top → i ≤ s → j ≤ t → S.cap i j ≤ S.cap s t)
    (single : ∀ a b, a+b+2 ≤ S.top →
      Price D S.top 105 a b (S.cap (a+b) (max a b) : ℤ)) : Bounds S D := by
  intro s t a b hs ht ha hb
  exact raise_price (single a b (by omega)) (Int.ofNat_le.mpr (mono _ _ _ _ hs ht ha hb))

structure Region where
  lo : ℕ
  hi : ℕ
  ml : ℕ
  mh : ℕ
  al : ℕ
  ah : ℕ

def initial (lo hi : ℕ) : Region := ⟨lo,hi,3,150,2,150⟩

def Hit (r : Region) (n m A : ℕ) : Prop :=
  r.lo ≤ n ∧ n ≤ r.hi ∧ r.ml ≤ m ∧ m ≤ r.mh ∧ r.al ≤ A ∧ A ≤ r.ah

def floorAt (n : ℕ) := max 3 (StarNumerics.threshold n + 1)

def floorLow (lo hi : ℕ) :=
  if lo < 250 ∧ 250 ≤ hi then min (floorAt lo) (floorAt 250) else floorAt lo

def clip (g : ℕ) (r : Region) : Region :=
  let ml := max (max r.ml (floorLow r.lo r.hi)) r.al
  let mh := min r.mh (1+r.hi/2)
  let ah := min (min r.ah (1+(r.hi-2)/g)) mh
  ⟨r.lo,r.hi,ml,mh,r.al,ah⟩

theorem floor_mono (hl : lo ≤ n) (h : n < 250 ∨ 250 ≤ lo) : floorAt lo ≤ floorAt n := by
  unfold floorAt StarNumerics.threshold
  split_ifs <;> omega

theorem floor_low (hl : lo ≤ n) (hu : n ≤ hi) : floorLow lo hi ≤ floorAt n := by
  unfold floorLow
  split
  · by_cases small : n < 250
    · exact (min_le_left ..).trans (floor_mono hl (.inl small))
    exact (min_le_right ..).trans (floor_mono (by omega) (.inr le_rfl))
  exact floor_mono hl (by omega)

theorem clip_hit {r : Region} (dom : Domain n m g A) (hit : Hit r n m A) :
    Hit (clip g r) n m A := by
  obtain ⟨hl,hu,hml,hmh,hal,hah⟩ := hit
  have hstep := dom.step
  have hspan := dom.span
  have hbound : A-1 ≤ (r.hi-2)/g := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
    rw [mul_comm]
    exact hspan.trans (Nat.sub_le_sub_right hu 2)
  have hfloor : floorLow r.lo r.hi ≤ m := (floor_low hl hu).trans
    (max_le dom.high dom.direct)
  have := dom.short
  have := dom.minimum
  simp only [Hit,clip]
  omega

def skippable (r : Region) : Bool := decide (r.ml > r.mh ∨ r.al > r.ah ∨ 4*r.ml ≥ 3*r.hi)

def directCut (g : ℕ) (r : Region) : Bool :=
  decide (r.lo = r.hi ∧ r.ml = r.mh ∧ r.al = r.ah ∧
    TripleEnd.apCost r.lo ≤ (r.lo-1)/4 + (r.lo-1-r.ml).choose 2 + credit r.ml g r.al)

def extra (S : Sheet) (g : ℕ) (r : Region) (d : ℕ) : ℕ :=
  let w := (r.hi-1)/d
  let H := StarWidths.gap g r.al d
  if H < w then min (105 * StarEarly.fee r.hi r.ml d)
    (S.cap (w-1-H) (w-r.ml) - 330) else 0

def pay (S : Sheet) (g : ℕ) (r : Region) : Bool :=
  decide (2 ≤ r.al ∧ r.hi-1 ≤ S.top ∧
    55*r.hi + 105 * StarEarly.tail r.hi r.ml g +
      (∑ d ∈ early r.hi r.ml g, extra S g r d) <
    105 * ((r.lo-1)/4 + 1 + credit r.ml g r.ah) + 5 * (r.lo-1-r.mh).choose 2)

def Solved (n m g A : ℕ) : Prop := ∃ D, StarWidths.Safe (n-1) D ∧ Row D n m g A

variable {r : Region} {S : Sheet} {d : ℕ}

theorem step_price (prices : Bounds S D) (top : r.hi-1 ≤ S.top)
    (a b : ℕ) (h : Sides ((r.hi-1)/d) r.ml (StarWidths.gap g r.al d) a b)
    (cost : ¬ 105 * StarEarly.fee r.hi r.ml d ≤ extra S g r d) :
    Price D S.top 105 a b (330 + (extra S g r d : ℤ)) := by
  let w := (r.hi-1)/d
  let H := StarWidths.gap g r.al d
  have hw : w ≤ S.top := (Nat.div_le_self _ _).trans top
  obtain ⟨hs,ht,hl,hr⟩ := h
  have hgap : H < w := by unfold H w; omega
  have hsum : a+b ≤ w-1-H := by unfold w H; omega
  have hmax : max a b ≤ w-r.ml := by unfold w; omega
  have ht' : w-1-H+2 ≤ S.top := by
    have hpos : 1 ≤ H := hs
    omega
  apply raise_price (prices (w-1-H) (w-r.ml) a b ht' (by omega) hsum hmax)
  have eq : extra S g r d = min (105 * StarEarly.fee r.hi r.ml d)
      (S.cap (w-1-H) (w-r.ml) - 330) := by
    unfold extra
    exact ite_eq_left hgap
  rw [eq] at cost ⊢
  omega

theorem paid (cert : Certified S) (hn : 100 ≤ n)
    (dom : Domain n m g A) (hit : Hit r n m A)
    (ok : pay S g r = true) : Solved n m g A := by
  obtain ⟨D,safe,prices⟩ := cert
  unfold pay at ok
  obtain ⟨ha0,top,test⟩ := of_decide_eq_true ok
  have box : Box D S.top r.lo r.hi r.ml r.mh g r.al r.ah := by
    refine ⟨ha0,extra S g r,?_,test⟩
    intro d _
    by_cases fee : 105 * StarEarly.fee r.hi r.ml d ≤ extra S g r d
    · exact .inl fee
    exact .inr (fun a b h => step_price prices top a b h fee)
  obtain ⟨hl,hh,hm,hm',ha,ha'⟩ := hit
  have htop := (Nat.sub_le_sub_right hh 1).trans top
  exact ⟨D,safe_down safe htop,row_of_box box hn htop dom.step hl hh hm hm' ha ha'⟩

inductive Tree where
  | skip
  | cut
  | pay (sheet : ℕ)
  | board (mid : ℕ) (left right : Tree)
  | height (mid : ℕ) (left right : Tree)
  | count (mid : ℕ) (left right : Tree)

/-- Children inherit the clipped bounds. Overlap outside the actual
parent is harmless, and the proof below covers both sides of the cut
even when the split point is outside the clipped range. -/
def check (book : Book) (g : ℕ) : Region → Tree → Bool
  | r, .skip => skippable (clip g r)
  | r, .cut => directCut g (clip g r)
  | r, .pay id => pay (book id) g (clip g r)
  | r, .board mid l h =>
    let s := clip g r
    check book g {s with hi := mid} l && check book g {s with lo := mid+1} h
  | r, .height mid l h =>
    let s := clip g r
    check book g {s with mh := mid} l && check book g {s with ml := mid+1} h
  | r, .count mid l h =>
    let s := clip g r
    check book g {s with ah := mid} l && check book g {s with al := mid+1} h

variable {book : Book} {tree : Tree}

theorem cannot_skip (dom : Domain n m g A) (hit : Hit r n m A)
    (ok : skippable r = true) : False := by
  unfold skippable at ok
  have := of_decide_eq_true ok
  have := dom.ratio
  unfold Hit at hit
  omega

theorem cannot_cut (dom : Domain n m g A) (hit : Hit r n m A)
    (ok : directCut g r = true) : False := by
  unfold directCut at ok
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true ok
  unfold Hit at hit
  rw [show r.lo = n by omega,show r.ml = m by omega,show r.al = A by omega] at h4
  exact dom.cut.not_ge h4

theorem check_sound (cert : ∀ i, Certified (book i)) (hn : 100 ≤ n)
    (dom : Domain n m g A) (hit : Hit r n m A)
    (ok : check book g r tree = true) : Solved n m g A := by
  induction tree generalizing r with
  | skip => exact (cannot_skip dom (clip_hit dom hit) ok).elim
  | cut => exact (cannot_cut dom (clip_hit dom hit) ok).elim
  | pay i => exact paid (cert i) hn dom (clip_hit dom hit) ok
  | board mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : n ≤ mid
    · exact il (r := {(clip g r) with hi := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with lo := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2
  | height mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : m ≤ mid
    · exact il (r := {(clip g r) with mh := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with ml := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2
  | count mid l h il ih =>
    have hc := clip_hit dom hit
    simp only [check,Bool.and_eq_true] at ok
    by_cases hs : A ≤ mid
    · exact il (r := {(clip g r) with ah := mid}) (by simp only [Hit] at hc ⊢; omega) ok.1
    exact ih (r := {(clip g r) with al := mid+1}) (by simp only [Hit] at hc ⊢; omega) ok.2

def run (book : Book) (lo hi : ℕ) : ℕ → List Tree → Bool
  | _, [] => true
  | first, t::ts => check book first (initial lo hi) t && run book lo hi (first+1) ts

/-- A block covers the half-open interval of common step sizes. -/
def BlockOK (book : Book) (lo hi first stop : ℕ) : Prop :=
  ∀ g : ℕ, first ≤ g → g < stop → ∃ tree, check book g (initial lo hi) tree = true

variable {first mid stop : ℕ} {ts : List Tree}

theorem run_sound (ok : run book lo hi first ts = true) (size : stop ≤ first+ts.length) :
    BlockOK book lo hi first stop := by
  induction ts generalizing first with
  | nil =>
    intro g h1 h2
    rw [List.length_nil] at size
    omega
  | cons t ts ih =>
    rw [run,Bool.and_eq_true] at ok
    rw [List.length_cons] at size
    intro g h1 h2
    rcases eq_or_lt_of_le h1 with he|he
    · subst g
      exact ⟨t,ok.1⟩
    exact ih ok.2 (by omega) g he h2

theorem join (left : BlockOK book lo hi first mid) (right : BlockOK book lo hi mid stop) :
    BlockOK book lo hi first stop := by
  intro g hl hu
  rcases lt_or_ge g mid with hm|hm
  · exact left g hl hm
  exact right g hm hu

theorem rows (cert : ∀ i, Certified (book i)) (hn : 100 ≤ n) (hu : n ≤ 299)
    (hl : lo ≤ n) (hh : n ≤ hi) (ok : BlockOK book lo hi 2 (hi-1))
    (dom : Domain n m g A) : Solved n m g A := by
  have hm := dom.short
  have hm' := dom.minimum
  have ha := dom.size
  have hspan := dom.span
  have hga : g ≤ g*(A-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left g (show 1 ≤ A-1 by omega)
  obtain ⟨tree,ht⟩ := ok g dom.step (by omega)
  have hit : Hit (initial lo hi) n m A :=
    ⟨hl,hh,dom.high,show m ≤ 150 by omega,dom.size,show A ≤ 150 by omega⟩
  exact check_sound cert hn dom hit ht

theorem six_table (cert : ∀ i, Certified (book i)) (hn : 100 ≤ n) (hu : n ≤ 299)
    (hl : lo ≤ n) (hh : n ≤ hi) (ok : BlockOK book lo hi 2 (hi-1)) :
    StarSix.Table n := by
  intro m g c x y P B h
  obtain ⟨D,safe,row⟩ := rows cert hn hu hl hh ok (StarWidths.domain h)
  exact .inr (StarWidths.six_check h safe row)

theorem pairCase (cert : ∀ i, Certified (book i)) (hn : 100 ≤ n) (hu : n ≤ 299)
    (hl : lo ≤ n) (hh : n ≤ hi) (ok : BlockOK book lo hi 2 (hi-1)) :
    MiddleBridge.PairCase n :=
  StarSix.pairCase hn hu (six_table cert hn hu hl hh ok)

end
end Conjectures.Erdos272.Middle.StarBoxes
