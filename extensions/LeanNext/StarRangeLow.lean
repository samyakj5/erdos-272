module

public import LeanNext.StarLow
public import LeanNext.StarBoxes

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-window),
the two star flags at lines 657–675. A box can use a certified cap
at larger width, smaller minimum length and smaller separation. Take
a least certified cap before invoking StarLow.Coarse, so no monotonicity
of the supplied numerical sheet is assumed. Both flags allow the
larger span n-1 in this sufficient check.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarRangeLow
open Finset PairAggregate PairWindow StarLow
open StarBoxes (Region Tree initial Hit floorLow skippable directCut)
open scoped Classical BigOperators
noncomputable section

variable {S : Sheet} {w W l b n m g A d h H m₀ lo hi first mid stop : ℕ}
  {B : Finset ℕ} {r : Region} {tree : Tree} {ts : List Tree}

def Bare (S : Sheet) (w v : ℕ) : Prop :=
  w ≤ S.top → ∀ l b : ℕ, l+b ≤ w →
    (S.u:ℤ) * (bareCells l b : ℤ) - 100 * (StarInterval.rootPrice w l b : ℤ) ≤ v

def Pure (S : Sheet) (w v : ℕ) : Prop :=
  w ≤ S.top → ∀ l b : ℕ, l+b ≤ w → 1 ≤ b → root S.u w l b 1 ≤ v

def Mixed (S : Sheet) (w m h v : ℕ) : Prop :=
  w ≤ S.top → 3 ≤ m → 1 ≤ h → ∀ α p q β : ℤ,
    Feasible m w α p q β p → (h:ℤ) ≤ q-p →
      WindowPrice S.u w w m 0 α p q β p (v:ℤ)

theorem hasBare (cert : Certified S) (w : ℕ) : ∃ v, Bare S w v :=
  ⟨S.bare w,fun high l b => cert.bare w l b high⟩

theorem hasPure (cert : Certified S) (w : ℕ) : ∃ v, Pure S w v :=
  ⟨S.pureFee w,fun high l b => cert.pureFee w l b high⟩

theorem hasMixed (cert : Certified S) (w m h : ℕ) : ∃ v, Mixed S w m h v :=
  ⟨S.mixed w m h,cert.mixed w m h⟩

def tightened (cert : Certified S) : Sheet :=
  ⟨S.top,S.u,fun w => Nat.find (hasBare cert w),fun w => Nat.find (hasPure cert w),
    fun w m h => Nat.find (hasMixed cert w m h)⟩

theorem tight_cert (cert : Certified S) : Certified (tightened cert) := by
  refine ⟨cert.weight,?_,?_,?_⟩
  · intro w l b high
    exact Nat.find_spec (hasBare cert w) high l b
  · intro w l b high
    exact Nat.find_spec (hasPure cert w) high l b
  intro w m h
  exact Nat.find_spec (hasMixed cert w m h)

theorem root_same (hw : w ≤ W) (len : l+b ≤ w) :
    StarInterval.rootPrice w l b = StarInterval.rootPrice W l b := by
  rw [StarInterval.rootPrice,StarInterval.rootPrice,ite_eq_left len,ite_eq_left (len.trans hw)]

theorem bare_le (cert : Certified S) (hw : w ≤ W) (top : W ≤ S.top) :
    (tightened cert).bare w ≤ S.bare W := by
  apply Nat.find_min' (hasBare cert w)
  intro _ l b len
  rw [root_same hw len]
  exact cert.bare W l b top (len.trans hw)

theorem pure_le (cert : Certified S) (hw : w ≤ W) (top : W ≤ S.top) :
    (tightened cert).pureFee w ≤ S.pureFee W := by
  apply Nat.find_min' (hasPure cert w)
  intro _ l b len pos
  have e : root S.u w l b 1 = root S.u W l b 1 := by
    unfold root
    rw [root_same hw len]
  rw [e]
  exact cert.pureFee W l b top (len.trans hw) pos

theorem cheaper (cert : Certified S) (hm : m₀ ≤ m) (α p q β : ℤ) :
    visitor S.u m 0 α p q β ≤ visitor S.u m₀ 0 α p q β := by
  have h : shorts m₀ p q ≤ shorts m p q := by
    unfold shorts
    exact Nat.choose_le_choose 2 (by omega)
  have wt := cert.weight
  have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (show 0 ≤ (S.u:ℤ)-100 by omega)
  unfold visitor
  omega

theorem mixed_le (cert : Certified S) (hw : w ≤ W) (top : W ≤ S.top)
    (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ m) (hH : 1 ≤ H) (hh : H ≤ h) :
    (tightened cert).mixed w m h ≤ S.mixed W m₀ H := by
  apply Nat.find_min' (hasMixed cert w m h)
  intro _ _ _ α p q β feas sep
  have less : Feasible m₀ W α p q β p :=
    ⟨feas.pos,feas.lower,feas.reach,feas.middle,feas.upper,
      feas.bound.trans (Int.ofNat_le.mpr hw),(Int.ofNat_le.mpr hm).trans feas.firstSize,
      (Int.ofNat_le.mpr hm).trans feas.lastSize⟩
  have larger := cert.mixed W m₀ H top hm₀ hH α p q β less ((Int.ofNat_le.mpr hh).trans sep)
  have price := cheaper cert hm α p q β
  refine ⟨price.trans larger.empty,?_⟩
  intro l b left len reach cap
  have eq : root S.u w l b p = root S.u W l b p := by
    unfold root
    rw [root_same hw len]
  rw [eq]
  exact le_trans (add_le_add (add_le_add price le_rfl) le_rfl)
    (larger.visible l b (left.trans hw) (len.trans hw) reach cap)

/-- Use a common through price for all steps. Mixed steps need only
the excess over that price. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f (k+1)

theorem total_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i ∈ Icc 1 k, f i := by
  induction k with
  | zero => simp [total]
  | succ j ih => rw [total,ih,sum_Icc_succ_top (by omega)]

def rawBare (S : Sheet) (n : ℕ) := total (fun d => S.bare ((n-1)/d)) n
def rawPure (S : Sheet) (n : ℕ) := total (fun d => S.pureFee ((n-1)/d)) n

def extra (S : Sheet) (g : ℕ) (r : Region) (d : ℕ) : ℕ :=
  let w := (r.hi-1)/d
  if d ∣ g ∧ r.ml ≤ w then
    S.mixed w r.ml (StarWidths.gap g r.al d) - S.pureFee w
  else 0

def bill (S : Sheet) (g : ℕ) (r : Region) : ℕ :=
  max (rawBare S r.hi) (rawPure S r.hi + total (extra S g r) ((r.hi-1)/r.ml))

def price (positive : Bool) (S : Sheet) (g : ℕ) (r : Region) (d : ℕ) :=
  if positive then S.pureFee ((r.hi-1)/d) + extra S g r d else S.bare ((r.hi-1)/d)

def budget (S : Sheet) (g : ℕ) (r : Region) : ℕ :=
  S.u * ((r.lo-1)/4 + 1 + StarWidths.credit r.ml g r.ah) +
    (S.u-100) * (r.lo-1-r.mh).choose 2

def pay (S : Sheet) (g : ℕ) (r : Region) : Bool :=
  decide (2 ≤ r.al ∧ 3 ≤ r.ml ∧ r.hi-1 ≤ S.top ∧ bill S g r < budget S g r)

theorem budget_le (cert : Certified S) (hit : Hit r n m A) :
    (budget S g r : ℤ) ≤ target n m S.u (StarWidths.credit m g A) := by
  obtain ⟨hl,_,hm,hm',_,ha'⟩ := hit
  have cr : StarWidths.credit r.ml g r.ah ≤ StarWidths.credit m g A := by
    unfold StarWidths.credit
    omega
  have ch := Nat.choose_le_choose 2 (show r.lo-1-r.mh ≤ n-1-m by omega)
  have le : budget S g r ≤ S.u*((n-1)/4+1+StarWidths.credit m g A) +
      (S.u-100)*(n-1-m).choose 2 :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ ch)
  refine (Int.ofNat_le.mpr le).trans_eq ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub cert.weight]
  rfl

theorem extra_eq (hg : 3 ≤ r.ml) :
    total (extra S g r) ((r.hi-1)/r.ml) = ∑ d ∈ Icc 1 r.hi, extra S g r d := by
  have small := Nat.div_le_self (r.hi-1) r.ml
  rw [total_eq]
  apply sum_subset
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨h1,by omega⟩
  intro d hd hn
  have pos := (mem_Icc.mp hd).1
  have impossible : ¬ (d ∣ g ∧ r.ml ≤ (r.hi-1)/d) := by
    rintro ⟨_,fit⟩
    apply hn
    refine mem_Icc.mpr ⟨pos,(Nat.le_div_iff_mul_le (by omega : 0 < r.ml)).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp fit
  exact ite_eq_right impossible

theorem bill_le (positive : Bool) (hit : Hit r n m A) (hm : 3 ≤ r.ml) :
    (∑ d ∈ live n B, price positive S g r d) ≤ bill S g r := by
  have sub : live n B ⊆ Icc 1 r.hi := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨h1,h2.trans hit.2.1⟩
  have raise : (∑ d ∈ live n B, price positive S g r d) ≤
      ∑ d ∈ Icc 1 r.hi, price positive S g r d := sum_le_sum_of_subset sub
  refine raise.trans ?_
  cases positive
  · refine le_trans ?_ (le_max_left (rawBare S r.hi) _)
    change (∑ d ∈ Icc 1 r.hi, S.bare ((r.hi-1)/d)) ≤ rawBare S r.hi
    exact le_of_eq (total_eq _ _).symm
  refine le_trans ?_ (le_max_right (rawBare S r.hi)
    (rawPure S r.hi + total (extra S g r) ((r.hi-1)/r.ml)))
  change (∑ d ∈ Icc 1 r.hi, (S.pureFee ((r.hi-1)/d) + extra S g r d)) ≤ _
  rw [sum_add_distrib,extra_eq hm,rawPure,total_eq]

theorem price_le (positive : Bool) (cert : Certified S) (dom : Domain n m g A B)
    (hit : Hit r n m A) (low : 2 ≤ r.al) (high : 3 ≤ r.ml) (top : r.hi-1 ≤ S.top)
    (hd : d ∈ live n B) :
    (if positive then charge (tightened cert) n m g A d
     else ((tightened cert).bare ((n-1)/d) : ℤ)) ≤ (price positive S g r d : ℤ) := by
  obtain ⟨_,hu,hm,_,ha,_⟩ := hit
  have hw : (n-1)/d ≤ (r.hi-1)/d := Nat.div_le_div_right (Nat.sub_le_sub_right hu 1)
  have ht : (r.hi-1)/d ≤ S.top := (Nat.div_le_self _ _).trans top
  cases positive
  · exact Int.ofNat_le.mpr (bare_le cert hw ht)
  change charge (tightened cert) n m g A d ≤ ((S.pureFee ((r.hi-1)/d) + extra S g r d : ℕ) : ℤ)
  have hp := pure_le cert hw ht
  unfold charge
  refine max_le (Int.ofNat_le.mpr (hp.trans (Nat.le_add_right ..))) ?_
  split
  next h =>
    obtain ⟨dv,fit⟩ := h
    have gd := dom.step
    have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
    have pg : 1 ≤ g/d := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (by omega) dv)
    have hgap : 1 ≤ StarWidths.gap g r.al d :=
      Nat.mul_pos pg (show 0 < r.al-1 by omega)
    have inc : StarWidths.gap g r.al d ≤ StarWidths.gap g A d :=
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ha 1)
    have ca := mixed_le cert hw ht high hm hgap inc
    have good : d ∣ g ∧ r.ml ≤ (r.hi-1)/d := ⟨dv,hm.trans (fit.trans hw)⟩
    simp only [extra,ite_eq_left good]
    omega
  exact Int.natCast_nonneg _

/-- This hypothesis is independent of coprime counts and the window
sheet. It can be proved once for all blocker lists of a board. -/
def NoDebt (n u : ℕ) : Prop :=
  ∀ m g A B, Domain n m g A B → Fixed n m g A u B 0

def Both (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  ∀ positive : Bool, Coarse positive n m g A B

theorem paid (cert : Certified S) (debt : NoDebt n S.u) (dom : Domain n m g A B)
    (hit : Hit r n m A) (ok : pay S g r = true) : Both n m g A B := by
  unfold pay at ok
  obtain ⟨low,high,top,test⟩ := of_decide_eq_true ok
  have fit := (Nat.sub_le_sub_right hit.2.1 1).trans top
  intro positive
  refine ⟨tightened cert,tight_cert cert,fit,0,debt m g A B dom,?_⟩
  rw [zero_add]
  have upper := bill_le (S := S) (g := g) (B := B) positive hit high
  have strict := Int.ofNat_lt.mpr (lt_of_le_of_lt upper test)
  rw [Nat.cast_sum] at strict
  exact lt_of_le_of_lt (sum_le_sum (fun _ hd => price_le positive cert dom hit low high top hd))
    (lt_of_lt_of_le strict (budget_le cert hit))

/-- The intersection with each clipped region uses n-1 rather than
n-2. The negative flag need not leave space before the common span. -/
def clip (g : ℕ) (r : Region) : Region :=
  let ml := max (max r.ml (floorLow r.lo r.hi)) r.al
  let mh := min r.mh (1+r.hi/2)
  let ah := min (min r.ah (1+(r.hi-1)/g)) mh
  ⟨r.lo,r.hi,ml,mh,r.al,ah⟩

theorem clip_hit (dom : Domain n m g A B) (hit : Hit r n m A) :
    Hit (clip g r) n m A := by
  obtain ⟨hl,hu,hml,hmh,hal,hah⟩ := hit
  have hstep := dom.step
  have hbound : A-1 ≤ (r.hi-1)/g := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr
    rw [mul_comm]
    exact dom.span.trans (Nat.sub_le_sub_right hu 1)
  have hfloor : floorLow r.lo r.hi ≤ m :=
    (StarBoxes.floor_low hl hu).trans (max_le dom.high dom.threshold)
  have := dom.short
  have := dom.minimum
  simp only [Hit,clip]
  omega

def check (S : Sheet) (g : ℕ) : Region → Tree → Bool
  | r, .skip => skippable (clip g r)
  | r, .cut => directCut g (clip g r)
  | r, .pay _ => pay S g (clip g r)
  | r, .board mid l h =>
    let s := clip g r
    check S g {s with hi := mid} l && check S g {s with lo := mid+1} h
  | r, .height mid l h =>
    let s := clip g r
    check S g {s with mh := mid} l && check S g {s with ml := mid+1} h
  | r, .count mid l h =>
    let s := clip g r
    check S g {s with ah := mid} l && check S g {s with al := mid+1} h

theorem cannot_skip (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : skippable r = true) : False := by
  unfold skippable at ok
  have := of_decide_eq_true ok
  have := dom.ratio
  unfold Hit at hit
  omega

theorem cannot_cut (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : directCut g r = true) : False := by
  unfold directCut at ok
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true ok
  unfold Hit at hit
  rw [show r.lo = n by omega,show r.ml = m by omega,show r.al = A by omega] at h4
  exact dom.cut.not_ge h4

theorem check_sound (cert : Certified S) (debt : NoDebt n S.u)
    (dom : Domain n m g A B) (hit : Hit r n m A)
    (ok : check S g r tree = true) : Both n m g A B := by
  induction tree generalizing r with
  | skip => exact (cannot_skip dom (clip_hit dom hit) ok).elim
  | cut => exact (cannot_cut dom (clip_hit dom hit) ok).elim
  | pay i => exact paid cert debt dom (clip_hit dom hit) ok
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

def run (S : Sheet) (lo hi : ℕ) : ℕ → List Tree → Bool
  | _, [] => true
  | first, t::ts => check S first (initial lo hi) t && run S lo hi (first+1) ts

def BlockOK (S : Sheet) (lo hi first stop : ℕ) : Prop :=
  ∀ g : ℕ, first ≤ g → g < stop → ∃ t, check S g (initial lo hi) t = true

theorem run_sound (ok : run S lo hi first ts = true) (size : stop ≤ first+ts.length) :
    BlockOK S lo hi first stop := by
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

theorem join (left : BlockOK S lo hi first mid) (right : BlockOK S lo hi mid stop) :
    BlockOK S lo hi first stop := by
  intro g hl hu
  rcases lt_or_ge g mid with hm|hm
  · exact left g hl hm
  exact right g hm hu

theorem rows (cert : Certified S) (debt : NoDebt n S.u)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S lo hi 2 hi)
    (dom : Domain n m g A B) : Both n m g A B := by
  have hm := dom.short
  have hm' := dom.minimum
  have ha := dom.size
  have hspan := dom.span
  have hga : g ≤ g*(A-1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left g (show 1 ≤ A-1 by omega)
  obtain ⟨t,ht⟩ := ok g dom.step (by omega)
  have hit : Hit (initial lo hi) n m A :=
    ⟨hl,hh,dom.high,show m ≤ 150 by omega,dom.size,show A ≤ 150 by omega⟩
  exact check_sound cert debt dom hit ht

theorem table (cert : Certified S) (debt : NoDebt n S.u)
    (hl : lo ≤ n) (hh : n ≤ hi) (hu : n ≤ 99) (ok : BlockOK S lo hi 2 hi) :
    StarLow.Table n := by
  constructor
  · intro m g A B dom _
    exact rows cert debt hl hh hu ok dom false
  intro m g A B dom _
  exact .inl (rows cert debt hl hh hu ok dom true)

theorem pairCase (cert : Certified S) (debt : NoDebt n S.u)
    (hl : lo ≤ n) (hh : n ≤ hi) (hn : 22 ≤ n) (hu : n ≤ 99)
    (ok : BlockOK S lo hi 2 hi) : MiddleBridge.PairCase n :=
  StarLow.pairCase hn hu (table cert debt hl hh hu ok)

end
end Conjectures.Erdos272.Middle.StarRangeLow
