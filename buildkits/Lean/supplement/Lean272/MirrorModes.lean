module

public import Conjectures.Erdos272.ReduceSecond

/-!
The seven orientation ranges in attic-lanes and the 113 handoff.
Coordinates of the contact calculation are zero-based. We retain the
original family and change coordinates, rather than forming its image.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.MirrorModes
open Finset WorstPoint
open scoped Classical
noncomputable section

variable {F : Family} {n : ℕ} {c x : ℤ} {B I : Block}

def pos (n : ℕ) (rev : Bool) (z : ℤ) : ℤ :=
  if rev then (n : ℤ) - z else z - 1

/-- Actual lower endpoints, including the last unbounded range. -/
def modes : Finset ℤ := {0, 1, 4, 8, 12, 16, 24}

def mode (p : ℤ) : ℤ :=
  if p < 1 then 0 else if p < 4 then 1 else if p < 8 then 4 else
  if p < 12 then 8 else if p < 16 then 12 else if p < 24 then 16 else 24

theorem mode_spec {p : ℤ} (hp : 0 ≤ p) :
    mode p ∈ modes ∧ mode p ≤ p ∧ (mode p = 0 ↔ p = 0) := by
  unfold mode
  split_ifs <;> simp [modes] <;> omega

private theorem ord_sub (F : Family) : ordinary F ⊆ F :=
  step_sub (A := regular F) Subset.rfl 1

private theorem ord_line (h : I ∈ ordinary F) : Line I 1 :=
  byStep_line (F := F) Subset.rfl h

/-- A singleton is not an ordinary row. Excluding its endpoint pair
justifies the exact product-minus-one gate in lanes119.verify. -/
theorem through_area (w : Witness F n c B) (star : Star (ordinary F) c) :
    ((ordinary F).card : ℤ) + 1 ≤ c * (n - c + 1) := by
  let ends : Block → ℤ × ℤ := fun S => (lo S, hi S)
  have inj : ((ordinary F).image ends).card = (ordinary F).card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (ord_line hs).ext (ord_line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have absent : (c,c) ∉ (ordinary F).image ends := by
    intro he
    obtain ⟨S,hs,he⟩ := mem_image.mp he
    have hreg : S ∈ regular F := byStep_sub _ 1 hs
    have ht := card_ge_two.mp (show 2 ≤ S.card from
      le_trans (by decide : 2 ≤ 3) (mem_regular.mp hreg).2.2)
    have hl : lo S = c := congrArg Prod.fst he
    have hr : hi S = c := congrArg Prod.snd he
    omega
  obtain ⟨cl,cr⟩ := mem_board.mp w.point
  have sub : insert (c,c) ((ordinary F).image ends) ⊆
      (Icc (1 : ℤ) c) ×ˢ (Icc c (n : ℤ)) := by
    intro t ht
    rcases mem_insert.mp ht with rfl | hh
    · exact mem_product.mpr ⟨mem_Icc.mpr ⟨cl,le_rfl⟩,mem_Icc.mpr ⟨le_rfl,cr⟩⟩
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hh
    have hb := w.inside (ord_sub F hs)
    have hn := (ord_line hs).ne
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨(mem_board.mp (hb (lo_mem hn))).1,lo_le (star hs)⟩,
       mem_Icc.mpr ⟨le_hi (star hs),(mem_board.mp (hb (hi_mem hn))).2⟩⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem absent,inj,card_product,Int.card_Icc,Int.card_Icc] at h
  have ht : (((ordinary F).card + 1 : ℕ) : ℤ) ≤
      (((c + 1 - 1).toNat * ((n : ℤ) + 1 - c).toNat : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at ht
  have hc : c + 1 - 1 = c := by omega
  have hr : (n : ℤ) + 1 - c = n - c + 1 := by omega
  rw [hc,hr] at ht
  omega

/-- In the positive case the pivot is an actual first term in the
chosen orientation, shared by all ordinary intervals. -/
structure Oriented (F : Family) (n : ℕ) (c : ℤ) (rev : Bool) (x : ℤ) : Prop where
  pivot : Star (ordinary F) x
  where_x : x ∈ board n
  choice : (x = c ∧ 2 * pos n rev c ≤ (n : ℤ) - 1) ∨
    (pos n rev c < pos n rev x ∧
      ∃ S ∈ ordinary F, ∀ y ∈ S, pos n rev x ≤ pos n rev y)

theorem orient (w : Witness F n c B) : ∃ r x, Oriented F n c r x := by
  by_cases h : Star (ordinary F) c
  · by_cases left : 2 * (c - 1) ≤ (n : ℤ) - 1
    · exact ⟨false,c,h,w.point,.inl ⟨rfl,left⟩⟩
    exact ⟨true,c,h,w.point,.inl ⟨rfl,by simp [pos]; omega⟩⟩
  have no : ∃ S ∈ ordinary F, c ∉ S := by
    by_contra! hc
    exact h (fun _ hs => hc _ hs)
  obtain ⟨S,hs,hc⟩ := no
  have ne : (ordinary F).Nonempty := ⟨S,hs⟩
  have hd : c < lo S ∨ hi S < c := by
    rw [(ord_line hs).interval,mem_Icc] at hc
    omega
  rcases hd with hd|hd
  · obtain ⟨T,ht,upper⟩ := exists_max_image (ordinary F) lo ne
    have ht' := (ord_line ht).ne
    refine ⟨false,lo T,?_,w.inside (ord_sub F ht) (lo_mem ht'),.inr ⟨?_,T,ht,?_⟩⟩
    · intro U hu
      obtain ⟨y,hy,hz⟩ := w.good.hits (ord_sub F ht) (ord_sub F hu) ht'
      rw [(ord_line hu).interval]
      exact mem_Icc.mpr ⟨upper U hu,(lo_le hy).trans (le_hi hz)⟩
    · have := upper S hs
      change c - 1 < lo T - 1
      omega
    · intro y hy
      have := lo_le hy
      change lo T - 1 ≤ y - 1
      omega
  obtain ⟨T,ht,lower⟩ := exists_min_image (ordinary F) hi ne
  have ht' := (ord_line ht).ne
  refine ⟨true,hi T,?_,w.inside (ord_sub F ht) (hi_mem ht'),.inr ⟨?_,T,ht,?_⟩⟩
  · intro U hu
    obtain ⟨y,hy,hz⟩ := w.good.hits (ord_sub F ht) (ord_sub F hu) ht'
    rw [(ord_line hu).interval]
    exact mem_Icc.mpr ⟨(lo_le hz).trans (le_hi hy),lower U hu⟩
  · have := lower S hs
    change (n : ℤ) - c < n - hi T
    omega
  · intro y hy
    have := le_hi hy
    change (n : ℤ) - hi T ≤ n - y
    omega

/-- The real contact cut. The centre is a zero-based index. -/
def Allowed (n h A : ℕ) (P z : ℤ) : Prop :=
  0 ≤ z ∧
  ((P = 0 ∧ 2*z ≤ (n : ℤ)-1 ∧ (A : ℤ)+1 ≤ (z+1)*(n-z)) ∨
   (0 < P ∧ z ≤ (n : ℤ)-h-P))

theorem Oriented.selected {r : Bool} (o : Oriented F n c r x) (w : Witness F n c B) :
    let p := pos n r x - pos n r c
    mode p ∈ modes ∧ Allowed n B.card (ordinary F).card (mode p) (pos n r c) ∧
    ∀ S ∈ F, c ∈ S ∨ 0 < p → ∃ y ∈ S, pos n r x ≤ pos n r y := by
  obtain ⟨cl,cr⟩ := mem_board.mp w.point
  have hz : 0 ≤ pos n r c := by
    cases r
    · change 0 ≤ c-1
      omega
    · change 0 ≤ (n : ℤ)-c
      omega
  rcases o.choice with ⟨he,hz'⟩|⟨hp,S,hs,first⟩
  · subst c
    have area := through_area w o.pivot
    have hm : mode (pos n r x - pos n r x) = 0 := by simp [mode]
    refine ⟨by rw [hm]; simp [modes],⟨hz,.inl ⟨hm,hz',?_⟩⟩,?_⟩
    · cases r
      · change ((ordinary F).card : ℤ) + 1 ≤ (x-1+1)*((n : ℤ)-(x-1))
        rw [show x-1+1 = x by omega,show (n : ℤ)-(x-1) = n-x+1 by omega]
        exact area
      · change ((ordinary F).card : ℤ) + 1 ≤ ((n : ℤ)-x+1)*(n-(n-x))
        rw [show (n : ℤ)-(n-x) = x by omega,mul_comm]
        exact area
    · intro S _ hh
      rcases hh with hx | ht
      · exact ⟨x,hx,le_rfl⟩
      omega
  obtain ⟨mem,le,zero⟩ := mode_spec (sub_nonneg.mpr hp.le)
  have positive : 0 < mode (pos n r x - pos n r c) := by
    simp only [modes,mem_insert,mem_singleton] at mem
    omega
  have miss : c ∉ S := fun hc => hp.not_ge (first c hc)
  have hS := ord_sub F hs
  have sz := w.lower S (mem_avoids.mpr ⟨hS,miss⟩)
  have line := ord_line hs
  have hw : hi S - lo S = (S.card : ℤ) - 1 := by simpa using line.width
  have left := lo_mem line.ne
  have right := hi_mem line.ne
  have hl := (mem_board.mp (w.inside hS left)).1
  have hr := (mem_board.mp (w.inside hS right)).2
  have room : pos n r x + B.card ≤ n := by
    cases r
    · have hu : x - 1 ≤ lo S - 1 := first _ left
      change x - 1 + (B.card : ℤ) ≤ n
      omega
    · have hu : (n : ℤ) - x ≤ n - hi S := first _ right
      change (n : ℤ) - x + B.card ≤ n
      omega
  refine ⟨mem,⟨hz,.inr ⟨positive,by omega⟩⟩,?_⟩
  intro T ht _
  obtain ⟨y,hy,hy'⟩ := w.good.hits hS ht line.ne
  exact ⟨y,hy',first y hy⟩

/-- Each tuple in hi113.in has rates 80 and 55, and a singleton deficit.
The last three modes have identical targets but retain distinct centres. -/
def deficits : Finset ℤ := {945,946,947}

def targets (P D : ℤ) : ℤ × ℤ :=
  if P = 0 then
    if D = 945 then (38727,28546) else if D = 946 then (38709,28491) else (38726,28436)
  else if P = 1 then
    if D = 945 then (37872,28546) else if D = 946 then (37845,28491) else (38374,28436)
  else if P = 4 then
    if D = 945 then (34613,28491) else if D = 946 then (34628,28436) else (34608,28436)
  else if P = 8 then
    if D = 947 then (29278,20128) else (29358,20183)
  else
    if D = 945 then (29358,20183) else if D = 946 then (29278,20183) else (29198,20128)

/-- Rate-specific upper lines a+bC, tariff floor and short rebate. -/
structure Pack where
  lines : Finset (ℤ × ℤ)
  floorFee : ℤ
  rebate : ℤ

def Pack.Fits (a : Pack) (s C bill : ℤ) : Prop :=
  a.floorFee + s*C ≤ bill ∧ ∀ z ∈ a.lines, bill ≤ z.1 + z.2*C

/-- The first integer after a cut is excluded by a line of slope below s. -/
def Pack.Stops (a : Pack) (s m : ℤ) : Prop :=
  ∃ z ∈ a.lines, z.2 < s ∧ z.1 + z.2*(m+1) < a.floorFee + s*(m+1)

/-- A high-slope line can rule out all candidates up through m. -/
def Pack.Rejects (a : Pack) (s m : ℤ) : Prop :=
  ∃ z ∈ a.lines, s ≤ z.2 ∧ z.1 + z.2*m < a.floorFee + s*m

def Pack.Pays (a : Pack) (m goal : ℤ) : Prop :=
  ∃ z ∈ a.lines, 0 ≤ z.2 ∧ z.1 + z.2*m + a.rebate < goal

variable {a : Pack} {s C bill m goal : ℤ}

theorem Pack.Fits.le_cut (h : a.Fits s C bill) (stop : a.Stops s m) : C ≤ m := by
  obtain ⟨z,hz,sl,fail⟩ := stop
  by_contra! hl
  have hp := mul_nonneg (sub_nonneg.mpr sl.le) (show 0 ≤ C - (m+1) by omega)
  linarith only [h.1,h.2 z hz,fail,hp]

theorem Pack.Fits.not_rejected (h : a.Fits s C bill) (hc : C ≤ m) :
    ¬ a.Rejects s m := by
  rintro ⟨z,hz,sl,fail⟩
  have hp := mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr hc)
  linarith only [h.1,h.2 z hz,fail,hp]

theorem Pack.Fits.lt_target (h : a.Fits s C bill) (hc : C ≤ m) (pay : a.Pays m goal) :
    bill + a.rebate < goal := by
  obtain ⟨z,hz,sl,hg⟩ := pay
  have hp := mul_le_mul_of_nonneg_left hc sl
  linarith only [h.2 z hz,hp,hg]

/-- One retained witness and width alternative. The two rates must use
the same missing rooted count C. -/
structure Trial where
  seed : ℤ
  high : Pack
  low : Pack

def Trial.Valid (t : Trial) (C Q S : ℤ) : Prop :=
  0 ≤ C ∧ C ≤ t.seed ∧ t.high.Fits 80 C Q ∧ t.low.Fits 55 C S

/-- The common upper cut may come from either rate. The bounds at the cut
may come from different lines. Reaching a target at either rate suffices. -/
def Trial.Checked (t : Trial) (g : ℤ × ℤ) : Prop :=
  ∃ m : ℤ, (m = t.seed ∨ t.high.Stops 80 m ∨ t.low.Stops 55 m) ∧
    (m < 0 ∨ t.high.Rejects 80 m ∨ t.low.Rejects 55 m ∨
      (t.high.Pays m g.1 ∧ t.low.Pays m g.2))

theorem Trial.Valid.below {t : Trial} {Q S : ℤ} {g : ℤ × ℤ}
    (h : t.Valid C Q S) (ck : t.Checked g) :
    Q + t.high.rebate < g.1 ∧ S + t.low.rebate < g.2 := by
  obtain ⟨hc,cap,hq,hs⟩ := h
  obtain ⟨z,cut,finish⟩ := ck
  have top : C ≤ z := by
    rcases cut with e|q|s'
    · exact cap.trans_eq e.symm
    · exact hq.le_cut q
    · exact hs.le_cut s'
  rcases finish with bad|fail|fail|⟨q,s'⟩
  · omega
  · exact (hq.not_rejected top fail).elim
  · exact (hs.not_rejected top fail).elim
  · exact ⟨hq.lt_target top q,hs.lt_target top s'⟩

/-- Contact lower bounds indexed by mode, deficit and inclusive centre range.
The table supplies lower estimates on the two bills *after* adding rebates. -/
abbrev Costs := ℤ → ℤ → ℤ → ℤ → ℤ × ℤ

def Reached (l g : ℤ × ℤ) : Prop := g.1 ≤ l.1 ∨ g.2 ≤ l.2

/-- Allowed successful leaves of the centre recursion. -/
inductive Cover (cost : Costs) (P D : ℤ) : ℤ → ℤ → Prop
  | charged {a b : ℤ} : Reached (cost P D a b) (targets P D) → Cover cost P D a b
  | narrow {a b : ℤ} : P = 0 → b ≤ 56 →
      (b+1)*(113-b)-1 < 3246-D → Cover cost P D a b
  | split {a b u : ℤ} : a ≤ u → u < b →
      Cover cost P D a u → Cover cost P D (u+1) b → Cover cost P D a b

theorem Cover.locate {cost : Costs} {P D z a b : ℤ}
    (tree : Cover cost P D a b) (ha : a ≤ z) (hb : z ≤ b)
    (area : P = 0 → 3246-D+1 ≤ (z+1)*(113-z)) :
    ∃ i j, a ≤ i ∧ i ≤ z ∧ z ≤ j ∧ j ≤ b ∧ Reached (cost P D i j) (targets P D) := by
  induction tree with
  | charged h => exact ⟨_,_,le_rfl,ha,hb,le_rfl,h⟩
  | @narrow l u zero hu small =>
    have hp := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 112 - u - z by omega)
    exfalso
    linarith only [hp,area zero,small]
  | @split l u mid lm mu left right ihL ihR =>
    by_cases h : z ≤ mid
    · obtain ⟨i,j,il,iz,zj,ju,answer⟩ := ihL ha h
      exact ⟨i,j,il,iz,zj,by omega,answer⟩
    · obtain ⟨i,j,il,iz,zj,ju,answer⟩ := ihR (by omega) hb
      exact ⟨i,j,by omega,iz,zj,ju,answer⟩

def lastCentre (P : ℤ) : ℤ := if P = 0 then 56 else 102-P

abbrev Book := ℤ → ℤ → Finset Trial

/-- Explicit finite obligations for the 21 cells. No external computation
is accepted as a proof of this predicate. -/
def Verified (book : Book) (cost : Costs) : Prop :=
  ∀ P ∈ modes, ∀ D ∈ deficits,
    (∀ t ∈ book P D, t.Checked (targets P D)) ∧
      Cover cost P D 0 (lastCentre P)

/-- The inequalities to transport from the line bounds and the contact
lemma. The individual prices before adding rebates are Q and S. -/
def Realizes (book : Book) (cost : Costs) (P D z C Q S : ℤ) : Prop :=
  ∃ t ∈ book P D, t.Valid C Q S ∧
    ∀ i j, 0 ≤ i → i ≤ z → z ≤ j → j ≤ lastCentre P →
      (cost P D i j).1 ≤ Q + t.high.rebate ∧
      (cost P D i j).2 ≤ S + t.low.rebate

theorem Verified.exclude {book : Book} {cost : Costs} {P D z Q S : ℤ} {A : ℕ}
    (v : Verified book cost) (p : P ∈ modes) (d : D ∈ deficits)
    (ha : D = 3246 - (A : ℤ)) (ok : Allowed 113 11 A P z) :
    ¬ Realizes book cost P D z C Q S := by
  obtain ⟨pay,tree⟩ := v P p D d
  obtain ⟨hz,branches⟩ := ok
  have endpt : z ≤ lastCentre P := by
    unfold lastCentre
    split_ifs <;> omega
  have area : P = 0 → 3246-D+1 ≤ (z+1)*(113-z) := by
    intro e
    rcases branches with ⟨_,_,ha'⟩|⟨h,_⟩
    · norm_num at ha'
      omega
    omega
  obtain ⟨i,j,left,iz,zj,right,reach⟩ := tree.locate hz endpt area
  rintro ⟨t,ht,hf,lower⟩
  obtain ⟨q,s'⟩ := hf.below (pay t ht)
  obtain ⟨lq,ls⟩ := lower i j left iz zj right
  exact reach.elim (fun h => q.not_ge (h.trans lq)) (fun h => s'.not_ge (h.trans ls))

/-- Absolute deficit and first-hit slack for n=113 and h=11.
Here m₀(113)=3246 and L(113,11)=1166. -/
def deficit (F : Family) : ℤ := 3246 - ((ordinary F).card : ℤ)
def slack (F : Family) (c : ℤ) : ℤ := 1166 - ((crooked (through F c)).card : ℤ)

/-- At a second minimum of six each point other than c has a short
avoider and all members shorter than six contain both marks. -/
def Six (F : Family) (c u : ℤ) : Prop :=
  c ≠ u ∧ (∀ S ∈ F, S.card < 6 → c ∈ S ∧ u ∈ S) ∧
    (∀ y : ℤ, y ≠ c → ∃ S ∈ F, y ∉ S ∧ S.card ≤ 6)

theorem short_data {u : ℤ} {Y : Block} (w : Witness F 113 c B)
    (r : Second F c u Y) (hb : B.card = 11) (hy : Y.card = 6) : Six F c u := by
  refine ⟨r.diff,?_,?_⟩
  · intro S hS small
    constructor
    · by_contra h
      have := w.lower S (mem_avoids.mpr ⟨hS,h⟩)
      omega
    · by_contra h
      have := r.lower S (mem_avoids.mpr ⟨hS,h⟩)
      omega
  · intro y h
    obtain ⟨S,hS,miss,b⟩ := r.rest y h
    exact ⟨S,hS,miss,by omega⟩

/-- Conditional handoff from the 113 residuals of out2. The hypotheses
remaining outside this reduction are the numerical line and centre
certificates, and the transfer of the actual tariff and contact inequalities.
The two prices use the same rooted slack, step deficit and volume credit. -/
theorem reduce113 {book : Book} {cost : Costs} {u : ℤ} {Y : Block}
    (w : Witness F 113 c B) (r : Second F c u Y) (hb : B.card = 11) (hy : Y.card = 6)
    (small : 2299 ≤ (ordinary F).card) (large : (ordinary F).card ≤ 2301)
    (v : Verified book cost)
    (transfer : (113 : ℕ).choose 2 + (113+3)/4 < F.card → Six F c u →
      ∀ rev y, Oriented F 113 c rev y →
        (∀ S ∈ F, c ∈ S ∨ 0 < pos 113 rev y - pos 113 rev c →
          ∃ z ∈ S, pos 113 rev y ≤ pos 113 rev z) →
        ∃ δ V : ℤ, Realizes book cost (mode (pos 113 rev y - pos 113 rev c))
          (deficit F) (pos 113 rev c) (slack F c)
          (80*(slack F c + δ)-V) (55*(slack F c + δ)-V)) :
    F.card ≤ (113 : ℕ).choose 2 + (113+3)/4 := by
  apply le_of_not_gt
  intro big
  have d : deficit F ∈ deficits := by
    simp only [deficit,deficits,mem_insert,mem_singleton]
    omega
  obtain ⟨rev,y,o⟩ := orient w
  obtain ⟨p,hz,reach⟩ := o.selected w
  rw [hb] at hz
  obtain ⟨δ,V,fees⟩ := transfer big (short_data w r hb hy) rev y o reach
  exact v.exclude p d rfl hz fees

end
end Conjectures.Erdos272.Middle.MirrorModes

