module

public import LeanNext.StarWidths
public import LeanNext.StarInterval

/-!
Small-board star prices. The first comparison shares one sheet between
all centers, pivot positions, and blocker lists. A window certificate
also allows the actual reach, the actual left limit, and additional
short-cell savings on the remaining records. The arithmetic hypotheses
are explicit. No family or full-progression pivot assumption is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarLow
open Finset ReserveGrid PairCells PairWindow PairPivot PairAggregate StarLeaves
open scoped Classical BigOperators
noncomputable section

variable {n m g d u w L R l r k A : ℕ} {α p q β c x y P t z cap : ℤ} {B : Finset ℕ}

/-- The short triangle, independent of the outer endpoints. -/
def shorts (m : ℕ) (p q : ℤ) := ((p+(m:ℤ)-1-q).toNat+1).choose 2

theorem short_count (m : ℕ) (p q : ℤ) : (shortCells p q m).card = shorts m p q := by
  have eq : (pairs (board ((p+(m:ℤ)-1-q).toNat+1))).card = shorts m p q := by
    rw [shorts,card_pairs,card_board]
  rw [← eq]
  apply le_antisymm
  · refine count_inj (fun e : Pair => (e.2-q+1,e.1-q+(m:ℤ))) ?_ ?_
    · intro e he
      obtain ⟨h1,h2,h3,h4⟩ := mem_short.mp he
      exact mem_pairs.mpr ⟨mem_board.mpr ⟨by omega,by omega⟩,
        mem_board.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro e _ f _ he
      have h1 : e.2-q+1 = f.2-q+1 := congrArg Prod.fst he
      have h2 : e.1-q+(m:ℤ) = f.1-q+(m:ℤ) := congrArg Prod.snd he
      exact Prod.ext (by omega) (by omega)
  refine count_inj (fun e : Pair => (q-(m:ℤ)+e.2,q-1+e.1)) ?_ ?_
  · intro e he
    obtain ⟨ha,hb,hlt⟩ := mem_pairs.mp he
    obtain ⟨h1,h2⟩ := mem_board.mp ha
    obtain ⟨h3,h4⟩ := mem_board.mp hb
    exact mem_short.mpr ⟨by omega,by omega,by omega,by omega⟩
  intro e _ f _ he
  have h1 : q-(m:ℤ)+e.2 = q-(m:ℤ)+f.2 := congrArg Prod.fst he
  have h2 : q-1+e.1 = q-1+f.1 := congrArg Prod.snd he
  exact Prod.ext (by omega) (by omega)

def activeCount (α p q β : ℤ) : ℕ :=
  StarInterval.same (α-1).toNat (p-α).toNat + StarInterval.same q.toNat (β-q).toNat +
    StarInterval.rectangle (α-1).toNat (p-α).toNat q.toNat (β-q).toNat

/-- The coarse deduction uses k = 0. Each proved noncredit earns 100 more. -/
def visitor (u m k : ℕ) (α p q β : ℤ) : ℤ :=
  StarWidths.volume u (p-α).toNat (β-q).toNat -
    100 * (activeCount α p q β : ℤ) -
    (((u:ℤ)-100) * (shorts m p q : ℤ) + 100 * (k:ℤ))

def root (u w l r : ℕ) (z : ℤ) : ℤ :=
  (u:ℤ) * (StarWidths.cellsAt (z-1).toNat l r : ℤ) -
    100 * (StarInterval.rootPrice w l r : ℤ)

/-- z is any positive lower bound on reach with p ≤ z. The coarse
comparison takes z = p and L = w. Keep the empty through grid separate. -/
structure WindowPrice (u w L m k : ℕ) (α p q β z cap : ℤ) : Prop where
  empty : visitor u m k α p q β ≤ cap
  visible : ∀ l r : ℕ, l ≤ L → l+r ≤ w → z ≤ (r:ℤ) → (r:ℤ) ≤ β →
    visitor u m k α p q β + root u w l r z +
      100 * (activeCount α p q (min β (r:ℤ)) : ℤ) ≤ cap

theorem visitor_le (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hk : k + (creditsAt p q m B d).card ≤ (shortCells p q m).card) :
    awayTerm u m d B α p q β ≤ visitor u m k α p q β := by
  have hv : (ReserveGrid.rect α p q β).card = ((p-α).toNat+1)*((β-q).toNat+1) := by
    rw [ReserveGrid.rect,card_product,Int.card_Icc,Int.card_Icc]
    congr 1 <;> omega
  rw [short_count] at hk
  unfold visitor activeCount StarWidths.volume awayTerm
  rw [hv,StarInterval.active_exact ha hp hq hb,short_count,sub_mul]
  omega

theorem root_le (hz : 1 ≤ z) (ht : z ≤ t) (hr : t ≤ (r:ℤ)) (hw : l+r ≤ w) :
    (u:ℤ) * ((throughCells t l r).card : ℤ) - 100 * ((prim l r).card : ℤ) ≤
      root u w l r z := by
  have h := StarWidths.through_cells (a := (z-1).toNat) (l := l) (by omega) hr
  have hit := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg u)
  have loss := StarInterval.root_lower l r hw
  unfold root
  omega

set_option maxHeartbeats 800000 in
theorem window_le (feas : Feasible m R α p q β t)
    (hL : L+R ≤ w) (hz : p ≤ z) (ht : z ≤ t)
    (hk : k + (creditsAt p q m B d).card ≤ (shortCells p q m).card)
    (price : WindowPrice u w L m k α p q β z cap) :
    corrected u m d L B α p q β t ≤ cap := by
  have low := feas.pos.trans feas.lower
  have order := feas.reach.trans feas.middle
  have away := visitor_le (u:=u) feas.pos feas.lower order feas.upper hk
  have empty := price.empty
  have bound : throughMax u L t β (active α p q β) ≤
      (cap - visitor u m k α p q β).toNat := by
    refine Finset.sup_le fun e he => ?_
    obtain ⟨hl,hr⟩ := mem_product.mp he
    have hl' := (mem_Icc.mp hl).2
    obtain ⟨ht',hb⟩ := mem_Icc.mp hr
    have lim := feas.bound
    have pos := order.trans feas.upper
    have hr' : t ≤ (e.2:ℤ) := by omega
    have hb' : (e.2:ℤ) ≤ β := by omega
    have room : e.1+e.2 ≤ w := by omega
    have hit := price.visible e.1 e.2 hl' room (ht.trans hr') hb'
    have cost := root_le (u:=u) (low.trans hz) ht hr' room
    have refund : primitiveCount (active α p q β ∩ Icc 1 (e.2:ℤ)) =
        activeCount α p q (min β (e.2:ℤ)) :=
      StarInterval.clipped_exact feas.pos feas.lower order feas.upper (feas.reach.trans hr')
    apply Int.toNat_le_toNat
    unfold throughTerm
    rw [refund]
    omega
  unfold corrected
  omega

/-- Three prices at a common multiplier, in the original units of 100. -/
structure Sheet where
  top : ℕ
  u : ℕ
  bare : ℕ → ℕ
  pureFee : ℕ → ℕ
  mixed : ℕ → ℕ → ℕ → ℕ

def bareCells (l r : ℕ) :=
  (l+1)*(r+1) - 1 - (if 0 < l then 1 else 0) - (if 0 < r then 1 else 0)

structure Certified (S : Sheet) : Prop where
  weight : 100 ≤ S.u
  bare : ∀ w l r : ℕ, w ≤ S.top → l+r ≤ w →
    (S.u:ℤ) * (bareCells l r : ℤ) - 100 * (StarInterval.rootPrice w l r : ℤ) ≤ S.bare w
  pureFee : ∀ w l r : ℕ, w ≤ S.top → l+r ≤ w → 1 ≤ r →
    root S.u w l r 1 ≤ S.pureFee w
  mixed : ∀ w m h : ℕ, w ≤ S.top → 3 ≤ m → 1 ≤ h →
    ∀ α p q β : ℤ, Feasible m w α p q β p → (h:ℤ) ≤ q-p →
      WindowPrice S.u w w m 0 α p q β p (S.mixed w m h : ℤ)

variable {S : Sheet}

theorem bare_le (cert : Certified S) (hn : n-1 ≤ S.top) (hc : c ∈ board n) :
    PairFlags.BareBound n d S.u c (S.bare ((n-1)/d) : ℤ) := by
  intro l hl r hr
  have room := StarWidths.room hc d
  have lim : l+r ≤ (n-1)/d := by omega
  have price := cert.bare ((n-1)/d) l r ((Nat.div_le_self _ _).trans hn) lim
  have loss := StarInterval.root_lower l r lim
  rw [PairFlags.long_count]
  unfold bareCells at price
  omega

theorem pure_le (cert : Certified S) (high : w ≤ S.top) (hw : L+R ≤ w)
    (ht : 1 ≤ t) :
    throughMax S.u L t (R:ℤ) ∅ ≤ S.pureFee w := by
  have zero : primitiveCount ∅ = 0 := by
    have h : pairs (∅:Block) = ∅ := by ext e; simp
    rw [primitiveCount,h]
    simp [sift]
  refine Finset.sup_le fun e he => ?_
  obtain ⟨hl,hr⟩ := mem_product.mp he
  have hl' := (mem_Icc.mp hl).2
  obtain ⟨ha,hb⟩ := mem_Icc.mp hr
  have room : e.1+e.2 ≤ w := by omega
  have hit := cert.pureFee w _ _ high room (by omega)
  have cost := root_le (u:=S.u) le_rfl ht (show t ≤ (e.2:ℤ) by omega) room
  change (throughTerm S.u t ∅ e.1 e.2).toNat ≤ _
  unfold throughTerm
  rw [Finset.empty_inter,zero]
  omega

theorem mixed_le (cert : Certified S) (high : w ≤ S.top) (hw : L+R ≤ w)
    (hm : 3 ≤ m) (hh : 1 ≤ k) (feas : Feasible m R α p q β t)
    (sep : (k:ℤ) ≤ q-p) :
    corrected S.u m d L B α p q β t ≤ (S.mixed w m k : ℤ) := by
  have relaxed : Feasible m w α p q β p :=
    ⟨feas.pos,feas.lower,le_rfl,feas.reach.trans feas.middle,feas.upper,
      by have := feas.bound; omega,feas.firstSize,feas.lastSize⟩
  have orig := cert.mixed w m k high hm hh α p q β relaxed sep
  have price : WindowPrice S.u w L m 0 α p q β p (S.mixed w m k : ℤ) :=
    ⟨orig.empty,fun i j hi => orig.visible i j (by omega)⟩
  have hk : 0 + (creditsAt p q m B d).card ≤ (shortCells p q m).card := by
    rw [zero_add]
    exact card_le_card (filter_subset ..)
  exact window_le feas hw le_rfl feas.reach hk price

/-- All common progressions in the two numerical tests. The positive
test has the additional span bound n-2 and the negative test needs a
nonempty list. -/
structure Domain (n m g A : ℕ) (B : Finset ℕ) : Prop where
  high : 3 ≤ m
  short : m ≤ 1+n/2
  ratio : 4*m < 3*n
  threshold : StarNumerics.threshold n < m
  step : 2 ≤ g
  size : 2 ≤ A
  minimum : A ≤ m
  sparse : 2*A ≤ n+1
  span : g*(A-1) ≤ n-1
  cut : (n-1)/4 + (n-1-m).choose 2 + StarWidths.credit m g A < TripleEnd.apCost n
  candidates : PairBlockers.Candidate (PairBlockers.limit n m) B
  product : (∏ i ∈ B, i) ∣ g

theorem domain (h : StarSaturated.Canonical n m g c x y)
    (ho : ListOK n m g c x y z B) :
    Domain n m g (StarSaturated.lengthOn g x y) B := by
  have cut := h.direct
  have hs := StarSaturated.margin_eq h
  unfold StarSaturated.margin StarSaturated.credit at hs
  refine ⟨h.high,h.restricted,h.short,h.threshold,h.positive,h.pairs,h.minimum,
    h.sparse,?_,?_,ho.range,ho.product⟩
  · rw [← StarSaturated.width h]
    have := h.first
    have := h.last
    have := h.order
    omega
  unfold StarWidths.credit
  rwa [← hs]

/-- The additional cost on a live grid requires only divisibility and
enough space. The table may return zero when the gap is too large. -/
def charge (S : Sheet) (n m g A d : ℕ) : ℤ :=
  let w := (n-1)/d
  max (S.pureFee w : ℤ)
    (if d ∣ g ∧ m ≤ w then (S.mixed w m (StarWidths.gap g A d) : ℤ) else 0)

theorem separate (h : StarSaturated.Canonical n m g c x y)
    (hd : 0 < d) (dg : d ∣ g) (dx : (d:ℤ) ∣ x-c) (dy : (d:ℤ) ∣ y-c)
    (hp : p ≤ idx c d x) (hq : idx c d y ≤ q) :
    1 ≤ StarWidths.gap g (StarSaturated.lengthOn g x y) d ∧
    (StarWidths.gap g (StarSaturated.lengthOn g x y) d : ℤ) ≤ q-p := by
  let A := StarSaturated.lengthOn g x y
  have span : StarWidths.gap g A d * d = (y-x).natAbs := by
    rw [StarWidths.gap,mul_comm (g/d),mul_assoc,Nat.div_mul_cancel dg,
      StarSaturated.width h,mul_comm (A-1)]
  have ho := h.order
  have he : (d:ℤ) * (StarWidths.gap g A d : ℤ) = y-x := by
    rw [mul_comm,← Nat.cast_mul,span]
    omega
  have hz : (StarWidths.gap g A d : ℤ) = idx c d y - idx c d x := by
    apply mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega)
    rw [mul_sub,he,idx,idx,Int.mul_ediv_cancel' dy,Int.mul_ediv_cancel' dx]
    omega
  change 1 ≤ StarWidths.gap g A d ∧ (StarWidths.gap g A d : ℤ) ≤ q-p
  constructor
  · by_contra! low
    rw [show StarWidths.gap g A d = 0 by omega,Nat.cast_zero,mul_zero] at he
    omega
  omega

theorem marked (cert : Certified S) (hn : n-1 ≤ S.top)
    (h : StarSaturated.Canonical n m g c x y) (hd : 0 < d) (hp : 1 ≤ P) :
    MarkedStep n m g d S.u c x y P B
      (charge S n m g (StarSaturated.lengthOn g x y) d) := by
  have room := StarWidths.room h.point d
  have high := (Nat.div_le_self (n-1) d).trans hn
  constructor
  · exact le_trans (Int.ofNat_le.mpr (pure_le cert high room (reach_pos hp hd)))
      (le_max_left _ _)
  intro dg dx dy α p q β feas _ hx hy
  have fit : m ≤ (n-1)/d := by
    have := feas.pos
    have := feas.lower
    have := feas.lastSize
    have := feas.bound
    omega
  obtain ⟨sep,dist⟩ := separate h hd dg dx dy hx hy
  refine le_trans (mixed_le cert high room h.high sep feas dist) ?_
  simp only [charge,ite_eq_left (show d ∣ g ∧ m ≤ (n-1)/d from ⟨dg,fit⟩)]
  exact le_max_right _ _

/-- The fixed term may be bounded once per class. This hypothesis
can ignore the residue and nonempty-box restrictions. -/
def Fixed (n m g A u : ℕ) (B : Finset ℕ) (fee : ℤ) : Prop :=
  ∀ c x y z : ℤ, StarSaturated.Canonical n m g c x y →
    StarSaturated.lengthOn g x y = A → z ≤ x →
      markedOverhead n m g u c x y z B ≤ fee

def Coarse (positive : Bool) (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  ∃ S : Sheet, Certified S ∧ n-1 ≤ S.top ∧ ∃ fee : ℤ, Fixed n m g A S.u B fee ∧
    fee + (∑ d ∈ live n B,
      if positive then charge S n m g A d else (S.bare ((n-1)/d) : ℤ)) <
    target n m S.u (StarWidths.credit m g A)

/-- On exceptions the cap may depend on every pivot parameter.
The signed root test uses the true reach and separate left/right limits.
The noncredit count k may be a lower bound. -/
structure PivotStep (n m g d u : ℕ) (c x y P : ℤ) (B : Finset ℕ) (cap : ℤ) : Prop where
  zero : 0 ≤ cap
  roots : ∀ l r : ℕ, l ≤ leftLimit c d → r ≤ rightLimit n c d → reach P d ≤ (r:ℤ) →
    root u ((n-1)/d) l r (reach P d) ≤ cap
  windows : d ∣ g → (d:ℤ) ∣ x-c → ∀ α p q β : ℤ,
    Feasible m (rightLimit n c d) α p q β (reach P d) →
    p ≤ P/(d:ℤ) → idx c d y ≤ q →
    ∃ k : ℕ, k + (creditsAt p q m B d).card ≤ shorts m p q ∧
      WindowPrice u ((n-1)/d) (leftLimit c d) m k α p q β (reach P d) cap

theorem pivot_marked (hc : c ∈ board n) (hd : 0 < d) (hp : 1 ≤ P)
    (price : PivotStep n m g d u c x y P B cap) : MarkedStep n m g d u c x y P B cap := by
  have room := StarWidths.room hc d
  constructor
  · have pos := reach_pos hp hd
    have zero : primitiveCount ∅ = 0 := by
      have h : pairs (∅:Block) = ∅ := by ext e; simp
      rw [primitiveCount,h]
      simp [sift]
    have ht : throughMax u (leftLimit c d) (reach P d) (rightLimit n c d : ℤ) ∅ ≤ cap.toNat := by
      refine Finset.sup_le fun e he => ?_
      obtain ⟨hl,hr⟩ := mem_product.mp he
      have hl' := (mem_Icc.mp hl).2
      obtain ⟨ha,hb⟩ := mem_Icc.mp hr
      have hreach : reach P d ≤ (e.2:ℤ) := by omega
      have paid := price.roots e.1 e.2 hl' (by omega) hreach
      have cost := root_le (u:=u) pos le_rfl hreach
        (show e.1+e.2 ≤ (n-1)/d by omega)
      change (throughTerm u (reach P d) ∅ e.1 e.2).toNat ≤ _
      apply Int.toNat_le_toNat
      unfold throughTerm
      rw [Finset.empty_inter,zero]
      omega
    have := price.zero
    omega
  intro dg dx _ α p q β feas hx _ hy
  obtain ⟨k,hk,win⟩ := price.windows dg dx α p q β feas hx hy
  rw [← short_count] at hk
  exact window_le feas room feas.reach le_rfl hk win

def Referral (n m g A : ℕ) (B : Finset ℕ) : Prop :=
  ∀ c x y P : ℤ, StarSaturated.Canonical n m g c x y →
    StarSaturated.lengthOn g x y = A → 1 ≤ P → P ≤ (n:ℤ)-c-m+1 → c+P ≤ x →
    ListOK n m g c x y (c+P) B →
    ∃ u : ℕ, 100 ≤ u ∧ ∃ f : ℕ → ℤ,
      (∀ d ∈ live n B, PivotStep n m g d u c x y P B (f d)) ∧
      markedOverhead n m g u c x y (c+P) B + (∑ d ∈ live n B, f d) <
        target n m u (StarWidths.credit m g A)

structure Table (n : ℕ) : Prop where
  negative : ∀ m g A B, Domain n m g A B → B.Nonempty → Coarse false n m g A B
  positive : ∀ m g A B, Domain n m g A B → g*(A-1) ≤ n-2 →
    Coarse true n m g A B ∨ Referral n m g A B

theorem saturated (test : Table n) : StarSaturated.Table n := by
  intro m _ c _ x _ y _ g _ h
  constructor
  · intro P hp ht hx B ok
    have span : g * (StarSaturated.lengthOn g x y - 1) ≤ n-2 := by
      rw [← StarSaturated.width h]
      have := (mem_board.mp h.point).1
      have := h.order
      have := h.last
      omega
    rcases test.positive _ _ _ _ (domain h ok) span with coarse|fine
    · obtain ⟨S,cert,hn,fee,hfee,paid⟩ := coarse
      refine ⟨S.u,cert.weight,charge S n m g (StarSaturated.lengthOn g x y),?_,?_⟩
      · intro d hd
        exact marked cert hn h (mem_Icc.mp (mem_filter.mp hd).1).1 hp
      apply lt_of_le_of_lt (add_le_add (hfee c x y _ h rfl hx) le_rfl)
      simpa [StarWidths.credit,StarSaturated.credit] using paid
    obtain ⟨u,hu,f,hf,paid⟩ := fine c x y P h rfl hp ht hx ok
    exact ⟨u,hu,f,fun d hd => pivot_marked h.point
      (mem_Icc.mp (mem_filter.mp hd).1).1 hp (hf d hd),paid⟩
  intro B ne ok
  obtain ⟨S,cert,hn,fee,hfee,paid⟩ := test.negative _ _ _ _ (domain h ok) ne
  refine ⟨S.u,cert.weight,fun d => (S.bare ((n-1)/d) : ℤ),
    fun _ _ => bare_le cert hn h.point,?_⟩
  apply lt_of_le_of_lt (add_le_add (hfee c x y x h rfl le_rfl) le_rfl)
  simpa [StarWidths.credit,StarSaturated.credit] using paid

theorem pairCase (lo : 22 ≤ n) (hi : n ≤ 99) (test : Table n) :
    MiddleBridge.PairCase n :=
  StarSaturated.pairCase lo (by omega) (saturated test)

end
end Conjectures.Erdos272.Middle.StarLow
