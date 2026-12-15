module

public import LeanNext.TripleInner

/-!
Ordinary endpoint windows on 52 through 57. The full triangular
deduction up to distance eleven can be used even at an off-centre
pivot. Restrict each side to t available positions. Each of the two
cuts discards at most (12-t)(13-t)/2 cells, a cost paid by the area
lost from moving the pivot away from the middle.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyWindow
open Finset WorstPoint
open TripleInner (band lost)
open scoped Classical
noncomputable section

variable {F : Family} {W : Block} {n : ℕ} {p c x y z : ℤ}

private def price (n : ℕ) := TripleEnd.stepCost (n-1) 1 + 3

private def rectCells (n : ℕ) (p : ℤ) : Pool := Icc 1 p ×ˢ Icc p (n:ℤ)

private def taken (F : Family) : Pool := (ordinary F).image (fun S => (lo S,hi S))

private def gapsAt (F : Family) (n : ℕ) (p : ℤ) : Pool := rectCells n p \ taken F

private def outerGap (F : Family) (n : ℕ) : Pool :=
  (Icc 1 13 ×ˢ Icc ((n:ℤ)-12) (n:ℤ)) \ taken F

/- The full rectangle has l and r choices of endpoints. When its area
is within 144 of the price, the pivot is strictly inside the core.
The last two inequalities absorb the shift of the pivot from the middle. -/
private def cut (t : ℕ) := (12-t)*(13-t)

private def span (l r : ℕ) := min 12 (min (l-12) (r-12))

private def check (n l : ℕ) : Bool :=
  let r := n+1-l
  decide (l*r ≤ price n ∧ (price n < l*r+144 →
    13 < l ∧ 13 < r ∧ l*r + cut (span l r) ≤ price n ∧
    l*r + (n+1-24)^2/4 ≤ price n + (l-12)*(r-12) ∧
    l*r + 144 ≤ price n + (l-12)*(r-12)))

private def run (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => run f a t && f (a+t)

private theorem run_ok {f : ℕ → Bool} {a t i : ℕ} (h : run f a t = true)
    (hl : a ≤ i) (hu : i < a+t) : f i = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run, Bool.and_eq_true] at h
    by_cases he : i = a+t
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem boards : run (fun n => run (check n) 1 n) 52 6 = true := by
  decide +kernel

private theorem anchor (w : Witness F n c W) (hn : 52 ≤ n) :
    ∃ p ∈ board n, Holes.Atlas n (ordinary F) p := by
  have sub : ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  obtain ⟨p,a⟩ := Holes.atlas_of w.good w.inside sub
    (fun _ hs => byStep_line (F := F) Subset.rfl hs)
  by_cases he : (ordinary F).Nonempty
  · obtain ⟨S,hs⟩ := he
    exact ⟨p,a.inside hs (a.centre hs),a⟩
  refine ⟨1,mem_board.mpr ⟨le_rfl,by omega⟩,a.inside,a.line,?_⟩
  intro S hs
  exact (he ⟨S,hs⟩).elim

private theorem account (a : Holes.Atlas n (ordinary F) p) :
    (ordinary F).card + (gapsAt F n p).card = (rectCells n p).card := by
  have count : (taken F).card = (ordinary F).card := by
    apply card_image_of_injOn
    intro S hs T ht he
    exact (a.line hs).ext (a.line ht) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have sub : taken F ⊆ rectCells n p := by
    intro e he
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    have hl := mem_board.mp (a.inside hs (lo_mem (a.line hs).ne))
    have hr := mem_board.mp (a.inside hs (hi_mem (a.line hs).ne))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hl.1,lo_le (a.centre hs)⟩,
      mem_Icc.mpr ⟨le_hi (a.centre hs),hr.2⟩⟩
  rw [Nat.add_comm,← count]
  exact card_sdiff_add_card_eq_card sub

private structure Central (F : Family) (n : ℕ) (p : ℤ) : Prop where
  atlas : Holes.Atlas n (ordinary F) p
  left : 13 < p
  right : p < (n:ℤ)-12
  basic : (rectCells n p).card ≤ price n
  clipped : (rectCells n p).card + cut (span p.toNat (n+1-p.toNat)) ≤ price n
  strip : (rectCells n p).card + (n+1-24)^2/4 ≤ price n +
    (Icc 13 p).card * (Icc p ((n:ℤ)-12)).card
  whole : (rectCells n p).card + 144 ≤ price n +
    (Icc 13 p).card * (Icc p ((n:ℤ)-12)).card

private theorem central (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (busy : price n < (ordinary F).card + 144) : ∃ p, Central F n p := by
  obtain ⟨p,hp,a⟩ := anchor w hn
  obtain ⟨hl,hr⟩ := mem_board.mp hp
  have row := run_ok boards hn (by omega : n < 52+6)
  have cell := run_ok row (by omega : 1 ≤ p.toNat) (by omega)
  have area : (rectCells n p).card = p.toNat * (n+1-p.toNat) := by
    rw [rectCells,card_product,Int.card_Icc,Int.card_Icc]
    congr 1 <;> omega
  have large := account a
  rw [area] at large
  have hcheck := of_decide_eq_true (show decide (p.toNat*(n+1-p.toNat) ≤ price n ∧
      (price n < p.toNat*(n+1-p.toNat)+144 →
        13 < p.toNat ∧ 13 < n+1-p.toNat ∧
        p.toNat*(n+1-p.toNat) + cut (span p.toNat (n+1-p.toNat)) ≤ price n ∧
        p.toNat*(n+1-p.toNat)+(n+1-24)^2/4 ≤ price n + (p.toNat-12)*(n+1-p.toNat-12) ∧
        p.toNat*(n+1-p.toNat)+144 ≤ price n + (p.toNat-12)*(n+1-p.toNat-12))) = true
    from cell)
  obtain ⟨basic,cond⟩ := hcheck
  obtain ⟨l,r,clipped,strip,whole⟩ := cond (by omega)
  have hleft : (Icc 13 p).card = p.toNat-12 := by rw [Int.card_Icc]; omega
  have hright : (Icc p ((n:ℤ)-12)).card = n+1-p.toNat-12 := by rw [Int.card_Icc]; omega
  refine ⟨p,a,by omega,by omega,?_,?_,?_,?_⟩
  · rwa [area]
  · rwa [area]
  · rwa [area,hleft,hright]
  rwa [area,hleft,hright]

private theorem outer_sub (h : Central F n p) : outerGap F n ⊆ gapsAt F n p := by
  intro e he
  obtain ⟨hm,hn⟩ := mem_sdiff.mp he
  obtain ⟨hl,hr⟩ := mem_product.mp hm
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  obtain ⟨h3,h4⟩ := mem_Icc.mp hr
  exact mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans h.left.le⟩,
    mem_Icc.mpr ⟨h.right.le.trans h3,h4⟩⟩,hn⟩

private theorem perimeter : run (fun v =>
    decide (min 144 (9*(26-v)) + v*v/4 ≤ 169)) 0 27 = true := by decide +kernel

private theorem outer_price (h : Central F n p) :
    min 144 (9 * lost F n) ≤ (outerGap F n).card := by
  let J := Holes.region (band F n)
  let L : Block := Icc 1 13
  let R : Block := Icc ((n:ℤ)-12) (n:ℤ)
  have both (e : Pair) (he : e ∈ taken F) (hl : e.1 ∈ L) (hr : e.2 ∈ R) :
      e.1 ∈ J ∧ e.2 ∈ J := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    have h1 : lo S ≤ 13 := (mem_Icc.mp hl).2
    have h2 : (n:ℤ)-12 ≤ hi S := (mem_Icc.mp hr).1
    have hb : S ∈ band F n := by
      refine mem_filter.mpr ⟨hs,?_⟩
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
      rw [(h.atlas.line hs).interval]
      exact mem_Icc.mpr ⟨h1.trans hz1,hz2.trans h2⟩
    exact ⟨Holes.mem_region.mpr ⟨S,hb,lo_mem (h.atlas.line hs).ne⟩,
      Holes.mem_region.mpr ⟨S,hb,hi_mem (h.atlas.line hs).ne⟩⟩
  let A := L \ (L \ J)
  let B := R \ (R \ J)
  have sub : (L ×ˢ R) \ (A ×ˢ B) ⊆ outerGap F n := by
    intro e he
    obtain ⟨hm,hout⟩ := mem_sdiff.mp he
    obtain ⟨hl,hr⟩ := mem_product.mp hm
    refine mem_sdiff.mpr ⟨hm,?_⟩
    intro ht
    obtain ⟨hlj,hrj⟩ := both e ht hl hr
    exact hout (mem_product.mpr
      ⟨mem_sdiff.mpr ⟨hl,fun h' => (mem_sdiff.mp h').2 hlj⟩,
       mem_sdiff.mpr ⟨hr,fun h' => (mem_sdiff.mp h').2 hrj⟩⟩)
  have arms : A ×ˢ B ⊆ L ×ˢ R := by
    intro e he
    obtain ⟨hl,hr⟩ := mem_product.mp he
    exact mem_product.mpr ⟨(mem_sdiff.mp hl).1,(mem_sdiff.mp hr).1⟩
  have cL : L.card = 13 := by rw [show L = Icc 1 13 from rfl,Int.card_Icc]; decide
  have cR : R.card = 13 := by unfold R; rw [Int.card_Icc]; omega
  have hA : A.card + (L \ J).card = 13 :=
    (card_sdiff_add_card_eq_card (show L \ J ⊆ L from fun _ hm => (mem_sdiff.mp hm).1)).trans cL
  have hB : B.card + (R \ J).card = 13 :=
    (card_sdiff_add_card_eq_card (show R \ J ⊆ R from fun _ hm => (mem_sdiff.mp hm).1)).trans cR
  have area := card_sdiff_add_card_eq_card arms
  rw [card_product,card_product,cL,cR] at area
  have cost := card_le_card sub
  by_cases ne : (band F n).Nonempty
  case neg =>
    have he : J = ∅ := by simp [J,Holes.region,not_nonempty_iff_eq_empty.mp ne]
    have zero : A.card = 0 := by simp [A,he]
    rw [zero,Nat.zero_mul] at area
    omega
  obtain ⟨S,hs⟩ := ne
  have sub : TripleInner.core n ⊆ J := fun _ hz =>
    Holes.mem_region.mpr ⟨S,hs,(mem_filter.mp hs).2 hz⟩
  have gone : lost F n ≤ (board n \ J).card := by
    have hs := card_le_card (show board n ⊆ (board n \ J) ∪ J from by
      intro z hz
      by_cases hj : z ∈ J
      · exact mem_union.mpr (.inr hj)
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,hj⟩)))
    have hsum := hs.trans (card_union_le _ _)
    rw [card_board] at hsum
    change n-J.card ≤ _
    omega
  have ends : (board n \ J).card ≤ (L \ J).card + (R \ J).card := by
    apply count_union
    intro z hz
    obtain ⟨hb,hj⟩ := mem_sdiff.mp hz
    obtain ⟨h1,h2⟩ := mem_board.mp hb
    by_cases lc : z ≤ 13
    · exact .inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1,lc⟩,hj⟩)
    have rc : (n:ℤ)-12 ≤ z := by
      by_contra hn
      exact hj (sub (mem_Icc.mpr ⟨by omega,by omega⟩))
    exact .inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨rc,h2⟩,hj⟩)
  have hp := run_ok perimeter (Nat.zero_le (A.card+B.card)) (by omega)
  have hx := of_decide_eq_true (show decide
    (min 144 (9*(26-(A.card+B.card))) + (A.card+B.card)*(A.card+B.card)/4 ≤ 169) = true
    from hp)
  have sq := product_bound A.card B.card
  omega

private theorem core_of (a : Holes.Atlas n (ordinary F) p) {S : Block}
    (hs : S ∈ ordinary F) (hl : 13 ≤ lo S) (hr : hi S ≤ (n:ℤ)-12) :
    S ⊆ TripleInner.core n := by
  rw [(a.line hs).interval]
  exact fun _ hz => mem_Icc.mpr
    ⟨hl.trans (mem_Icc.mp hz).1,(mem_Icc.mp hz).2.trans hr⟩

private def allowed (n : ℕ) (x y : ℤ) : Pool :=
  Icc 13 (min x y) ×ˢ Icc (max x y) ((n:ℤ)-12)

private theorem allowed_price (hx : x ∈ TripleInner.core n) (hy : y ∈ TripleInner.core n) :
    (allowed n x y).card ≤ (n+1-24-(y-x).natAbs)^2/4 := by
  obtain ⟨x1,x2⟩ := mem_Icc.mp hx
  obtain ⟨y1,y2⟩ := mem_Icc.mp hy
  have hs : (Icc 13 (min x y)).card + (Icc (max x y) ((n:ℤ)-12)).card =
      n+1-24-(y-x).natAbs := by
    rw [Int.card_Icc,Int.card_Icc]
    rcases le_total x y with h | h
    · rw [min_eq_left h,max_eq_right h]
      omega
    rw [min_eq_right h,max_eq_left h]
    omega
  rw [allowed,card_product,sq,← hs]
  exact product_bound _ _

private theorem strip_price (h : Central F n p) (hx : x ∈ TripleInner.core n) (hy : y ∈ TripleInner.core n)
    (fixed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n → x ∈ S ∧ y ∈ S) :
    (outerGap F n).card + (Icc 13 p).card * (Icc p ((n:ℤ)-12)).card ≤
      (gapsAt F n p).card + (allowed n x y).card := by
  let D : Pool := Icc 13 p ×ˢ Icc p ((n:ℤ)-12)
  let E := D \ allowed n x y
  have size : D.card ≤ E.card + (allowed n x y).card := by
    apply count_union
    intro e he
    by_cases ht : e ∈ allowed n x y
    · exact .inr ht
    exact .inl (mem_sdiff.mpr ⟨he,ht⟩)
  have sub : E ⊆ gapsAt F n p := by
    intro e he
    obtain ⟨hm,out⟩ := mem_sdiff.mp he
    obtain ⟨hl,hr⟩ := mem_product.mp hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    obtain ⟨h3,h4⟩ := mem_Icc.mp hr
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,
      mem_Icc.mpr ⟨h3,by omega⟩⟩,?_⟩
    intro ht
    obtain ⟨S,hs,heq⟩ := mem_image.mp ht
    subst e
    obtain ⟨u,v⟩ := fixed S hs (core_of h.atlas hs h1 h4)
    exact out (mem_product.mpr ⟨mem_Icc.mpr ⟨h1,le_min (lo_le u) (lo_le v)⟩,
      mem_Icc.mpr ⟨max_le (le_hi u) (le_hi v),h4⟩⟩)
  have apart : Disjoint (outerGap F n) E := by
    refine disjoint_left.mpr ?_
    intro e he hm
    obtain ⟨a,b⟩ := mem_product.mp (mem_sdiff.mp he).1
    obtain ⟨u,v⟩ := mem_product.mp (mem_sdiff.mp hm).1
    have loe := (mem_Icc.mp a).2
    have hie := (mem_Icc.mp b).1
    obtain ⟨x1,x2⟩ := mem_Icc.mp hx
    obtain ⟨y1,y2⟩ := mem_Icc.mp hy
    exact (mem_sdiff.mp hm).2 (mem_product.mpr
      ⟨mem_Icc.mpr ⟨(mem_Icc.mp u).1,loe.trans (le_min x1 y1)⟩,
       mem_Icc.mpr ⟨(max_le x2 y2).trans hie,(mem_Icc.mp v).2⟩⟩)
  have cost := card_le_card (union_subset (outer_sub h) sub)
  rw [card_union_of_disjoint apart] at cost
  have dsize : D.card = (Icc 13 p).card * (Icc p ((n:ℤ)-12)).card := by
    unfold D
    rw [card_product]
  omega

theorem many (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57) :
    (ordinary F).card + min 144 (9 * lost F n) ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 144
  · obtain ⟨p,h⟩ := central w hn hu busy
    have hc := (outer_price h).trans (card_le_card (outer_sub h))
    have he := account h.atlas
    have hb := h.basic
    omega
  omega

theorem one (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (hx : x ∈ TripleInner.core n) (hy : y ∈ TripleInner.core n) (_ne : x ≠ y)
    (fixed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n → x ∈ S ∧ y ∈ S) :
    (ordinary F).card + min 144 (9 * lost F n +
      ((n+1-24)^2/4 - (n+1-24-(y-x).natAbs)^2/4)) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 144
  · obtain ⟨p,h⟩ := central w hn hu busy
    have hc := strip_price h hx hy fixed
    have hp := allowed_price hx hy
    have ho := outer_price h
    have he := account h.atlas
    have hs := h.strip
    have ht := many w hn hu
    change _ ≤ price n at ht
    omega
  omega

theorem none (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (miss : ∀ S ∈ ordinary F, ¬ S ⊆ TripleInner.core n) :
    (ordinary F).card + 144 ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_contra bad
  obtain ⟨p,h⟩ := central w hn hu (by omega)
  have sub : Icc 13 p ×ˢ Icc p ((n:ℤ)-12) ⊆ gapsAt F n p := by
    intro e he
    obtain ⟨hl,hr⟩ := mem_product.mp he
    obtain ⟨h1,h2⟩ := mem_Icc.mp hl
    obtain ⟨h3,h4⟩ := mem_Icc.mp hr
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,
      mem_Icc.mpr ⟨h3,by omega⟩⟩,?_⟩
    intro ht
    obtain ⟨S,hs,heq⟩ := mem_image.mp ht
    subst e
    exact miss S hs (core_of h.atlas hs h1 h4)
  have cost := card_le_card sub
  rw [card_product] at cost
  have hw := h.whole
  have he := account h.atlas
  omega

private def triangle (m t : ℕ) : Finset (ℕ × ℕ) :=
  (range t ×ˢ range t).filter (fun e => e.1+e.2 < m)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private theorem sizes : run (fun m => run (fun t =>
    decide (m*(m+1)/2 ≤ (triangle m t).card + cut t)) 0 13) 0 13 = true := by
  decide +kernel

private theorem pay_short (h : Central F n p) (hn : 52 ≤ n) {m t : ℕ}
    (hm : m ≤ 12) (hl : (t:ℤ)+12 ≤ p) (hr : p+(t:ℤ) ≤ (n:ℤ)-11)
    {Z : Pool} (allowed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n →
      (hi S-lo S).natAbs < m → (lo S,hi S) ∈ Z) :
    (outerGap F n).card + (triangle m t).card ≤ (gapsAt F n p).card + Z.card := by
  have cover : (triangle m t).card ≤ ((gapsAt F n p \ outerGap F n) ∪ Z).card := by
    refine count_inj (fun e : ℕ × ℕ => (p-(e.1:ℤ),p+(e.2:ℤ))) ?_ ?_
    · intro e he
      obtain ⟨hs,sm⟩ := mem_filter.mp he
      obtain ⟨a,b⟩ := mem_product.mp hs
      have ha := mem_range.mp a
      have hb := mem_range.mp b
      let q : Pair := (p-(e.1:ℤ),p+(e.2:ℤ))
      have hq : 13 ≤ q.1 ∧ q.1 ≤ p ∧ p ≤ q.2 ∧ q.2 ≤ (n:ℤ)-12 ∧
          (q.2-q.1).natAbs < m := by
        dsimp [q]
        omega
      change q ∈ (gapsAt F n p \ outerGap F n) ∪ Z
      by_cases occupied : q ∈ taken F
      · obtain ⟨S,hS,eq⟩ := mem_image.mp occupied
        rw [← eq] at hq ⊢
        exact mem_union.mpr (.inr (allowed S hS (core_of h.atlas hS hq.1 hq.2.2.2.1)
          hq.2.2.2.2))
      refine mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hq.2.1⟩,
          mem_Icc.mpr ⟨hq.2.2.1,by omega⟩⟩,occupied⟩,?_⟩))
      intro hout
      obtain ⟨a',b'⟩ := mem_product.mp (mem_sdiff.mp hout).1
      have left := (mem_Icc.mp a').2
      have right := (mem_Icc.mp b').1
      omega
    intro e _ f _ eq
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj eq
    exact Prod.ext (by omega) (by omega)
  have sum := cover.trans (card_union_le _ _)
  have split := card_sdiff_add_card_eq_card (outer_sub h)
  omega

/-- At most Z.card short intervals may occur, and only at the specified
endpoint pairs. The missing cells here are disjoint from the outer gaps. -/
theorem extra (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    {m : ℕ} (hm : m ≤ 12) {Z : Pool} (allowed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n →
      (hi S-lo S).natAbs < m → (lo S,hi S) ∈ Z) :
    (ordinary F).card + min 144 (9 * lost F n + (m*(m+1)/2-Z.card)) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 144
  · obtain ⟨p,h⟩ := central w hn hu busy
    let t := span p.toNat (n+1-p.toNat)
    have tl : t ≤ 12 := min_le_left ..
    have ml := run_ok sizes (Nat.zero_le m) (by omega)
    have hx := run_ok ml (Nat.zero_le t) (by omega)
    have size := of_decide_eq_true (show decide
      (m*(m+1)/2 ≤ (triangle m t).card + cut t) = true from hx)
    have ho := outer_price h
    have he := account h.atlas
    have area : (rectCells n p).card + cut t ≤ price n := h.clipped
    have already := many w hn hu
    change _ ≤ price n at already
    have left : (t:ℤ)+12 ≤ p := by
      have l := h.left
      unfold t span
      omega
    have right : p+(t:ℤ) ≤ (n:ℤ)-11 := by
      have r := h.right
      unfold t span
      omega
    have hc := pay_short h hn hm left right allowed
    omega
  omega

end
end Conjectures.Erdos272.Middle.TripleTinyWindow
