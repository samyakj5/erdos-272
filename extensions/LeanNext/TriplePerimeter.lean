module

public import LeanNext.TripleInner

/-!
The occupied outer endpoints are confined to the product of the parts
of the two arms that are covered by intervals containing the whole core.
A second disjoint set of gaps comes from short intervals at the pivot.
At an extreme pivot two cells may be clipped, paid by the area deficit.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriplePerimeter
open Finset WorstPoint
open TripleInner (band lost)
open scoped Classical
noncomputable section

variable {F : Family} {W : Block} {n : ℕ} {p c : ℤ}

private def price (n : ℕ) := TripleEnd.stepCost (n-1) 1 + 3

private def rectCells (n : ℕ) (p : ℤ) : Pool := Icc 1 p ×ˢ Icc p (n:ℤ)

private def taken (F : Family) : Pool := (ordinary F).image (fun S => (lo S,hi S))

private def gapsAt (F : Family) (n : ℕ) (p : ℤ) : Pool := rectCells n p \ taken F

private def outerGap (F : Family) (n : ℕ) : Pool :=
  (Icc 1 13 ×ˢ Icc ((n:ℤ)-12) (n:ℤ)) \ taken F

/- The full rectangle has l and r choices of endpoints. When its area
is within 144 of the price, a strip of five cells fits on each side.
If a sixth cell may fail to fit then the area saves at least two cells. -/
private def check (n l : ℕ) : Bool :=
  let r := n+1-l
  decide (l*r ≤ price n ∧ (price n < l*r+144 →
    17 < l ∧ 17 < r ∧ ((l < 19 ∨ r < 19) → l*r+2 ≤ price n)))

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
private theorem boards : run (fun n => run (check n) 1 n) 58 14 = true := by
  decide +kernel

private theorem anchor (w : Witness F n c W) (hn : 58 ≤ n) :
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
  left : 17 < p
  right : p < (n:ℤ)-16
  basic : (rectCells n p).card ≤ price n
  edge : p < 19 ∨ (n:ℤ)+1-p < 19 → (rectCells n p).card + 2 ≤ price n

private theorem central (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71)
    (busy : price n < (ordinary F).card + 144) : ∃ p, Central F n p := by
  obtain ⟨p,hp,a⟩ := anchor w hn
  obtain ⟨hl,hr⟩ := mem_board.mp hp
  have row := run_ok boards hn (by omega : n < 58+14)
  have cell := run_ok row (by omega : 1 ≤ p.toNat) (by omega)
  have area : (rectCells n p).card = p.toNat * (n+1-p.toNat) := by
    rw [rectCells,card_product,Int.card_Icc,Int.card_Icc]
    congr 1 <;> omega
  have large := account a
  rw [area] at large
  have hcheck := of_decide_eq_true (show decide (p.toNat*(n+1-p.toNat) ≤ price n ∧
      (price n < p.toNat*(n+1-p.toNat)+144 →
        17 < p.toNat ∧ 17 < n+1-p.toNat ∧
        ((p.toNat < 19 ∨ n+1-p.toNat < 19) →
          p.toNat*(n+1-p.toNat)+2 ≤ price n))) = true from cell)
  obtain ⟨basic,cond⟩ := hcheck
  obtain ⟨l,r,edge⟩ := cond (by omega)
  refine ⟨p,a,by omega,by omega,?_,?_⟩
  · rwa [area]
  intro he
  rw [area]
  exact edge (by omega)

private theorem outer_sub (h : Central F n p) : outerGap F n ⊆ gapsAt F n p := by
  intro e he
  obtain ⟨hm,hn⟩ := mem_sdiff.mp he
  obtain ⟨hl,hr⟩ := mem_product.mp hm
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  obtain ⟨h3,h4⟩ := mem_Icc.mp hr
  have l := h.left
  have r := h.right
  exact mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1,by omega⟩,
    mem_Icc.mpr ⟨by omega,h4⟩⟩,hn⟩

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

private def triangle (m t : ℕ) : Finset (ℕ × ℕ) :=
  (range t ×ˢ range t).filter (fun e => e.1+e.2 < m)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem sizes : run (fun m =>
    decide (m*(m+1)/2 ≤ (triangle m 7).card ∧
      m*(m+1)/2 ≤ (triangle m 6).card+2)) 0 8 = true := by decide +kernel

private theorem pay_short (h : Central F n p) (hn : 58 ≤ n) {m t : ℕ}
    (hm : m ≤ 7) (hl : (t:ℤ)+12 ≤ p) (hr : p+(t:ℤ) ≤ (n:ℤ)-11)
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

theorem many (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71) :
    (ordinary F).card + min 144 (9 * lost F n) ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 144
  · obtain ⟨p,h⟩ := central w hn hu busy
    have hc := (outer_price h).trans (card_le_card (outer_sub h))
    have he := account h.atlas
    have hb := h.basic
    omega
  omega

/-- At most Z.card short intervals may occur, and only at the specified
endpoint pairs. The missing cells here are disjoint from the outer gaps. -/
theorem extra (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71)
    {m : ℕ} (hm : m ≤ 7) {Z : Pool} (allowed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n →
      (hi S-lo S).natAbs < m → (lo S,hi S) ∈ Z) :
    (ordinary F).card + min 144 (9 * lost F n + (m*(m+1)/2-Z.card)) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 144
  · obtain ⟨p,h⟩ := central w hn hu busy
    have hx := run_ok sizes (Nat.zero_le m) (by omega)
    have size := of_decide_eq_true (show decide (m*(m+1)/2 ≤ (triangle m 7).card ∧
      m*(m+1)/2 ≤ (triangle m 6).card+2) = true from hx)
    have ho := outer_price h
    have he := account h.atlas
    have base := h.basic
    have already := many w hn hu
    change _ ≤ price n at already
    by_cases edge : p < 19 ∨ (n:ℤ)+1-p < 19
    · have area := h.edge edge
      have l := h.left
      have r := h.right
      have hc := pay_short h hn (t:=6) hm (by omega) (by omega) allowed
      omega
    have hc := pay_short h hn (t:=7) hm (by omega) (by omega) allowed
    omega
  omega

theorem two (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71)
    {m : ℕ} (hm : m ≤ 7)
    (dist : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n → m ≤ (hi S-lo S).natAbs) :
    (ordinary F).card + min 144 (6 * lost F n + m*(m+1)/2) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  have he := extra w hn hu hm (Z := ∅)
    (fun S hs sub hlt => False.elim ((dist S hs sub).not_gt hlt))
  rw [card_empty,Nat.sub_zero] at he
  omega

theorem four (w : Witness F n c W) (hn : 58 ≤ n) (hu : n ≤ 71)
    (dist : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n → 4 ≤ (hi S-lo S).natAbs)
    {x y : ℤ} (fixed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n →
      (hi S-lo S).natAbs = 4 → lo S = x ∨ lo S = y) :
    (ordinary F).card + min 144 (6 * lost F n + 11) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  let Z : Pool := {(x,x+4),(y,y+4)}
  have small : Z.card ≤ 2 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)
  have allowed : ∀ S ∈ ordinary F, S ⊆ TripleInner.core n →
      (hi S-lo S).natAbs < 5 → (lo S,hi S) ∈ Z := by
    intro S hs sub low
    have d := dist S hs sub
    have line : Line S 1 := byStep_line (F := F) Subset.rfl hs
    have lt := lo_le (hi_mem line.ne)
    have eq : (hi S-lo S).natAbs = 4 := by omega
    have last : hi S = lo S + 4 := by omega
    rcases fixed S hs sub eq with h | h
    · rw [last,h]
      exact mem_insert_self ..
    rw [last,h]
    exact mem_insert.mpr (.inr (mem_singleton_self _))
  have he := extra w hn hu (by decide : 5 ≤ 7) allowed
  omega

end
end Conjectures.Erdos272.Middle.TriplePerimeter
