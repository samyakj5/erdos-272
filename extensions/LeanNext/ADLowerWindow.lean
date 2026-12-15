module

public import LeanNext.TripleEnd

/-!
Height four, boards 80 through 91. Keep a centered block of size 49
or 50 so every gap in the block is at most 49. On either side the
outer rectangle has at least 16 cells along its boundary. A single
fixed contact pair in the block forces another 25 missing cells after
accounting for displacement of the common pivot.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerWindow
open Finset WorstPoint
open scoped Classical
noncomputable section

variable {F : Family} {W : Block} {n : ℕ} {p c x y z : ℤ}

def radius (n : ℕ) := (n-49)/2

def core (n : ℕ) : Block := Icc ((radius n : ℤ) + 1) ((n:ℤ)-radius n)

def band (F : Family) (n : ℕ) := (ordinary F).filter (fun S => core n ⊆ S)

def lost (F : Family) (n : ℕ) := n - ((band F n).biUnion id).card

private def price (n : ℕ) := TripleEnd.stepCost (n-1) 1 + 3

private def rectCells (n : ℕ) (p : ℤ) : Pool := Icc 1 p ×ˢ Icc p (n:ℤ)

private def taken (F : Family) : Pool := (ordinary F).image (fun S => (lo S,hi S))

private def gapsAt (F : Family) (n : ℕ) (p : ℤ) : Pool := rectCells n p \ taken F

private def outerGap (F : Family) (n : ℕ) : Pool :=
  (Icc 1 ((radius n : ℤ) + 1) ×ˢ Icc ((n:ℤ)-radius n) (n:ℤ)) \ taken F

/- The full rectangle has l and r choices of endpoints. When its area
is within 140 of the price, the pivot is strictly inside the core.
The last two inequalities absorb the shift of the pivot from the middle. -/
private def check (n l : ℕ) : Bool :=
  let r := n+1-l
  decide (l*r ≤ price n ∧ (price n < l*r+140 →
    (radius n + 1) < l ∧ (radius n + 1) < r ∧
    l*r + 25 ≤ price n + min (l-radius n) (r-radius n) ∧
    l*r + 140 ≤ price n + (l-radius n)*(r-radius n)))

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
private theorem boards : run (fun n => run (check n) 1 n) 80 12 = true := by
  decide +kernel

private theorem anchor (w : Witness F n c W) (hn : 80 ≤ n) :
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
  left : (radius n : ℤ) + 1 < p
  right : p < (n:ℤ)-radius n
  basic : (rectCells n p).card ≤ price n
  strip : (rectCells n p).card + 25 ≤ price n +
    min (Icc ((radius n : ℤ) + 1) p).card (Icc p ((n:ℤ)-radius n)).card
  whole : (rectCells n p).card + 140 ≤ price n +
    (Icc ((radius n : ℤ) + 1) p).card * (Icc p ((n:ℤ)-radius n)).card

private theorem central (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 91)
    (busy : price n < (ordinary F).card + 140) : ∃ p, Central F n p := by
  obtain ⟨p,hp,a⟩ := anchor w hn
  obtain ⟨hl,hr⟩ := mem_board.mp hp
  have row := run_ok boards hn (by omega : n < 80+12)
  have cell := run_ok row (by omega : 1 ≤ p.toNat) (by omega)
  have area : (rectCells n p).card = p.toNat * (n+1-p.toNat) := by
    rw [rectCells,card_product,Int.card_Icc,Int.card_Icc]
    congr 1 <;> omega
  have large := account a
  rw [area] at large
  have hcheck := of_decide_eq_true (show decide (p.toNat*(n+1-p.toNat) ≤ price n ∧
      (price n < p.toNat*(n+1-p.toNat)+140 →
        (radius n + 1) < p.toNat ∧ (radius n + 1) < n+1-p.toNat ∧
        p.toNat*(n+1-p.toNat)+25 ≤ price n + min (p.toNat-radius n) (n+1-p.toNat-radius n) ∧
        p.toNat*(n+1-p.toNat)+140 ≤ price n + (p.toNat-radius n)*(n+1-p.toNat-radius n))) = true
    from cell)
  obtain ⟨basic,cond⟩ := hcheck
  obtain ⟨l,r,strip,whole⟩ := cond (by omega)
  have hleft : (Icc ((radius n : ℤ) + 1) p).card = p.toNat-radius n := by rw [Int.card_Icc]; omega
  have hright : (Icc p ((n:ℤ)-radius n)).card = n+1-p.toNat-radius n := by rw [Int.card_Icc]; omega
  refine ⟨p,a,by omega,by omega,?_,?_,?_⟩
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

private theorem outer_price (h : Central F n p) (hn : 80 ≤ n) :
    min 140 (8 * lost F n) ≤ (outerGap F n).card := by
  let J := Holes.region (band F n)
  let L : Block := Icc 1 ((radius n : ℤ) + 1)
  let R : Block := Icc ((n:ℤ)-radius n) (n:ℤ)
  have both (e : Pair) (he : e ∈ taken F) (hl : e.1 ∈ L) (hr : e.2 ∈ R) :
      e.1 ∈ J ∧ e.2 ∈ J := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    have h1 : lo S ≤ (radius n : ℤ) + 1 := (mem_Icc.mp hl).2
    have h2 : (n:ℤ)-radius n ≤ hi S := (mem_Icc.mp hr).1
    have hb : S ∈ band F n := by
      refine mem_filter.mpr ⟨hs,?_⟩
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_Icc.mp hz
      rw [(h.atlas.line hs).interval]
      exact mem_Icc.mpr ⟨h1.trans hz1,hz2.trans h2⟩
    exact ⟨Holes.mem_region.mpr ⟨S,hb,lo_mem (h.atlas.line hs).ne⟩,
      Holes.mem_region.mpr ⟨S,hb,hi_mem (h.atlas.line hs).ne⟩⟩
  have left : (L \ J) ×ˢ R ⊆ outerGap F n := by
    intro e he
    obtain ⟨hl,hr⟩ := mem_product.mp he
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hl
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hl,hr⟩,fun hm => hn (both e hm hl hr).1⟩
  have right : L ×ˢ (R \ J) ⊆ outerGap F n := by
    intro e he
    obtain ⟨hl,hr⟩ := mem_product.mp he
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hl,hr⟩,fun hm => hn (both e hm hl hr).2⟩
  have cL : 16 ≤ L.card := by unfold L radius; rw [Int.card_Icc]; omega
  have cR : 16 ≤ R.card := by unfold R radius; rw [Int.card_Icc]; omega
  have hl := card_le_card left
  have hr := card_le_card right
  rw [card_product] at hl hr
  have leftCost := (Nat.mul_le_mul_left (L \ J).card cR).trans hl
  have rightCost := (Nat.mul_le_mul_right (R \ J).card cL).trans hr
  by_cases ne : (band F n).Nonempty
  case neg =>
    have he : J = ∅ := by simp [J,Holes.region,not_nonempty_iff_eq_empty.mp ne]
    rw [he,sdiff_empty] at leftCost
    omega
  obtain ⟨S,hs⟩ := ne
  have sub : core n ⊆ J := fun _ hz =>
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
    by_cases lc : z ≤ (radius n : ℤ) + 1
    · exact .inl (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨h1,lc⟩,hj⟩)
    have rc : (n:ℤ)-radius n ≤ z := by
      by_contra hn
      exact hj (sub (mem_Icc.mpr ⟨by omega,by omega⟩))
    exact .inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨rc,h2⟩,hj⟩)
  omega

private theorem core_of (a : Holes.Atlas n (ordinary F) p) {S : Block}
    (hs : S ∈ ordinary F) (hl : (radius n : ℤ) + 1 ≤ lo S) (hr : hi S ≤ (n:ℤ)-radius n) :
    S ⊆ core n := by
  rw [(a.line hs).interval]
  exact fun _ hz => mem_Icc.mpr
    ⟨hl.trans (mem_Icc.mp hz).1,(mem_Icc.mp hz).2.trans hr⟩

private theorem strip_price (h : Central F n p) (hn : z ≠ p)
    (fixed : ∀ S ∈ ordinary F, S ⊆ core n → z ∈ S) :
    (outerGap F n).card + min (Icc ((radius n : ℤ) + 1) p).card (Icc p ((n:ℤ)-radius n)).card ≤
      (gapsAt F n p).card := by
  let E : Pool := if z < p then ({p} : Block) ×ˢ Icc p ((n:ℤ)-radius n)
    else Icc ((radius n : ℤ) + 1) p ×ˢ ({p} : Block)
  have l := h.left
  have r := h.right
  have prop (e : Pair) (he : e ∈ E) :
      (radius n : ℤ) + 1 ≤ e.1 ∧ e.1 ≤ p ∧ p ≤ e.2 ∧ e.2 ≤ (n:ℤ)-radius n ∧
      (e.1 = p ∨ e.2 = p) ∧ ¬ (e.1 ≤ z ∧ z ≤ e.2) := by
    unfold E at he
    split at he
    · simp only [mem_product,mem_singleton,mem_Icc] at he
      omega
    simp only [mem_product,mem_singleton,mem_Icc] at he
    omega
  have size : min (Icc ((radius n : ℤ) + 1) p).card (Icc p ((n:ℤ)-radius n)).card ≤ E.card := by
    unfold E
    split
    · rw [card_product,card_singleton,one_mul]
      exact min_le_right ..
    rw [card_product,card_singleton,mul_one]
    exact min_le_left ..
  have sub : E ⊆ gapsAt F n p := by
    intro e he
    obtain ⟨h1,h2,h3,h4,_,out⟩ := prop e he
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,h2⟩,
      mem_Icc.mpr ⟨h3,by omega⟩⟩,?_⟩
    intro ht
    obtain ⟨S,hs,heq⟩ := mem_image.mp ht
    subst e
    have hz := fixed S hs (core_of h.atlas hs h1 h4)
    exact out ⟨lo_le hz,le_hi hz⟩
  have apart : Disjoint (outerGap F n) E := by
    refine disjoint_left.mpr ?_
    intro e he hm
    have hp := prop e hm
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_sdiff.mp he).1
    have h1 := (mem_Icc.mp hl).2
    have h2 := (mem_Icc.mp hr).1
    omega
  have cost := card_le_card (union_subset (outer_sub h) sub)
  rw [card_union_of_disjoint apart] at cost
  omega

theorem many (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 91) :
    (ordinary F).card + min 140 (8 * lost F n) ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 140
  · obtain ⟨p,h⟩ := central w hn hu busy
    have hc := (outer_price h hn).trans (card_le_card (outer_sub h))
    have he := account h.atlas
    have hb := h.basic
    omega
  omega

theorem one (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 91)
    (ne : x ≠ y) (fixed : ∀ S ∈ ordinary F, S ⊆ core n → x ∈ S ∧ y ∈ S) :
    (ordinary F).card + min 140 (8 * lost F n + 25) ≤
      TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_cases busy : price n < (ordinary F).card + 140
  · obtain ⟨p,h⟩ := central w hn hu busy
    have pick : ∃ z : ℤ, z ≠ p ∧ ∀ S ∈ ordinary F, S ⊆ core n → z ∈ S := by
      by_cases he : x = p
      · exact ⟨y,by omega,fun S hs hi => (fixed S hs hi).2⟩
      exact ⟨x,he,fun S hs hi => (fixed S hs hi).1⟩
    obtain ⟨z,hz,allz⟩ := pick
    have hc := strip_price h hz allz
    have ho := outer_price h hn
    have he := account h.atlas
    have hs := h.strip
    omega
  omega

theorem none (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 91)
    (miss : ∀ S ∈ ordinary F, ¬ S ⊆ core n) :
    (ordinary F).card + 140 ≤ TripleEnd.stepCost (n-1) 1 + 3 := by
  change _ ≤ price n
  by_contra bad
  obtain ⟨p,h⟩ := central w hn hu (by omega)
  have sub : Icc ((radius n : ℤ) + 1) p ×ˢ Icc p ((n:ℤ)-radius n) ⊆ gapsAt F n p := by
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

end
end Conjectures.Erdos272.Middle.ADLowerWindow
