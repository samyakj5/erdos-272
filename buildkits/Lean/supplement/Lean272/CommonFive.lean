module

public import Conjectures.Erdos272.ReduceSecond

/-!
The common-five restriction in dense8.tex.
The preliminary comparison is applicable on the complement of the
exceptional class. The geometric comparisons themselves are separate.
The structural argument uses only the largest minimum h = 8.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CommonFive

open Finset WorstPoint
open scoped Classical

variable {n : ℕ} {F : Family} {c x : ℤ} {B P S T : Block}

/-- Exactly the boards selected for the separate common-five comparison. -/
def selected (n : ℕ) : Prop :=
  (66 ≤ n ∧ n ≤ 103) ∨ n = 105 ∨ n = 106 ∨ n = 109

def short (F : Family) : Family := F.filter fun X => X.card < 8

def six (F : Family) : Family := F.filter fun X => X.card = 6

/-- A partial hit must be by an actual member of size at most eight. -/
def Partial (F : Family) (P : Block) : Prop :=
  ∃ X ∈ F, X.card ≤ 8 ∧ (P ∩ X).Nonempty ∧ ¬ P ⊆ X

/-- The defining second member can be a six-member too. -/
def Defines (F : Family) (S T : Block) : Prop :=
  S ∈ six F ∧ T ∈ short F ∧ (S ∩ T).card = 5

def Exceptional (F : Family) : Prop :=
  8 < (short F).card ∧
  (∀ X ∈ short F, X.card = 6 ∨ X.card = 7) ∧
  ∃ S T, Defines F S T ∧ ¬ Partial F (S ∩ T)

/-- The three alternatives that remain available to the preliminary list. -/
def Preliminary (F : Family) : Prop :=
  (short F).card ≤ 8 ∨ (∃ X ∈ F, X.card ≤ 5) ∨
    ∀ S T, Defines F S T → Partial F (S ∩ T)

theorem preliminary_iff : Preliminary F ↔ ¬ Exceptional F := by
  constructor
  · intro h he
    obtain ⟨hm, hs, S, T, hdef, hn⟩ := he
    rcases h with h | ⟨X, hx, hle⟩ | h
    · exact hm.not_ge h
    · have := hs X (mem_filter.mpr ⟨hx, by omega⟩)
      omega
    · exact hn (h S T hdef)
  · intro h
    by_cases hm : (short F).card ≤ 8
    · exact .inl hm
    by_cases small : ∃ X ∈ F, X.card ≤ 5
    · exact .inr (.inl small)
    refine .inr (.inr ?_)
    intro S T hd
    by_contra hp
    refine h ⟨by omega, ?_, S, T, hd, hp⟩
    intro X hX
    obtain ⟨hx, hc⟩ := mem_filter.mp hX
    have hn : ¬ X.card ≤ 5 := fun hle => small ⟨X, hx, hle⟩
    omega

/-- The two possible new terms in a one-point progression extension. -/
noncomputable def tips (P : Block) : Block :=
  {lo P - (step P : ℤ), hi P + (step P : ℤ)}

private theorem same_step (hp : AP P) (hc : P.card = 5) (hs : AP S)
    (sub : P ⊆ S) (sz : S.card = 6 ∨ S.card = 7) : step S = step P := by
  have hspan := hp.line.width
  norm_num [hc] at hspan
  have hwide : hi P - lo P ≤ 6 * (step S : ℤ) := by
    have h := hs.line.width_ge (sub (lo_mem hp.ne)) (sub (hi_mem hp.ne))
    have hpos := hs.line.pos
    rcases sz with he | he <;> norm_num [he] at h <;> omega
  have hd : (step S : ℤ) ∣ (step P : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hs.line.dvd_of_subset hp.line sub (by omega))
  have hpos := hp.line.pos
  have hle := Int.le_of_dvd (by omega : 0 < (step P : ℤ)) hd
  by_contra hne
  have hdiv := Int.le_of_dvd (by omega : 0 < (step P : ℤ) - step S)
    (dvd_sub hd (dvd_refl _))
  omega

theorem one_extension (hp : AP P) (hc : P.card = 5)
    (hout : x ∉ P) (hs : AP (insert x P)) : x ∈ tips P := by
  have sub : P ⊆ insert x P := subset_insert ..
  have sz : (insert x P).card = 6 := by rw [card_insert_of_notMem hout, hc]
  have he := same_step hp hc hs sub (.inl sz)
  have hl : Line (insert x P) (step P) := he ▸ hs.line
  have hx : x ∈ insert x P := mem_insert_self ..
  have hpos := hp.line.pos
  by_cases h : x < lo P
  · have ht := hl.prev hx (sub (lo_mem hp.ne)) h
    rcases mem_insert.mp ht with h' | h'
    · exact mem_insert.mpr (.inl h'.symm)
    · have := lo_le h'
      omega
  by_cases g : hi P < x
  · have ht := hl.next (sub (hi_mem hp.ne)) hx g
    rcases mem_insert.mp ht with h' | h'
    · exact mem_insert.mpr (.inr (mem_singleton.mpr h'.symm))
    · have := le_hi h'
      omega
  exact False.elim (hout ((hp.line.mem_iff (lo_mem hp.ne)).mpr
    ⟨by omega, by omega, hl.divides (sub (lo_mem hp.ne)) hx⟩))

/-- Two different short sets through all five points can share only a tip
outside the five-set. This is a consequence of the AP intersection axiom. -/
theorem repeated_tip (good : Good F) (hp : AP P) (hc : P.card = 5)
    (hS : S ∈ short F) (hT : T ∈ short F) (ne : S ≠ T)
    (ps : P ⊆ S) (pt : P ⊆ T) (xs : x ∈ S) (xt : x ∈ T)
    (hx : x ∉ P) : x ∈ tips P := by
  obtain ⟨hs, sl⟩ := mem_filter.mp hS
  obtain ⟨ht, tl⟩ := mem_filter.mp hT
  have hle : (S ∩ T).card ≤ 6 := by
    by_contra h
    have he : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hg : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ne (he.symm.trans hg)
  have sub : insert x P ⊆ S ∩ T :=
    insert_subset (mem_inter.mpr ⟨xs,xt⟩) (subset_inter ps pt)
  have eq : insert x P = S ∩ T := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem hx, hc]
    exact hle)
  apply one_extension hp hc hx
  rw [eq]
  exact good hs ht ne

/-- Encode singleton differences by their one point. An edge uses a
non-tip if possible. Only the edge consisting of the two tips needs
the additional symbol, here represented by the first point of P. -/
private def Tag (P S : Block) (x : ℤ) : Prop :=
  (x ∉ P ∧ x ∈ S ∧ (S.card = 6 ∨ x ∉ tips P)) ∨
  (x = lo P ∧ S = P ∪ tips P)

private theorem tag_exists (inside : Inside n F) (hc : P.card = 5)
    (hs : S ∈ short F) (sz : S.card = 6 ∨ S.card = 7) :
    ∃ x ∈ insert (lo P) (board n \ P), Tag P S x := by
  by_cases h : ∃ x ∈ S, x ∉ P ∧ (S.card = 6 ∨ x ∉ tips P)
  · obtain ⟨y, hy, hne, hcase⟩ := h
    exact ⟨y, mem_insert.mpr (.inr (mem_sdiff.mpr
      ⟨inside (mem_filter.mp hs).1 hy, hne⟩)), .inl ⟨hne, hy, hcase⟩⟩
  have h7 : S.card = 7 := by
    rcases sz with h6 | h7
    · have sub : S ⊆ P := by
        intro y hy
        by_contra hn
        exact h ⟨y, hy, hn, .inl h6⟩
      have := card_le_card sub
      omega
    · exact h7
  have sub : S ⊆ P ∪ tips P := by
    intro y hy
    apply mem_union.mpr
    by_cases hyp : y ∈ P
    · exact .inl hyp
    right
    by_contra hn
    exact h ⟨y, hy, hyp, .inr hn⟩
  have htip : (tips P).card ≤ 2 := by
    unfold tips
    exact (card_insert_le (lo P - (step P : ℤ))
      ({hi P + (step P : ℤ)} : Block)).trans (by simp)
  have hu := card_union_le P (tips P)
  exact ⟨lo P, mem_insert_self .., .inr ⟨rfl, eq_of_subset_of_card_le sub (by omega)⟩⟩

/-- The board-size part of the exceptional short reserve. -/
theorem short_cap (good : Good F) (inside : Inside n F)
    (hp : AP P) (hc : P.card = 5) (hb : P ⊆ board n)
    (sizes : ∀ X ∈ short F, X.card = 6 ∨ X.card = 7)
    (common : ∀ X ∈ short F, P ⊆ X) : (short F).card ≤ n - 4 := by
  have bound : (short F).card ≤ (insert (lo P) (board n \ P)).card := by
    apply count_cert (Tag P)
    · intro S hs
      exact tag_exists inside hc hs (sizes S hs)
    intro S hs T ht y _ h1 h2
    have pl := lo_mem hp.ne
    rcases h1 with ⟨hny, ys, cs⟩ | ⟨rfl, es⟩ <;>
      rcases h2 with ⟨hny', yt, ct⟩ | ⟨ey, et⟩
    · by_contra hne
      have htip := repeated_tip good hp hc hs ht hne (common S hs) (common T ht) ys yt hny
      have h6 := cs.resolve_right (fun h => h htip)
      have h6' := ct.resolve_right (fun h => h htip)
      have eqS : insert y P = S := eq_of_subset_of_card_le
        (insert_subset ys (common S hs)) (by rw [card_insert_of_notMem hny, hc, h6])
      have eqT : insert y P = T := eq_of_subset_of_card_le
        (insert_subset yt (common T ht)) (by rw [card_insert_of_notMem hny, hc, h6'])
      exact hne (eqS.symm.trans eqT)
    · exact False.elim (hny (ey.symm ▸ pl))
    · exact False.elim (hny' pl)
    · exact es.trans et.symm
  have ht := card_insert_le (lo P) (board n \ P)
  have hn := card_le_card hb
  rw [card_sdiff_of_subset hb, card_board, hc] at ht
  rw [card_board, hc] at hn
  omega

/-- Every eight-member avoiding the five-set must hit the outside label
of every six-member. The labels give an injection into that avoider. -/
theorem six_cap (good : Good F) (hc : P.card = 5)
    (common : ∀ X ∈ short F, P ⊆ X)
    (hb : B ∈ F) (hb8 : B.card = 8) (miss : ∀ x ∈ B, x ∉ P) :
    (six F).card ≤ 8 := by
  rw [← hb8]
  apply count_cert (fun S x => S = insert x P)
  · intro S hs
    obtain ⟨hsf, hs6⟩ := mem_filter.mp hs
    obtain ⟨y, hy, hyb⟩ := good.hits hsf hb (card_pos.mp (by omega))
    have sub := common S (mem_filter.mpr ⟨hsf, by omega⟩)
    refine ⟨y, hyb, (eq_of_subset_of_card_le (insert_subset hy sub) ?_).symm⟩
    rw [card_insert_of_notMem (miss y hyb), hc, hs6]
  intro S _ T _ y _ hs ht
  exact hs.trans ht.symm

/-- The common-five facts needed before applying either geometric cap. -/
structure Profile (F : Family) (n : ℕ) (c : ℤ) (B P : Block) : Prop where
  five : P.card = 5
  core : AP P
  point : c ∈ P
  allShort : ∀ X ∈ short F, P ⊆ X
  noPartial : ∀ X ∈ F, X.card ≤ 8 → P ⊆ X ∨ ∀ y ∈ X, y ∉ P
  avoider : B ∈ F ∧ B.card = 8 ∧ ∀ y ∈ B, y ∉ P
  outside : ∀ X ∈ F, X.card ≤ 8 → ¬ P ⊆ X →
    X.card = 8 ∧ ∀ E ∈ short F, ∃ y ∈ X, y ∈ E \ P
  sixBound : (six F).card ≤ 8
  reserve : (short F).card ≤ n - 4

theorem profile (w : Witness F n c B) (hb : B.card = 8)
    (sizes : ∀ X ∈ short F, X.card = 6 ∨ X.card = 7)
    (hd : Defines F S T) (hn : ¬ Partial F (S ∩ T)) :
    Profile F n c B (S ∩ T) := by
  obtain ⟨hs, ht, hc⟩ := hd
  obtain ⟨hsf, hs6⟩ := mem_filter.mp hs
  have hss : S ∈ short F := mem_filter.mpr ⟨hsf, by omega⟩
  have point : ∀ X ∈ short F, c ∈ X := by
    intro X hX
    obtain ⟨hx, hlt⟩ := mem_filter.mp hX
    by_contra hmiss
    have := w.lower X (mem_avoids.mpr ⟨hx, hmiss⟩)
    omega
  have cp : c ∈ S ∩ T := mem_inter.mpr ⟨point S hss, point T ht⟩
  have ne : S ≠ T := by
    intro h
    rw [← h, inter_self] at hc
    omega
  have ap := w.good hsf (mem_filter.mp ht).1 ne
  have split : ∀ X ∈ F, X.card ≤ 8 → S ∩ T ⊆ X ∨ ∀ y ∈ X, y ∉ S ∩ T := by
    intro X hx hle
    by_cases hh : S ∩ T ⊆ X
    · exact .inl hh
    exact .inr (fun y hy hpy => hn ⟨X, hx, hle, ⟨y, mem_inter.mpr ⟨hpy, hy⟩⟩, hh⟩)
  have common : ∀ X ∈ short F, S ∩ T ⊆ X := by
    intro X hX
    have hh := mem_filter.mp hX
    exact (split X hh.1 hh.2.le).resolve_right (fun h => h c (point X hX) cp)
  obtain ⟨hbf, missing⟩ := mem_avoids.mp w.misses
  have dis := (split B hbf hb.le).resolve_left (fun h => missing (h cp))
  refine ⟨hc, ap, cp, common, split, ⟨hbf, hb, dis⟩, ?_,
    six_cap w.good hc common hbf hb dis,
    short_cap w.good w.inside ap hc (inter_subset_left.trans (w.inside hsf)) sizes common⟩
  intro X hx hle hmiss
  have disX := (split X hx hle).resolve_left hmiss
  have low : 8 ≤ X.card := by
    by_contra h
    exact hmiss (common X (mem_filter.mpr ⟨hx, by omega⟩))
  refine ⟨le_antisymm hle low, ?_⟩
  intro E he
  obtain ⟨y, hy, he'⟩ := w.good.hits hx (mem_filter.mp he).1 (w.good.ne w.many hx)
  exact ⟨y, hy, mem_sdiff.mpr ⟨he', disX y hy⟩⟩

/-- The split is made at the family level before any restriction of the box.
It holds on every board, including all 41 selected boards. -/
theorem split_before_descent (w : Witness F n c B) (hb : B.card = 8) :
    Preliminary F ∨
      (Exceptional F ∧ ∃ S T, Defines F S T ∧ Profile F n c B (S ∩ T)) := by
  by_cases he : Exceptional F
  · refine .inr ⟨he, ?_⟩
    obtain ⟨_, sizes, S, T, hd, hn⟩ := he
    exact ⟨S, T, hd, profile w hb sizes hd hn⟩
  · exact .inl (preliminary_iff.mpr he)

/-- The geometric bound is needed only for the seven-members and only
when there are more than eight of them. -/
theorem Profile.short_reserve (h : Profile F n c B P)
    (sizes : ∀ X ∈ short F, X.card = 6 ∨ X.card = 7) (s₇ : ℕ)
    (geom : 8 < (F.filter fun X => X.card = 7).card →
      (F.filter fun X => X.card = 7).card ≤ s₇) :
    (short F).card ≤ min (n - 4) (8 + max 8 s₇) := by
  have parts : (short F).card ≤ (six F).card + (F.filter fun X => X.card = 7).card := by
    apply count_union
    intro X hx
    have hxf := (mem_filter.mp hx).1
    rcases sizes X hx with hs | hs
    · exact .inl (mem_filter.mpr ⟨hxf, hs⟩)
    · exact .inr (mem_filter.mpr ⟨hxf, hs⟩)
  have h7 : (F.filter fun X => X.card = 7).card ≤ max 8 s₇ := by
    rcases le_or_gt (F.filter fun X => X.card = 7).card 8 with h8 | h8
    · exact h8.trans (le_max_left ..)
    exact (geom h8).trans (le_max_right ..)
  exact le_min h.reserve (parts.trans (Nat.add_le_add h.sixBound h7))

/-- A regular short row starts at offset 0 or 1 for length six,
or at offset 0, 1 or 2 for length seven. -/
private def Start (P S : Block) (i : ℤ) : Prop :=
  (S.card = 6 ∧ i ≤ 1 ∧ lo P - lo S = (step P : ℤ) * i) ∨
  (S.card = 7 ∧ 2 ≤ i ∧ lo P - lo S = (step P : ℤ) * (i - 2))

private theorem has_start (hp : AP P) (hc : P.card = 5)
    (sub : P ⊆ S) (hl : Line S (step P)) (sz : S.card = 6 ∨ S.card = 7) :
    ∃ i ∈ Icc (0 : ℤ) 4, Start P S i := by
  have hspan := hp.line.width
  norm_num [hc] at hspan
  have hw := hl.width
  have ha := lo_le (sub (lo_mem hp.ne))
  have hb := le_hi (sub (hi_mem hp.ne))
  have hd : 0 < (step P : ℤ) := by
    have := hp.line.pos
    omega
  obtain ⟨m, hm⟩ := hl.divides (lo_mem hl.ne) (sub (lo_mem hp.ne))
  have m0 : 0 ≤ m := nonneg_of_mul_nonneg_right
    (by omega : 0 ≤ (step P : ℤ) * m) hd
  rcases sz with h | h
  · norm_num [h] at hw
    have m1 : m ≤ 1 := (mul_le_mul_iff_right₀ hd).mp (by omega)
    exact ⟨m, mem_Icc.mpr ⟨m0, by omega⟩, .inl ⟨h, m1, hm⟩⟩
  · norm_num [h] at hw
    have m2 : m ≤ 2 := (mul_le_mul_iff_right₀ hd).mp (by omega)
    exact ⟨m + 2, mem_Icc.mpr ⟨by omega, by omega⟩,
      .inr ⟨h, by omega, by rw [show m + 2 - 2 = m by omega]; exact hm⟩⟩

theorem Profile.regular_cap (h : Profile F n c B P)
    (sizes : ∀ X ∈ short F, X.card = 6 ∨ X.card = 7) :
    (regular (short F)).card ≤ 5 := by
  have grid (X : Block) (hx : X ∈ regular (short F)) : Line X (step P) := by
    obtain ⟨hs, ha, _⟩ := mem_regular.mp hx
    have e := same_step h.core h.five ha (h.allShort X hs) (sizes X hs)
    exact e ▸ ha.line
  have cap : (regular (short F)).card ≤ (Icc (0 : ℤ) 4).card := by
    apply count_cert (Start P)
    · intro X hx
      have hs := (mem_regular.mp hx).1
      exact has_start h.core h.five (h.allShort X hs) (grid X hx) (sizes X hs)
    intro X hx Y hy i _ sx sy
    have gx := grid X hx
    have gy := grid Y hy
    have hl : X.card = Y.card ∧ lo X = lo Y := by
      rcases sx with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        rcases sy with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    apply gx.ext gy hl.2
    have wx := gx.width
    have wy := gy.width
    rw [hl.1] at wx
    omega
  simpa [Int.card_Icc] using cap

theorem Profile.crooked_lower (h : Profile F n c B P)
    (sizes : ∀ X ∈ short F, X.card = 6 ∨ X.card = 7) :
    (short F).card - 5 ≤ (crooked (short F)).card := by
  have parts : (short F).card ≤ (regular (short F)).card + (crooked (short F)).card := by
    apply count_union
    intro X hx
    by_cases hap : AP X
    · have := sizes X hx
      exact .inl (mem_regular.mpr ⟨hx, hap, by omega⟩)
    · exact .inr (mem_crooked.mpr ⟨hx, hap⟩)
  have := h.regular_cap sizes
  omega

end Conjectures.Erdos272.Middle.CommonFive
