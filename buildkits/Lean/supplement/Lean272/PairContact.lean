module

public import Conjectures.Erdos272.ReduceSecond

/-! Point prices and the common-avoider contact inequality in the middle range. -/

@[expose] public section
namespace Conjectures.Erdos272.Middle.PairContact
open Finset
open ShortBound Holes
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false

/-- Cyclic shifts suffice for the averaging in (lg:contact-points). -/
def rotate (h a j : ℕ) : ℕ := if a + j < h then a + j else a + j - h

theorem rotate_sum (h a w : ℕ) (ha : a < h) :
    (∑ j ∈ range h, (w - rotate h a j)) = ∑ j ∈ range h, (w - j) := by
  apply sum_bij (fun j _ => rotate h a j)
  · intro j hj
    rw [mem_range] at hj ⊢
    unfold rotate
    split <;> omega
  · intro j hj k hk he
    rw [mem_range] at hj hk
    unfold rotate at he
    split at he <;> split at he <;> omega
  · intro j hj
    rw [mem_range] at hj
    by_cases hle : a ≤ j
    · refine ⟨j - a, mem_range.mpr (by omega), ?_⟩
      unfold rotate
      split <;> omega
    · refine ⟨j + h - a, mem_range.mpr (by omega), ?_⟩
      unfold rotate
      split <;> omega
  · intro _ _
    rfl

theorem doubled_saving (h w : ℕ) :
    2 * (∑ j ∈ range h, (w - j)) = min h w * (2*w - min h w + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    by_cases hw : h < w
    · rw [min_eq_left (le_of_lt hw), min_eq_left (show h+1 ≤ w by omega)]
      have hs : 2*w - (h+1) + 1 = 2*w - h := by omega
      rw [hs, Nat.succ_mul h (2*w-h), Nat.mul_add h (2*w-h) 1, Nat.mul_one]
      omega
    · rw [min_eq_right (show w ≤ h by omega), min_eq_right (show w ≤ h+1 by omega),
        Nat.sub_eq_zero_of_le (show w ≤ h by omega), Nat.mul_zero, Nat.add_zero]

def price (h s w : ℕ) : ℕ := s * (min h w * (2*w - min h w + 1)) / (2*h)

/-- The hypothesis is the saving for each cyclic ordering of one enumeration.
It suffices even to supply a rank at each point and the corresponding row bounds. -/
theorem contact_points (B : Block) (s C : ℕ) (W rank : ℤ → ℕ) (hb : 0 < B.card)
    (ha : ∀ x ∈ B, rank x < B.card)
    (hsave : ∀ j ∈ range B.card, (∑ x ∈ B, (W x - rotate B.card (rank x) j)) ≤ C) :
    (∑ x ∈ B, price B.card s (W x)) ≤ s*C := by
  have havg : (∑ x ∈ B, ∑ j ∈ range B.card, (W x - j)) ≤ B.card*C := by
    calc
      _ = ∑ x ∈ B, ∑ j ∈ range B.card, (W x - rotate B.card (rank x) j) :=
        sum_congr rfl (fun x hx => (rotate_sum _ _ _ (ha x hx)).symm)
      _ = ∑ j ∈ range B.card, ∑ x ∈ B, (W x - rotate B.card (rank x) j) := sum_comm
      _ ≤ ∑ _j ∈ range B.card, C := sum_le_sum hsave
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*B.card by omega)
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ B, s * (2 * (∑ j ∈ range B.card, (W x - j))) := by
      apply sum_le_sum
      intro x _
      rw [doubled_saving]
      exact Nat.div_mul_le_self _ _
    _ = s * (2 * (∑ x ∈ B, ∑ j ∈ range B.card, (W x - j))) := by
      rw [← mul_sum, ← mul_sum]
    _ ≤ s * (2 * (B.card*C)) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left _ havg)
    _ = s*C*(2*B.card) := by ac_rfl

/-- A threshold certificate for the global minimum, allowing ties and negative prices. -/
theorem cheapest (A B : Block) (f : ℤ → ℤ) (t : ℤ) (hc : A.card = B.card)
    (hA : ∀ x ∈ A, f x ≤ t) (hB : ∀ x ∈ B, x ∉ A → t ≤ f x) :
    (∑ x ∈ A, f x) ≤ ∑ x ∈ B, f x := by
  have sa : A ∩ B ⊆ A := inter_subset_left
  have sb : A ∩ B ⊆ B := inter_subset_right
  have hs : (A \ (A ∩ B)).card = (B \ (A ∩ B)).card := by
    rw [card_sdiff_of_subset sa, card_sdiff_of_subset sb, hc]
  have ha : (∑ x ∈ A \ (A ∩ B), f x) ≤ ∑ _x ∈ A \ (A ∩ B), t :=
    sum_le_sum fun x hx => hA x (mem_sdiff.mp hx).1
  have hb : (∑ _x ∈ B \ (A ∩ B), t) ≤ ∑ x ∈ B \ (A ∩ B), f x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
    exact hB x hx fun h => hnot (mem_inter.mpr ⟨h, hx⟩)
  rw [sum_const, hs] at ha
  rw [sum_const] at hb
  rw [← sum_sdiff sa, ← sum_sdiff sb]
  omega

/-- Short regular members on the indicated step. -/
def shorts (F : Family) (h d : ℕ) : Family :=
  (byStep (regular F) d).filter fun S => S.card < h

/-- Grid coordinates of eligible contacts, measured from the centre. -/
def eligible (B : Block) (c : ℤ) (d : ℕ) : Block :=
  (Icc (2 - (B.card : ℤ)) ((B.card : ℤ) - 2)).filter fun t => pix c d t ∈ B

theorem short_line {F : Family} {n d : ℕ} {B S : Block} {c : ℤ}
    (wit : WorstPoint.Witness F n c B) (hs : S ∈ shorts F B.card d) :
    S ∈ F ∧ Line S d ∧ c ∈ S ∧ S.card < B.card := by
  obtain ⟨hs, ht⟩ := mem_filter.mp hs
  have hf : S ∈ F := step_sub (F := F) Subset.rfl d hs
  refine ⟨hf, byStep_line (F := F) Subset.rfl hs, ?_, ht⟩
  by_contra hm
  exact (not_le.mpr ht) (wit.lower S (mem_avoids.mpr ⟨hf, hm⟩))

/-- Pick at most one maximum, with the empty case handled uniformly. -/
private theorem extreme (U : Block) (f : ℤ → ℤ) :
    ∃ A : Block, A ⊆ U ∧ A.card ≤ 1 ∧ ∀ y ∈ U, ∃ x ∈ A, f y ≤ f x := by
  by_cases hu : U.Nonempty
  · obtain ⟨x, hx, hmax⟩ := exists_max_image U f hu
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simp,
      fun y hy => ⟨x, mem_singleton_self x, hmax y hy⟩⟩
  · exact ⟨∅, empty_subset _, by simp, fun y hy => False.elim (hu ⟨y, hy⟩)⟩

/-- One common set of at most two contacts hits every short member on a step.
The final certificate gives at most one grid coordinate on each side, within
h-2 positions. No short member requires no contacts. -/
theorem choose_contacts {F : Family} {n : ℕ} {B : Block} {c : ℤ}
    (wit : WorstPoint.Witness F n c B) (d : ℕ) :
    ∃ Z : Block, Z ⊆ B ∧ Z.card ≤ 2 ∧
      (¬ (shorts F B.card d).Nonempty → Z = ∅) ∧
      (∀ S ∈ shorts F B.card d, ∃ x ∈ Z, x ∈ S) ∧
      ∃ L R : Block, L.card ≤ 1 ∧ R.card ≤ 1 ∧
        L ⊆ (eligible B c d).filter (fun t => t < 0) ∧
        R ⊆ (eligible B c d).filter (fun t => 0 < t) ∧ Z = (L ∪ R).image (pix c d) := by
  by_cases he : (shorts F B.card d).Nonempty
  · obtain ⟨L, hl, hlc, hlm⟩ := extreme ((eligible B c d).filter (fun t => t < 0)) id
    obtain ⟨R, hr, hrc, hrm⟩ := extreme ((eligible B c d).filter (fun t => 0 < t)) (fun t => -t)
    refine ⟨(L ∪ R).image (pix c d), ?_, ?_, fun h => False.elim (h he), ?_,
      L, R, hlc, hrc, hl, hr, rfl⟩
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      have hu : t ∈ eligible B c d := by
        rcases mem_union.mp ht with h | h
        · exact (mem_filter.mp (hl h)).1
        · exact (mem_filter.mp (hr h)).1
      exact (mem_filter.mp hu).2
    · apply card_image_le.trans
      exact (card_union_le L R).trans (by omega)
    · intro S hs
      obtain ⟨hf, line, hc, hlen⟩ := short_line wit hs
      obtain ⟨hB, hmiss⟩ := mem_avoids.mp wit.misses
      obtain ⟨y, hy, hy'⟩ := wit.good.hits hB hf (wit.good.ne wit.many hB)
      obtain ⟨t, ht, ht', hty⟩ := line.mem_cell hc hy'
      have hz := line.cell_zero hc
      have hw := line.cell_width hc
      have hu : t ∈ eligible B c d :=
        mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rw [hty]; exact hy⟩
      have hn : t ≠ 0 := by
        intro eq
        rw [eq, pix_zero] at hty
        exact hmiss (hty.symm ▸ hy)
      rcases lt_or_gt_of_ne hn with h | h
      · obtain ⟨u, hu', hle⟩ := hlm t (mem_filter.mpr ⟨hu, h⟩)
        have hu0 : u < 0 := (mem_filter.mp (hl hu')).2
        change t ≤ u at hle
        exact ⟨pix c d u, mem_image_of_mem _ (mem_union.mpr (.inl hu')),
          (line.pix_iff hc).mpr (by omega)⟩
      · obtain ⟨u, hu', hle⟩ := hrm t (mem_filter.mpr ⟨hu, h⟩)
        have hu0 : 0 < u := (mem_filter.mp (hr hu')).2
        change -t ≤ -u at hle
        exact ⟨pix c d u, mem_image_of_mem _ (mem_union.mpr (.inr hu')),
          (line.pix_iff hc).mpr (by omega)⟩
  · exact ⟨∅, empty_subset _, by simp, fun _ => rfl,
      fun S hs => False.elim (he ⟨S, hs⟩), ∅, ∅, by simp, by simp,
      empty_subset _, empty_subset _, by simp⟩

/-- Permitted right extents of length-i intervals. The pivot r can be
set to zero if no additional shared position is being imposed. -/
def extents (c : ℤ) (d i : ℕ) (L R r : ℤ) (Z : Block) : Block :=
  (Icc (max 0 ((i : ℤ) - 1 - L)) (min ((i : ℤ) - 1) R)).filter fun j =>
    r ≤ j ∧ j ≤ (i : ℤ) - 1 + r ∧
    ∃ t : ℤ, j + 1 - (i : ℤ) ≤ t ∧ t ≤ j ∧ pix c d t ∈ Z

/-- The short-row tariff input. Right extents are injective at fixed length,
and the contact and common-pivot restrictions hold simultaneously. -/
theorem short_count {F : Family} {n d : ℕ} {B Z : Block} {c L R r : ℤ}
    (wit : WorstPoint.Witness F n c B) (i : ℕ)
    (hit : ∀ S ∈ shorts F B.card d, ∃ x ∈ Z, x ∈ S)
    (bounds : ∀ S ∈ shorts F B.card d,
      -L ≤ (cell c d S).1 ∧ (cell c d S).2 ≤ R)
    (pivot : ∀ S ∈ shorts F B.card d, pix c d r ∈ S) :
    ((shorts F B.card d).filter fun S => S.card = i).card ≤ (extents c d i L R r Z).card := by
  let U := (shorts F B.card d).filter fun S => S.card = i
  let j := fun S => (cell c d S).2
  have inj : Set.InjOn j (↑U : Set Block) := by
    intro S hs T ht eq
    obtain ⟨hs, hi⟩ := mem_filter.mp (show S ∈ U from hs)
    obtain ⟨ht, hi'⟩ := mem_filter.mp (show T ∈ U from ht)
    obtain ⟨_, ls, cs, _⟩ := short_line wit hs
    obtain ⟨_, lt, ct, _⟩ := short_line wit ht
    have ws := ls.cell_width cs
    have wt := lt.cell_width ct
    change (cell c d S).2 = (cell c d T).2 at eq
    exact ls.cell_inj lt cs ct (Prod.ext (by omega) eq)
  change U.card ≤ _
  rw [← card_image_iff.mpr inj]
  apply card_le_card
  intro y hy
  obtain ⟨S, hs, rfl⟩ := mem_image.mp hy
  obtain ⟨hs, hi⟩ := mem_filter.mp hs
  obtain ⟨_, line, hc, _⟩ := short_line wit hs
  obtain ⟨x, hx, hx'⟩ := hit S hs
  obtain ⟨t, ht, ht', he⟩ := line.mem_cell hc hx'
  have hz := line.cell_zero hc
  have hw := line.cell_width hc
  have hr := (line.pix_iff hc).mp (pivot S hs)
  have hb := bounds S hs
  unfold j
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨max_le ?_ ?_, le_min ?_ ?_⟩, ?_, ?_,
    t, ?_, ?_, ?_⟩
  all_goals first | omega | (rw [he]; exact hx)

/-- The multiplier transfer in Lemma lg:contacts. Here T d stands for s D_d - V_d,
and r d is the actual allowance. These are signed integers. A precomputed lower
estimate for each local minimum is as useful as an exact minimum. -/
theorem transfer (D : Finset ℕ) (B : Block) (Z : ℕ → Block)
    (P : ℤ → ℤ) (pay : ℕ → ℤ → ℤ) (T r lo : ℕ → ℤ) (cost : ℕ → Block → ℤ)
    (candidates : ℕ → Family) (star rebate : ℤ)
    (sub : ∀ d ∈ D, Z d ⊆ B)
    (actual : ∀ d ∈ D, Z d ∈ candidates d)
    (nonneg : ∀ d ∈ D, ∀ x ∈ B, 0 ≤ pay d x)
    (grid : ∀ d ∈ D, cost d (Z d) ≤ T d + r d)
    (point : (∑ x ∈ B, P x) ≤ star)
    (credit : (∑ d ∈ D, r d) ≤ rebate)
    (localMin : ∀ d ∈ D, ∀ Y ∈ candidates d, lo d ≤ cost d Y + ∑ x ∈ Y, pay d x) :
    (∑ d ∈ D, lo d) + (∑ x ∈ B, (P x - ∑ d ∈ D, pay d x)) - rebate ≤
      star + ∑ d ∈ D, T d := by
  have hp : ∀ d ∈ D, lo d ≤ T d + r d + ∑ x ∈ B, pay d x := by
    intro d hd
    refine (localMin d hd _ (actual d hd)).trans (add_le_add (grid d hd) ?_)
    exact sum_le_sum_of_subset_of_nonneg (sub d hd) (fun x hx _ => nonneg d hd x hx)
  have ht := sum_le_sum hp
  have he : (∑ d ∈ D, ∑ x ∈ B, pay d x) = ∑ x ∈ B, ∑ d ∈ D, pay d x := sum_comm
  rw [sum_add_distrib, sum_add_distrib, he] at ht
  rw [sum_sub_distrib]
  omega

/-- Contact inequality with one common avoiding member, cyclic rank savings,
certified grid minima and the sum of the h cheapest shifted point prices.
Set all allowances and the rebate to zero for the ordinary version. -/
theorem contacts {F : Family} {n : ℕ} {B : Block} {c : ℤ}
    (wit : WorstPoint.Witness F n c B)
    (s C : ℕ) (W rank : ℤ → ℕ) (D : Finset ℕ) (Z : ℕ → Block)
    (pay : ℕ → ℤ → ℤ) (T r lo : ℕ → ℤ) (cost : ℕ → Block → ℤ)
    (candidates : ℕ → Family) (rebate : ℤ) (A : Block) (t : ℤ)
    (ha : ∀ x ∈ B, rank x < B.card)
    (hsave : ∀ j ∈ range B.card, (∑ x ∈ B, (W x - rotate B.card (rank x) j)) ≤ C)
    (sub : ∀ d ∈ D, Z d ⊆ B)
    (actual : ∀ d ∈ D, Z d ∈ candidates d)
    (nonneg : ∀ d ∈ D, ∀ x ∈ (board n).erase c, 0 ≤ pay d x)
    (grid : ∀ d ∈ D, cost d (Z d) ≤ T d + r d)
    (credit : (∑ d ∈ D, r d) ≤ rebate)
    (localMin : ∀ d ∈ D, ∀ Y ∈ candidates d, lo d ≤ cost d Y + ∑ x ∈ Y, pay d x)
    (hc : A.card = B.card)
    (chosen : ∀ x ∈ A, (price B.card s (W x) : ℤ) - (∑ d ∈ D, pay d x) ≤ t)
    (skipped : ∀ x ∈ (board n).erase c, x ∉ A →
       t ≤ (price B.card s (W x) : ℤ) - (∑ d ∈ D, pay d x)) :
    (∑ d ∈ D, lo d) +
      (∑ x ∈ A, ((price B.card s (W x) : ℤ) - ∑ d ∈ D, pay d x)) - rebate ≤
      (s : ℤ)*C + ∑ d ∈ D, T d := by
  obtain ⟨hB, hm⟩ := mem_avoids.mp wit.misses
  have inside : B ⊆ (board n).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => hm (e ▸ hx), wit.inside hB hx⟩
  let P := fun x => (price B.card s (W x) : ℤ)
  have hp : (∑ x ∈ B, P x) ≤ (s : ℤ)*C := by
    have htwo := wit.two
    have hv := contact_points B s C W rank (by omega) ha hsave
    simpa only [P, Nat.cast_sum, Nat.cast_mul] using (Int.ofNat_le.mpr hv)
  have ht := transfer D B Z P pay T r lo cost candidates ((s : ℤ)*C) rebate sub actual
    (fun d hd x hx => nonneg d hd x (inside hx)) grid hp credit localMin
  have hm' := cheapest A B (fun x => P x - ∑ d ∈ D, pay d x) t hc chosen
    (fun x hx => skipped x (inside hx))
  change (∑ d ∈ D, lo d) + (∑ x ∈ A, (P x - ∑ d ∈ D, pay d x)) - rebate ≤ _
  omega

end
end Conjectures.Erdos272.Middle.PairContact
