module

public import LeanNext.StarEarly
public import LeanNext.OpeningPure
public import Conjectures.Erdos272.CoprimeApply
public import Conjectures.Erdos272.CoprimeChecked

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, equation
eq:pairs-two with u=110 and z=100. Use the 22:20 coprime-plane
price only at occupied aligned steps up to six. The other steps
pay the through price and leave their visitors to the separate
blocked-pair and tail estimates. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowCharge
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {n d l r : ℕ} {F : Family} {W : Block} {c : ℤ} {B : Finset ℕ} {V : Pool}

theorem rate (h : Grid V l r) (hw : (l+r)*d < n) :
    11*V.card ≤ 10*(bills V l r).card + OpeningPure.rate n d := by
  have hr : ∀ k ≤ l+r, room n k d = 1 := fun k hk =>
    ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hw)
  have cost := OpeningPure.grid_cost h
  have r2 := hr 2 (grid_long h)
  unfold OpeningPure.rate
  unfold OpeningPure.fee at cost
  split at cost
  · omega
  have r3 := hr 3 (by omega)
  split at cost
  · omega
  have r4 := hr 4 (by omega)
  split at cost
  · omega
  have r8 := hr 8 (by omega)
  split at cost
  · omega
  have r12 := hr 12 (by omega)
  omega

theorem occupied_rate (hl : 100 ≤ n) (hd : d ≤ 6) : OpeningPure.rate n d = 60 := by
  unfold OpeningPure.rate room
  rw [ite_eq_left (by omega : 2*d < n),ite_eq_left (by omega : 3*d < n),
    ite_eq_left (by omega : 4*d < n),ite_eq_left (by omega : 8*d < n),
    ite_eq_left (by omega : 12*d < n)]

def Slot (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    22*(roots F c d).card + 22*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
        20*(PairCells.assigned F c B d R).card ≤
      20*R.card + 2*OpeningPure.rate n d + (if d ∈ StarEarly.active F c then 1545 else 0)

theorem through_price (w : Witness F n c W) (B : Finset ℕ)
    (hd : 0 < d) (off : d ∉ StarEarly.active F c) : Slot F n c B d := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [ite_eq_right off,ite_eq_right off,he,card_empty,
    card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  rcases hg with h|⟨h,_,_⟩
  · have := rate h hw
    omega
  rw [h,card_empty]
  omega

theorem mixed_price (w : Witness F n c W) (hr : Right F c)
    (hl : 100 ≤ n) (hu : n ≤ 299) (B : Finset ℕ)
    (he : d ∈ StarEarly.active F c) : Slot F n c B d := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp he
  obtain ⟨hd1,hd6⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,h⟩ := ha.window w.good hr (card_pos.mp hv)
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have frame : ReserveGrid.Frame (cells (roots F c d) c d)
      (cells (visitors F c d) c d) α p q β l r :=
    ⟨h,hg,ha.reach w.good h⟩
  have h1 : l+r ≤ 574 := by
    have := Nat.mul_le_mul_left (l+r) hd1
    omega
  have h2 : β ≤ (574:ℕ) := by
    have := ha.width w.inside w.point h
    have hpos := h.pos.le.trans (h.lower.trans (h.middle.trans h.upper))
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) hpos
    rw [mul_one] at hmul
    omega
  have hs := mixed_slot w.good w.inside w.point hd1 ha h l r
  have ht := (card_le_card (PairCells.assigned_sub (B := B) hs)).trans
    (trapped_le w.good hd1 h c)
  have pay := Plane.extreme_payment frame Plane.checked Plane.elig22 h1 h2 (by decide)
  rw [(roots_slice F c d).count,ha.card_visitors] at pay
  have hp : 22*((roots F c d).card+(visitors F c d).card) +
      20*(spare (cells (visitors F c d) c d) α p q β).card ≤
      20*(joint F c d α p q β l r).card + 1665 := pay
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left he,ite_eq_left he,card_image_of_injective _ (pair_inj c hd1),
    occupied_rate hl hd6,countAt]
  omega

theorem selected_sum {A : Finset ℕ} (hs : A ⊆ live n B) (f : ℕ → ℕ) :
    (∑ d ∈ live n B, if d ∈ A then f d else 0) = ∑ d ∈ A, f d := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

set_option maxHeartbeats 800000 in
/-- Charge the additive cost only at occupied mixed steps. -/
theorem selected (w : Witness F n c W) (hr : Right F c)
    (hl : 100 ≤ n) (hu : n ≤ 299) (ho : Witnessed F c B) (hq : quota n c B = 0) :
    20*(source F c).card + 22*(regular F).card + 20*(blockPool n c B).card +
        22*(∑ i ∈ StarEarly.active F c, countAt F c i) ≤
      20*(n-1).choose 2 + 2*(∑ i ∈ Icc 1 n, OpeningPure.rate n i) +
        22*(∑ i ∈ Icc 1 n, countAt F c i) + 1545*(StarEarly.active F c).card := by
  have one (d : ℕ) : ∃ R : Pool, d ∈ live n B →
      R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
      22*(roots F c d).card + 22*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
          20*(PairCells.assigned F c B d R).card ≤
        20*R.card + 2*OpeningPure.rate n d + (if d ∈ StarEarly.active F c then 1545 else 0) := by
    by_cases hd : d ∈ live n B
    · have slot : Slot F n c B d := by
        by_cases ha : d ∈ StarEarly.active F c
        · exact mixed_price w hr hl hu B ha
        exact through_price w B (mem_Icc.mp (mem_filter.mp hd).1).1 ha
      obtain ⟨R,hR⟩ := slot
      exact ⟨R,fun _ => hR⟩
    exact ⟨∅,fun h => (hd h).elim⟩
  choose K h using one
  have hk : Legal n c B K :=
    ⟨fun d hd => (h d hd).1,fun d hd => (h d hd).2.1⟩
  have hs := StarEarly.active_live w hl ho
  have hv := sum_le_sum (s := live n B) fun d hd => (h d hd).2.2
  simp only [sum_add_distrib,← mul_sum] at hv
  rw [selected_sum hs (countAt F c),selected_sum hs (fun _ => 1545),sum_const,
    smul_eq_mul,mul_comm _ 1545] at hv
  have he : (∑ d ∈ live n B, (roots F c d).card) =
      ∑ d ∈ Icc 1 n, (roots F c d).card := by
    apply sum_subset (filter_subset ..)
    intro d hd hn
    have hblock : Blocked B d := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd,h⟩)
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hS⟩
    obtain ⟨ht,hc⟩ := mem_through.mp hS
    exact (PairBlockers.blocked_row w.good ho hblock ht).2 hc
  rw [he] at hv
  have hfee : (∑ d ∈ live n B, OpeningPure.rate n d) ≤
      ∑ d ∈ Icc 1 n, OpeningPure.rate n d := sum_le_sum_of_subset (filter_subset ..)
  have hg := global_count w.good w.inside w.point ho hk
  rw [hq] at hg
  have steps := steps_count w.inside
  simp_rw [← visitors_roots F c,sum_add_distrib] at steps
  unfold countAt at hv ⊢
  omega

end
end Conjectures.Erdos272.Middle.ADLowCharge
