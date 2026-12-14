module

public import Conjectures.Erdos272.PairRayInterior
public import Mathlib.Data.Nat.Totient

/-! The exact fixed-pair bound for crooked members, including boards with holes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

variable {B : Block} {n : ℕ}

theorem charge_le_totient (hu : 1 < u) :
    (charges u).card + 2*u.primeFactors.card ≤ u.totient + rebate u := by
  have h := Nat.prod_primeFactors_dvd u
  have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h) (show 0 < u by omega)
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact cost_bound hu hp (Nat.div_mul_cancel h).symm

theorem bad_bound (hf : Good F) (hx : Star F x) (hy : Star F y) (hxy : x < y)
    (hb : OffBoard F B x y) (hbad : ∀ S ∈ F, ¬ AP (reach S x y)) : F.card ≤ B.card := by
  have hc := row_cost hf hx hy hxy hb hbad
  have hd := sum_le_sum (s := orders F x y) (fun _ h => charge_le_totient (order_lt h))
  rw [sum_add_distrib (f := Nat.totient) (g := rebate)] at hd
  have hi : ∑ u ∈ orders F x y, u.totient ≤ (interior B x y).card :=
    interior_count hxy hb
  have hr := rebate_bound (D := orders F x y) (g := (y-x).natAbs)
    (fun _ h => order_dvd h) (by omega)
  have ht := count_regions B hxy
  omega

theorem fixed_lt (hf : Good F) (hx : Star F x) (hy : Star F y) (hxy : x < y)
    (hc : ∀ S ∈ F, ¬ AP S) (hb : OffBoard F B x y) : F.card ≤ B.card := by
  induction F using Finset.strongInductionOn generalizing B with
  | _ F ih =>
    by_cases hbad : ∀ S ∈ F, ¬ AP (reach S x y)
    · exact bad_bound hf hx hy hxy hb hbad
    push Not at hbad
    obtain ⟨S,hS,hap⟩ := hbad
    obtain ⟨z,hz,hn⟩ : ∃ z ∈ S, ¬ Spans S x y z := by
      by_contra! h
      have he : reach S x y = S := filter_true_of_mem h
      exact hc S hS (he ▸ hap)
    have hzx : z ≠ x := fun he => hn (he.symm ▸ (span_repeat (hy hS) (hx hS)).swap)
    have hzy : z ≠ y := fun he => hn (he.symm ▸ span_repeat (hx hS) (hy hS))
    have hzb : z ∈ B := hb S hS z hz hzx hzy
    have hsub := erase_subset S F
    have hb' : OffBoard (F.erase S) (B.erase z) x y := by
      intro T ht a ha hax hay
      obtain ⟨hts,hT⟩ := mem_erase.mp ht
      refine mem_erase.mpr ⟨?_,hb T hT a ha hax hay⟩
      rintro rfl
      exact hts (hf.unique hS hT (hx hS) (hy hS) hz (hx hT) (hy hT) ha hn).symm
    have hi := ih (F.erase S) (erase_ssubset hS) (hf.sub hsub)
      (fun _ h => hx (hsub h)) (fun _ h => hy (hsub h)) (fun T h => hc T (hsub h)) hb'
    rw [card_erase_of_mem hS,card_erase_of_mem hzb] at hi
    have := card_pos.mpr (show B.Nonempty from ⟨z,hzb⟩)
    omega

/-- The number of crooked members through two fixed points is at most the number of
available positions outside the pair. The board may have holes. -/
theorem fixed_off_board (hf : Good F) (hx : Star F x) (hy : Star F y) (hne : x ≠ y)
    (hc : ∀ S ∈ F, ¬ AP S) (hb : OffBoard F B x y) : F.card ≤ B.card := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact fixed_lt hf hx hy h hc hb
  · exact fixed_lt hf hy hx h hc (fun S hS z hz h1 h2 => hb S hS z hz h2 h1)

/-- The sharp two-point estimate on [n]. -/
theorem fixed_pair (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hne : x ≠ y) (hc : ∀ S ∈ F, ¬ AP S) (hF : F.Nonempty) : F.card + 2 ≤ n := by
  obtain ⟨S,hS⟩ := hF
  have h1 : x ∈ board n := hb hS (hx hS)
  have h2 : y ∈ (board n).erase x := mem_erase.mpr ⟨hne.symm,hb hS (hy hS)⟩
  have hB : OffBoard F (((board n).erase x).erase y) x y :=
    fun T hT z hz hzx hzy => mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hb hT hz⟩⟩
  have h := fixed_off_board hf hx hy hne hc hB
  rw [card_erase_of_mem h2,card_erase_of_mem h1,card_board] at h
  have hpos := card_pos.mpr (show F.Nonempty from ⟨S,hS⟩)
  omega

end PairRay

end
end Conjectures.Erdos272
