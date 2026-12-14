module

public import Conjectures.Erdos272.DescentFine

/-! A common divisor counts against at least one sieve term. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid.Refined
variable {G : Pool} {n : ℕ}

theorem cover (hn : 3 ≤ n)
    (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) :
    (G \ sift G).card + (lost G 6).card ≤ ∑ d ∈ fine n, (lost G d).card := by
  let U (d : ℕ) := if d = 3 then lost G d \ lost G 6 else lost G d
  have hh : (G \ sift G).card ≤ ∑ d ∈ fine n, (U d).card := by
    apply count_cover
    intro e he
    obtain ⟨he,hn'⟩ := mem_sdiff.mp he
    by_cases h6 : e ∈ lost G 6
    · have h2 : 2 ∈ fine n := mem_fine.mpr ⟨by omega,by decide⟩
      refine ⟨2,h2,?_⟩
      obtain ⟨_,hx,hy⟩ := mem_filter.mp h6
      unfold U
      rw [ite_eq_right (by decide : (2 : ℕ) ≠ 3)]
      exact mem_filter.mpr ⟨he,dvd_trans (by decide : (2:ℤ) ∣ 6) hx,
        dvd_trans (by decide : (2:ℤ) ∣ 6) hy⟩
    have hne : Int.gcd e.1 e.2 ≠ 1 := fun hg => hn' (mem_sift.mpr ⟨he,hg⟩)
    obtain ⟨d,hd,hdiv⟩ := Nat.exists_prime_and_dvd hne
    rw [Int.gcd_eq_natAbs_gcd_natAbs] at hdiv
    have hx := dvd_trans hdiv (Nat.gcd_dvd_left _ _)
    have hy := dvd_trans hdiv (Nat.gcd_dvd_right _ _)
    obtain ⟨h1,h2⟩ := h e he
    have hle := (Nat.le_of_dvd (show 0 < e.1.natAbs by omega) hx).trans h2
    have hu : e ∈ lost G d := mem_filter.mpr ⟨he,Int.natCast_dvd.mpr hx,Int.natCast_dvd.mpr hy⟩
    refine ⟨d,fine_prime hd hle,?_⟩
    unfold U
    split
    · exact mem_sdiff.mpr ⟨hu,h6⟩
    exact hu
  have hs : lost G 6 ⊆ lost G 3 := by
    intro e he
    obtain ⟨he,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,dvd_trans (by decide : (3:ℤ) ∣ 6) hx,
      dvd_trans (by decide : (3:ℤ) ∣ 6) hy⟩
  have he (d : ℕ) : (lost G d).card =
      (U d).card + if d=3 then (lost G 6).card else 0 := by
    unfold U
    split_ifs with h
    · subst d
      exact (card_sdiff_add_card_eq_card hs).symm
    omega
  have hw := sum_congr (s₁:=fine n) rfl (fun d _ => he d)
  rw [hw,sum_add_distrib,sum_ite_eq',ite_eq_left (show 3 ∈ fine n from mem_fine.mpr ⟨hn,by decide⟩)]
  omega


theorem cover' (hn : 3 ≤ n)
    (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) :
    (G.card:ℚ) + (lost G 6).card ≤ (sift G).card +
      ∑ d ∈ fine n, ((lost G d).card:ℚ) := by
  have h1 : ((G \ sift G).card:ℚ) + (lost G 6).card ≤ ∑ d ∈ fine n, ((lost G d).card:ℚ) := by
    exact_mod_cast cover hn h
  have h2 : ((G \ sift G).card:ℚ) + (sift G).card = (G.card:ℚ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (show sift G ⊆ G from filter_subset ..)
  linarith only [h1,h2]

end ReserveGrid.Refined
end
end Conjectures.Erdos272
