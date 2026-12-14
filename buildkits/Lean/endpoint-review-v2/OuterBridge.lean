module

public import Conjectures
public import Strong

/-! Endpoint results and the exact remaining condition in the adapted definitions. -/
@[expose] public section
namespace Erdos272

/-- The two endpoint ranges in the Formal Conjectures definitions. -/
theorem outer_value_20_300 (n : ℕ) (hn : 1 ≤ n) (hr : n ≤ 20 ∨ 300 ≤ n) :
    maxArithInterCard n = erdos_272.answer n :=
  (statement_equiv n (erdos_272.answer n)).mpr
    (Conjectures.Erdos272.erdos_272_outer_20_300 n hn hr)

/-- Exact missing interval for the proposed all-board formula. -/
theorem remaining_21_299 :
    (∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N) ↔
    ∀ n : ℕ, 21 ≤ n → n ≤ 299 → IsGreatest (indexedSizes n) (n.choose 2 + (n+3)/4) :=
  missing_range_iff Conjectures.Erdos272.erdos_272_outer_20_300

/-- The endpoints alone leave every board in the closed interval from 21 through 299. -/
theorem remaining_values_21_299 :
    (∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N) ↔
    ∀ N : ℕ, 21 ≤ N → N ≤ 299 → maxArithInterCard N = erdos_272.answer N := by
  constructor
  · exact fun h n lo _ => h n (by omega)
  intro middle n hn
  by_cases outer : n ≤ 20 ∨ 300 ≤ n
  · exact outer_value_20_300 n hn outer
  exact middle n (by omega) (by omega)

end Erdos272
