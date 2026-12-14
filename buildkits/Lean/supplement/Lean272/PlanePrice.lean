module

public import Conjectures.Erdos272.Basic

/-! The price computation in the 61-point second alternative, k = h = 6.
The geometric inputs are the incidence cover and the numbers of trace groups.
The one-pair and list prices are separate arithmetic inputs. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PlanePrice
open Finset
open scoped BigOperators

/-- Aggregate by gap before using the maximum multiplicity of any single gap.
The sum of the positive excesses is bounded separately from the basic charge. -/
theorem pair_supply {ι : Type*} {G : Finset ι} {count eps cost : ι → ℕ}
    (hpairs : (∑ g ∈ G, count g) ≤ 465)
    (hmult : ∀ g ∈ G, count g ≤ 31)
    (hexcess : (∑ g ∈ G, eps g) ≤ 24)
    (hcost : ∀ g ∈ G, cost g ≤ count g * (56 + eps g)) :
    (∑ g ∈ G, cost g) ≤ 26784 := by
  calc
    _ ≤ ∑ g ∈ G, (count g * 56 + 31 * eps g) := by
      apply sum_le_sum
      intro g hg
      refine (hcost g hg).trans ?_
      rw [Nat.mul_add]
      have h := Nat.mul_le_mul_right (eps g) (hmult g hg)
      omega
    _ = (∑ g ∈ G, count g) * 56 + 31 * (∑ g ∈ G, eps g) := by
      classical
      have distribute (S : Finset ι) :
          (∑ g ∈ S, (count g * 56 + 31 * eps g)) =
            (∑ g ∈ S, count g) * 56 + 31 * (∑ g ∈ S, eps g) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert g S hg ih =>
          simp only [sum_insert hg, ih]
          omega
      exact distribute G
    _ ≤ 26784 := by omega

/-- Charge at most one fixed pair per group, after excluding positions. -/
theorem trace_sum {ι : Type*} {S : Finset ι} {w : ι → ℕ} {n d : ℕ}
    (hsize : S.card ≤ n) (hprice : ∀ i ∈ S, w i ≤ 62 - d) :
    (∑ i ∈ S, w i) ≤ n * (62 - d) := by
  calc
    _ ≤ ∑ _i ∈ S, (62 - d) := sum_le_sum hprice
    _ = S.card * (62 - d) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hsize

/-- The two alternatives for traces other than whole lines. In the second
case only the unique original line through the omitted point can incur
the deficit 11. For each of the other groups 21 positions are excluded. -/
def Exceptional {ι : Type*} (m special : ℕ) (S : Finset ι) (w : ι → ℕ) : Prop :=
  (special = 0 ∧ S.card ≤ 2 ∧ ∀ i ∈ S, w i ≤ 62) ∨
  (m = 26 ∧ special ≤ 62 ∧ S.card ≤ 5 ∧ ∀ i ∈ S, w i ≤ 62 - 21)

/-- The unadjusted bound can be 1577 only when all five added lines are
used. In that case the credit for the missing lines is exactly ten. -/
theorem plane_price {α β γ : Type*} {G : Finset α} {count eps cost : α → ℕ}
    {W : Finset β} {line : β → ℕ} {S : Finset γ} {w : γ → ℕ}
    {m B special : ℕ}
    (hpairs : (∑ g ∈ G, count g) ≤ 465)
    (hmult : ∀ g ∈ G, count g ≤ 31)
    (hexcess : (∑ g ∈ G, eps g) ≤ 24)
    (hcost : ∀ g ∈ G, cost g ≤ count g * (56 + eps g))
    (hwhole : W.card ≤ 12 + 3 + 5)
    (hline : ∀ i ∈ W, line i ≤ 62 - 25)
    (hex : Exceptional m special S w)
    (hcover : 21 * B ≤ (∑ g ∈ G, cost g) + 6 * (∑ i ∈ W, line i) +
      11 * special + 6 * (∑ i ∈ S, w i)) :
    (B ≤ 1522 ∨ (m = 26 ∧ B ≤ 1577)) ∧ B ≤ 1567 + 2 * (31 - m) := by
  have hp := pair_supply hpairs hmult hexcess hcost
  have hl := trace_sum (d := 25) hwhole hline
  have hQ : (∑ g ∈ G, cost g) + 6 * (∑ i ∈ W, line i) ≤ 31224 := by omega
  have hraw : B ≤ 1522 ∨ (m = 26 ∧ B ≤ 1577) := by
    rcases hex with ⟨hs, hn, hw⟩ | ⟨hm, hs, hn, hw⟩
    · have h := trace_sum (d := 0) hn hw
      left
      omega
    · have h := trace_sum (d := 21) hn hw
      exact Or.inr ⟨hm, by omega⟩
  exact ⟨hraw, by omega⟩

/-- Use integers for adjusted bounds, so subtracting an individual credit
or a marginal before maximizing does not truncate at zero. -/
def charge (A b C : ℤ) : ℤ := min A (C + (A - b))

theorem charge_eq (A b C : ℤ) : charge A b C = A - max 0 (b - C) := by
  unfold charge
  rw [min_def, max_def]
  split <;> split <;> omega

/-- One maximizer gives the ordinary price, a possibly different one the
largest residual. This gives an upper bound on every adjusted case, even
when no single case attains both maxima. -/
theorem group_marginal {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (A b : ι → ℤ) :
    ∃ i ∈ S, ∃ j ∈ S,
      (∀ k ∈ S, A k ≤ A i) ∧
      (∀ k ∈ S, A k - b k ≤ A j - b j) ∧
      (∀ k ∈ S, b j + A i - A j ≤ b k + A i - A k) ∧
      ∀ C : ℤ, charge (A i) (b j + A i - A j) C = min (A i) (C + (A j - b j)) ∧
        ∀ k ∈ S, charge (A k) (b k) C ≤ charge (A i) (b j + A i - A j) C := by
  obtain ⟨i, hi, hA⟩ := exists_max_image S A hne
  obtain ⟨j, hj, hd⟩ := exists_max_image S (fun k => A k - b k) hne
  refine ⟨i, hi, j, hj, hA, hd, ?_, ?_⟩
  · intro k hk
    have h : A k - b k ≤ A j - b j := hd k hk
    omega
  · intro C
    have h : A i - (b j + A i - A j) = A j - b j := by omega
    unfold charge
    rw [h]
    refine ⟨rfl, ?_⟩
    intro k hk
    have hkres : A k - b k ≤ A j - b j := hd k hk
    exact min_le_min (hA k hk) (by omega)

/-- The improvement only applies to the small-family cases with at least
21 members. In the plane cases the central test is unused. -/
def central (m : ℕ) (C D : ℤ) : ℤ := if 21 ≤ m then min C D else C

def price (m : ℕ) (H T : ℤ) : ℤ :=
  if 26 ≤ m then 1567 else 333 + min H (1275 + T) - 2 * (31 - (m : ℤ))

def marginal (m : ℕ) (C D : ℤ) : ℤ :=
  if 26 ≤ m then min 67 C else 55 + (C - central m C D)

/-- Three ways to substitute a central pair. The first list charges five
further exclusions. In an array row the original cost is 282 - 5, and
after the first edge the four remaining partners each exclude two points.
The last alternative charges the first edge in the whole array. -/
def CentralTest (B H T c : ℤ) : Prop :=
  B ≤ c + 282 - 5 + min H (1275 + T) ∨
  B + (282 - 5) ≤ 333 + min H (1275 + T) + c + 230 - 2 * 4 ∨
  B + (61 - 7 + 2 - 1) ≤ 333 + min H (1275 + T) + c

/-- The two stand-alone array prices suffice for the ordinary comparison.
The marginal across the three positions is 55. The improvement from C to
the effective central cost is transferred to the marginal before grouping. -/
theorem small_price {m : ℕ} {B H T C D : ℤ} (hm : m < 26)
    (hrow : B ≤ 333 + H)
    (harray : B ≤ 333 + 25 * (61 - 7 + 2 - 1) - 10 * 10 + T)
    (hcentral : CentralTest B H T (central m C D)) :
    B - 2 * (31 - (m : ℤ)) ≤ charge (price m H T) (marginal m C D) C ∧
    charge (price m H T) (marginal m C D) C =
      price m H T - max 0 (55 - central m C D) := by
  have hbase : B - 333 ≤ min H (1275 + T) := le_min (by omega) (by omega)
  constructor
  · unfold charge price marginal
    rw [ite_eq_right (Nat.not_le.mpr hm), ite_eq_right (Nat.not_le.mpr hm)]
    apply le_min
    · omega
    · rcases hcentral with h | h | h <;> omega
  · rw [charge_eq]
    unfold marginal
    rw [ite_eq_right (Nat.not_le.mpr hm)]
    have h : 55 + (C - central m C D) - C = 55 - central m C D := by omega
    rw [h]

/-- The plane contribution is never reduced by the central test. -/
theorem large_price {m B : ℕ} (H T C D : ℤ) (hm : 26 ≤ m) (hmax : m ≤ 31)
    (hplane : B ≤ 1567 + 2 * (31 - m)) :
    (B : ℤ) - 2 * (31 - (m : ℤ)) ≤ charge (price m H T) (marginal m C D) C ∧
    charge (price m H T) (marginal m C D) C = 1567 := by
  unfold charge price marginal
  rw [ite_eq_left hm, ite_eq_left hm]
  have h : min 67 C ≤ C := min_le_right _ _
  have hmin : min (1567 : ℤ) (C + (1567 - min 67 C)) = 1567 :=
    min_eq_left (by omega)
  rw [hmin]
  exact ⟨by omega, rfl⟩

/-- Apply the grouping rule to any nonempty set of possible family sizes.
The large-family hypothesis is the second conclusion of plane_price.
The case-dependent credit is removed before the two maxima are taken. -/
theorem grouped_price (S : Finset ℕ) (hne : S.Nonempty)
    (B : ℕ → ℕ) (H C D : ℤ) (T : ℕ → ℤ)
    (hsize : ∀ m ∈ S, m ≤ 31)
    (hplane : ∀ m ∈ S, 26 ≤ m → B m ≤ 1567 + 2 * (31 - m))
    (hsmall : ∀ m ∈ S, m < 26 →
      (B m : ℤ) ≤ 333 + H ∧
      (B m : ℤ) ≤ 333 + 25 * (61 - 7 + 2 - 1) - 10 * 10 + T m ∧
      CentralTest (B m) H (T m) (central m C D)) :
    ∃ i ∈ S, ∃ j ∈ S, ∀ m ∈ S,
      (B m : ℤ) - 2 * (31 - (m : ℤ)) ≤
        min (price i H (T i)) (C + (price j H (T j) - marginal j C D)) := by
  obtain ⟨i, hi, j, hj, _, _, _, hgroup⟩ :=
    group_marginal S hne (fun m => price m H (T m)) (fun m => marginal m C D)
  refine ⟨i, hi, j, hj, ?_⟩
  intro m hm
  obtain ⟨heq, hbound⟩ := hgroup C
  refine le_trans ?_ ((hbound m hm).trans_eq heq)
  rcases Nat.lt_or_ge m 26 with h | h
  · obtain ⟨hr, ha, hc⟩ := hsmall m hm h
    exact (small_price h hr ha hc).1
  · exact (large_price H (T m) C D h (hsize m hm) (hplane m hm h)).1

end Conjectures.Erdos272.Middle.PlanePrice
