module

public import Conjectures.Erdos272.PrimeSum

/-! Packing coprime pairs of signed indices, with the short ranges checked in the kernel. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {l r w a : ℕ} {x : ℤ} {p : Pair}

/-- Nonzero positions of the full grid after translating the centre and scaling by the step. -/
def marks (l r : ℕ) : Block := (Icc (-(l:ℤ)) (r:ℤ)).erase 0
def prim (l r : ℕ) : Pool := (pairs (marks l r)).filter fun p => Int.gcd p.1 p.2 = 1
def mults (l r a : ℕ) : Block := (marks l r).filter fun x => (a:ℤ) ∣ x

@[simp] theorem mem_marks : x ∈ marks l r ↔ x ≠ 0 ∧ -(l:ℤ) ≤ x ∧ x ≤ r := by
  simp [marks]

@[simp] theorem marks_card (l r : ℕ) : (marks l r).card = l+r := by
  rw [marks,card_erase_of_mem (by simp),Int.card_Icc]
  omega

@[simp] theorem mem_prim : p ∈ prim l r ↔
    p.1 ∈ marks l r ∧ p.2 ∈ marks l r ∧ p.1 < p.2 ∧ Int.gcd p.1 p.2 = 1 := by
  simp only [prim,mem_filter,mem_pairs,and_assoc]

theorem marks_bounds (h : x ∈ marks l r) : 0 < x.natAbs ∧ x.natAbs ≤ l+r := by
  rw [mem_marks] at h
  omega

theorem mults_le (ha : 0 < a) :
    (mults l r a).card ≤ l/a + r/a := by
  rw [← marks_card]
  apply count_cert (fun x y => x = (a:ℤ)*y)
  · intro x hx
    obtain ⟨hx,hdiv⟩ := mem_filter.mp hx
    obtain ⟨hn,hl,hr⟩ := mem_marks.mp hx
    obtain ⟨y,rfl⟩ := hdiv
    have h1 : (-y).toNat ≤ l/a := by
      rw [Nat.le_div_iff_mul_le ha]
      by_cases hy : 0 ≤ y
      · simp [Int.toNat_of_nonpos (by omega : -y ≤ 0)]
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ -y)]
      nlinarith
    have h2 : y.toNat ≤ r/a := by
      rw [Nat.le_div_iff_mul_le ha]
      by_cases hy : y ≤ 0
      · simp [Int.toNat_of_nonpos hy]
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ y)]
      nlinarith
    have hy : y ≠ 0 := by rintro rfl; simp at hn
    exact ⟨y,mem_marks.mpr (by omega),rfl⟩
  · intro x _ y _ z _ hx hy
    exact hx.trans hy.symm

theorem mults_le' (ha : 0 < a) : (mults l r a).card ≤ (l+r)/a :=
  (mults_le ha).trans Nat.div_add_div_le_add_div

theorem mults_cover (l r : ℕ) :
    l+r ≤ 2 + ∑ a ∈ sieve (l+r), (mults l r a).card := by
  let E : Block := {-1,1}
  have he : E.card = 2 := by decide
  have c : (marks l r).card ≤ E.card + ((sieve (l+r)).biUnion (mults l r)).card := by
    apply count_union
    intro x hx
    by_cases h : x.natAbs = 1
    · left; simp only [E,mem_insert,mem_singleton]; omega
    obtain ⟨q,hp,hq⟩ := Nat.exists_prime_and_dvd h
    have hb := marks_bounds hx
    exact .inr (mem_biUnion.mpr ⟨q,prime_sieve hp ((Nat.le_of_dvd hb.1 hq).trans hb.2),
      mem_filter.mpr ⟨hx,Int.natCast_dvd.mpr hq⟩⟩)
  rw [marks_card,he] at c
  exact c.trans (Nat.add_le_add_left card_biUnion_le 2)

theorem bad_cover (l r : ℕ) :
    ((l+r).choose 2) ≤ (prim l r).card +
        ∑ a ∈ sieve (l+r), (pairs (mults l r a)).card := by
  let B := (pairs (marks l r)).filter fun p => ¬ Int.gcd p.1 p.2 = 1
  have hb : (prim l r).card+B.card = (l+r).choose 2 := by
    rw [← marks_card l r, ← card_pairs]
    exact card_filter_add_card_filter_not _
  rw [← hb]
  apply Nat.add_le_add_left
  apply count_cover
  intro p hp
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  obtain ⟨hx,hy,hlt⟩ := mem_pairs.mp hp
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at hd
  have hx' := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hy' := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hb := marks_bounds hx
  exact ⟨q,prime_sieve hq ((Nat.le_of_dvd hb.1 hx').trans hb.2),mem_pairs.mpr
    ⟨mem_filter.mpr ⟨hx,Int.natCast_dvd.mpr hx'⟩,mem_filter.mpr ⟨hy,Int.natCast_dvd.mpr hy'⟩,hlt⟩⟩

theorem prim_density (l r : ℕ) :
    27 * (l+r)^2 ≤ 100 * ((prim l r).card+1) := by
  have hs := sq_mass (w := l+r) (fun a => (mults l r a).card) (by
    intro a ha
    have hp := sieve_lb ha
    exact (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp (mults_le' (by omega)))
  have ha : 2 * (∑ a ∈ sieve (l+r), (pairs (mults l r a)).card) +
      (∑ a ∈ sieve (l+r), (mults l r a).card) = ∑ a ∈ sieve (l+r), (mults l r a).card ^ 2 := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [pairs_card,sq]
  have hc := pairs_card (marks l r)
  rw [card_pairs,marks_card,←sq] at hc
  have hb := bad_cover l r
  have hd := mults_cover l r
  omega

end
end Conjectures.Erdos272
