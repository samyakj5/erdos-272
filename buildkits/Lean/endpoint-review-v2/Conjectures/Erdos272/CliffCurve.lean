module

public import Conjectures.Erdos272.CliffNarrow

/-! Test root intervals at a fixed width. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

open ShortBound
theorem glint_zero (h : k ≤ p) (a b t : ℕ) : glint k t p a b = 0 := by
  have h₀ (a b : ℕ) : panel k t p a b = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    have he : ¬ holeFlag k i p := by
      rintro ⟨q,hq,hp,hd,hg⟩
      have hh := Nat.div_pos (Nat.le_of_dvd hi' hd) (by have := (mem_Icc.mp hq).1; omega : 0 < q)
      have := Nat.mul_le_mul_right (p-1) hh
      omega
    have hg : ¬ i*p<k := by have := Nat.mul_le_mul_right p hi'; omega
    simp only [cost,ite_eq_right he,ite_eq_right hg,max_self]
  have he (x y : ℕ) : side k t p x y = 0 := by
    simp only [side,subtotal_eq]
    exact h₀ x y
  simp [glint,he]

def follow (k t A B r : ℕ) : ℕ → ℕ
  | 0 => 0
  | p+1 => follow k t A B r p + (if p+1 ∣ r ∧ (p+1).Prime then glint k t (p+1) A B else 0)

def due (M k t A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => due M k t A B r + follow k t (A/(r+1)) (B/(r+1)) (r+1) (k-1)

theorem follow_eq (k t A B r a : ℕ) : follow k t A B r a =
    ∑ p ∈ Icc 1 a, if p ∣ r ∧ p.Prime then glint k t p A B else 0 := by
  induction a with
  | zero => simp [follow]
  | succ a ih => rw [follow,sum_Icc_succ_top (by omega),ih]

theorem due_eq (M k t A B a : ℕ) :
    due M k t A B a = ∑ r ∈ Icc 1 a, follow k t (A/r) (B/r) r (k-1) := by
  induction a with
  | zero => simp [due]
  | succ a ih => rw [due,sum_Icc_succ_top (by omega),ih]

theorem grid_le (M k t A B : ℕ) : grid M k t A B ≤ due M k t A B M := by
  rw [due_eq]
  apply sum_le_sum
  intro r hr
  let P := r.primeFactors.filter (fun p => p < k)
  have he : ∑ p ∈ P, glint k t p (A/r) (B/r) =
      ∑ p ∈ r.primeFactors, glint k t p (A/r) (B/r) := by
    apply sum_subset (filter_subset ..)
    intro p hp hn
    exact glint_zero (le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hp,he⟩))) _ _ _
  have hi : P ⊆ Icc 1 (k-1) := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,by omega⟩
  rw [← he,follow_eq]
  apply le_trans _ (sum_le_sum_of_subset hi)
  apply sum_le_sum
  intro p hp
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  rw [ite_eq_left (show p ∣ r ∧ p.Prime from
    ⟨Nat.dvd_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hp⟩)]


def pole (M K t : ℕ) (i : ℕ) :=
  due M K t (10*i+9) (M-1-10*i) M

def sweep (M K t : ℕ) : ℕ → ℕ
  | 0 => pole M K t 0
  | i+1 => max (sweep M K t i) (pole M K t (i+1))

theorem pole_le (h : i ≤ j) : pole M k t i ≤ sweep M k t j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    rw [this,sweep]
  | succ j ih =>
    rw [sweep]
    by_cases he : i = j+1
    · rw [he]; exact le_max_right ..
    exact (ih (by omega)).trans (le_max_left ..)


open Tidal Holes
variable {A : Family} {δ K u : ℕ}
theorem restricted (hn : N ≤ n) (hm : n ≤ M) (hle : K ≤ m)
    (ht : sweep M m t ((M-1)/20)*unit ≤ t*u*N^2) : Budget n K t u := by
  intro F G A x k δ hf hb ha hap hg hk ht' hx he
  subst K
  have hu := (through_sub G x).trans hg
  let i := min (x-1).toNat ((n:ℤ)-x).toNat/10
  have hm' := mem_board.mp hx
  have hbox : box n (10*i+9) (M-1-10*i) x := by
    unfold box i
    omega
  have hv := bounded_star hbox (hf.sub hu) (hb.sub hu) (star_through G x) hx hm hle t
  have he' : i ≤ (M-1)/20 := by unfold i; omega
  have hx' : grid M m t (10*i+9) (M-1-10*i)*unit ≤ t*u*n^2 := by
    have hi := (grid_le M m t (10*i+9) (M-1-10*i)).trans (pole_le he')
    exact ((Nat.mul_le_mul_right _ hi).trans ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  have hw := use_exposed hf hb ha hap hu (star_through G x)
  have ha' := sum_le_sum (s:=through G x) (fun S hs => adaptive_row
    (star_through G x hs) (hk S (through_sub G x hs)) ht' δ)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ha'
  have h₁ := ha'.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hv))
  unfold mass
  nlinarith only [Nat.mul_le_mul_right unit h₁,hx']



end PairRay.Cliff

end
end Conjectures.Erdos272
