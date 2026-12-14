module

public import Conjectures.Erdos272.PairRayCount
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorization.Basic

/-! An upper bound for the largest cost of a ray exception. -/

@[expose] public section
namespace Conjectures.Erdos272.PairRay
open Finset
noncomputable section
open scoped BigOperators

namespace RayErrors

variable {p q m n u v e A B C L : ℕ}

/-- Pushing a positive prime power into the argument increases the number of
prime factors of a divisor by at most one. -/
theorem lift_prime (hp : p.Prime) (e m : ℕ) (f : ℕ → ℕ) (hf : Monotone f) :
    ∑ u ∈ (p^e*m).divisors, f u.primeFactors.card ≤
      ∑ u ∈ m.divisors, (f u.primeFactors.card + e * f (u.primeFactors.card + 1)) := by
  let T := (m.divisors ×ˢ (p^e).divisors).image (fun x => x.2 * x.1)
  have hs : (p^e*m).divisors ⊆ T := by
    intro x hx
    obtain ⟨h,hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp h
    exact mem_image.mpr ⟨(b,a),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hn⟩,
       Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hn⟩⟩,he⟩
  apply (sum_le_sum_of_subset (f := fun x : ℕ => f x.primeFactors.card) hs).trans
  unfold T
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
  rw [sum_product]
  apply sum_le_sum
  intro x hx
  dsimp only
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', pow_zero, one_mul, add_comm]
  apply Nat.add_le_add_left
  have bound (j : ℕ) (_ : j ∈ range e) :
      f (p^(j+1)*x).primeFactors.card ≤ f (x.primeFactors.card + 1) := by
    apply hf
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_mem_divisors hx).ne',
      Nat.primeFactors_pow _ (Nat.succ_ne_zero _),hp.primeFactors]
    exact (card_union_le _ _).trans (by simp [add_comm])
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum bound

/-- The four coefficients record the constant, linear, nonempty and
at-least-two-primes terms. The last coefficient always stays one. -/
def weight (A B C i : ℕ) : ℕ :=
  A + B*i + (if 1 ≤ i then C else 0) + (if 2 ≤ i then 1 else 0)

theorem weight_mono (A B C : ℕ) : Monotone (weight A B C) := by
  intro i j hij
  have h := Nat.mul_le_mul_left B hij
  unfold weight
  split_ifs <;> omega

theorem weight_step (A B C i e : ℕ) :
    weight A B C i + e * weight A B C (i+1) =
    weight (A+e*(A+B+C)) (B+e*B) (C+e) i := by
  unfold weight
  split_ifs <;> first | omega | ring

def sumWeight (A B C m : ℕ) : ℕ :=
  ∑ u ∈ m.divisors, weight A B C u.primeFactors.card

theorem sumWeight_step (hp : p.Prime) (A B C m e : ℕ) :
    sumWeight A B C (p^e*m) ≤
      sumWeight (A+e*(A+B+C)) (B+e*B) (C+e) m := by
  simpa only [weight_step, sumWeight] using lift_prime hp e m _ (weight_mono A B C)

def Rough (L m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → L ≤ q

/-- With only large prime factors the affine majorant grows more slowly
than multiplication by the argument. -/
theorem line_bound (hL : 2 ≤ L) (h : Rough L m) :
    ∑ u ∈ m.divisors, (1+(L-2)*u.primeFactors.card) ≤ m := by
  induction m using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    have hpp := h p hp (dvd_mul_right p a)
    have ha : Rough L a := fun q hq hqa => h q hq (dvd_mul_of_dvd_right hqa p)
    let f := fun i : ℕ => 1 + (L-2)*i
    have hmono : Monotone f := fun _ _ hh => Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _
    have h1 := lift_prime hp 1 a _ hmono
    rw [pow_one] at h1
    apply h1.trans
    apply le_trans _ (Nat.mul_le_mul_left p (ih ha))
    rw [mul_sum]
    apply sum_le_sum
    intro u _
    let i := u.primeFactors.card
    change f i + 1 * f (i+1) ≤ p * f i
    have hb : 2*f i + (L-2) ≤ L*f i := by
      have hw : 1 ≤ f i := Nat.le_add_right ..
      have hm := Nat.mul_le_mul_left (L-2) hw
      rw [mul_one] at hm
      have he : L = 2+(L-2) := by omega
      conv => rhs; lhs; rw [he]
      rw [add_mul]
      omega
    apply le_trans _ (hb.trans (Nat.mul_le_mul_right _ hpp))
    unfold f
    exact le_of_eq (by ring)

theorem weight_linear (A B C i : ℕ) : weight A B C i ≤ A + (B+C+1)*i := by
  by_cases hi : i=0
  · simp [hi,weight]
  have h : C ≤ C*i := Nat.le_mul_of_pos_right C (by omega)
  unfold weight
  rw [add_mul,add_mul,one_mul]
  split_ifs <;> omega

theorem terminal (hL : 2 ≤ L) (h : Rough L m)
    (ha : 1000*A ≤ 69*v) (hb : 1000*(B+C+1) ≤ 69*v*(L-2)) :
    1000 * sumWeight A B C m ≤ 69*v*m := by
  apply le_trans _ (Nat.mul_le_mul_left _ (line_bound hL h))
  unfold sumWeight
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro u _
  apply (Nat.mul_le_mul_left 1000 (weight_linear A B C u.primeFactors.card)).trans
  rw [mul_add,mul_add,mul_one,← mul_assoc,← mul_assoc]
  exact Nat.add_le_add ha (Nat.mul_le_mul_right _ hb)

def advance (L : ℕ) : ℕ := if L = 2 then 3 else L + 2

theorem advance_ge (L : ℕ) : 2 ≤ advance L := by unfold advance; split <;> omega

/-- Once the scale of the first prime powers exceeds 5000, it suffices to
test the first exponent crossing that threshold. -/
theorem grow {D E T k : ℕ} (hL : 2 ≤ L) (he : 1 ≤ e) (hk : e ≤ k)
    (h : D+e*E ≤ T*(v*L^e)) : D+k*E ≤ T*(v*L^k) := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    have hs : E ≤ i*E := Nat.le_mul_of_pos_left E (he.trans hi)
    calc
      _ ≤ (D + i*E)*2 := by rw [Nat.succ_mul]; omega
      _ ≤ T * (v * L^i)*L := Nat.mul_le_mul ih hL
      _ = _ := by rw [pow_succ]; ring

/-- A summary for an empty remaining product or a next prime power.
The next prime is at least L and its exponent is at least e. -/
def Gives (L e v A B C : ℕ) : Prop :=
  1000*A ≤ 69*max 5000 v ∧
  ∀ p k r : ℕ, p.Prime → L ≤ p → e ≤ k → Rough (advance L) r →
    1000 * sumWeight A B C (p^k*r) ≤ 69 * max 5000 (v*(p^k*r))

theorem Gives.sound (hg : Gives L 1 v A B C) (hL : 2 ≤ L) (hm : Rough L m) :
    1000 * sumWeight A B C m ≤ 69 * max 5000 (v*m) := by
  by_cases h0 : m = 0
  · simp [h0,sumWeight]
  by_cases h1 : m = 1
  · simpa [h1,sumWeight,weight] using hg.1
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ m := Nat.minFac_dvd m
  have hv := hm p hp hd
  obtain ⟨e,r,hn,hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have he : 1 ≤ e := by
    by_contra! hu
    rw [show e = 0 by omega,pow_zero,one_mul] at hr
    exact hn (hr ▸ hd)
  have hr' : Rough (advance L) r := by
    intro q hq hqr
    have hqm : q ∣ m := hr.symm ▸ dvd_mul_of_dvd_right hqr (p^e)
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqm
    have hne : p ≠ q := by rintro rfl; contradiction
    have h2 := hp.eq_two_or_odd
    have h3 := hq.eq_two_or_odd
    unfold advance
    split <;> omega
  rw [hr]
  exact hg.2 p e r hp hv he hr'

/-- The finite binary tree tests either this exponent followed by the
next prime, or a larger exponent of the current prime. -/
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, L, e, v, A, B, C =>
    let u := v*L^e
    let a := A+e*(A+B+C)
    let b := B+e*B
    let c := C+e
    decide (1000*A ≤ 69*max 5000 v) &&
    if 5000 ≤ u then
      decide (1000*a ≤ 69*u ∧ 1000*(b+c+1) ≤ 69*u*(advance L-2))
    else
      walk fuel (advance L) 1 u a b c && walk fuel L (e+1) v A B C

theorem walk_sound (fuel : ℕ) (hL : 2 ≤ L) (he : 1 ≤ e)
    (hw : walk fuel L e v A B C = true) : Gives L e v A B C := by
  induction fuel generalizing L e v A B C with
  | zero => simp [walk] at hw
  | succ i ih =>
    rw [walk] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨h0,h1⟩ := hw
    refine ⟨of_decide_eq_true h0,?_⟩
    intro p k r hp hl hk hR
    split at h1
    · obtain ⟨ha,hb⟩ := of_decide_eq_true h1
      apply (Nat.mul_le_mul_left 1000 (sumWeight_step hp A B C r k)).trans
      have ha' : 1000*(A+k*(A+B+C)) ≤ 69*(v*L^k) := by
        have ha0 : 1000*A+e*(1000*(A+B+C)) ≤ 69*(v*L^e) := by
          apply le_trans _ ha
          exact le_of_eq (by ring)
        apply le_trans _ (grow hL he hk ha0)
        exact le_of_eq (by ring)
      have hb' : 1000*(B+k*B+(C+k)+1) ≤ 69*(v*L^k)*(advance L-2) := by
        have hb0 : 1000*(B+C+1)+e*(1000*(B+1)) ≤ 69*(advance L-2)*(v*L^e) := by
          apply le_trans _ (le_trans hb _)
          · exact le_of_eq (by ring)
          · exact le_of_eq (by ring)
        apply le_trans _ (le_trans (grow hL he hk hb0) _)
        · exact le_of_eq (by ring)
        · exact le_of_eq (by ring)
      apply (terminal (advance_ge L) hR ha' hb').trans
      rw [mul_assoc,mul_assoc v]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left v
        (Nat.mul_le_mul_right r (Nat.pow_le_pow_left hl k))).trans (le_max_right ..))
    · simp only [Bool.and_eq_true] at h1
      obtain ⟨h2,h3⟩ := h1
      rcases eq_or_lt_of_le hk with rfl | he'
      · apply (Nat.mul_le_mul_left 1000 (sumWeight_step hp A B C r e)).trans
        have hx := (ih (advance_ge L) (by decide : 1 ≤ 1) h2).sound (advance_ge L) hR
        apply hx.trans
        rw [mul_assoc v]
        exact Nat.mul_le_mul_left _ (max_le_max le_rfl (Nat.mul_le_mul_left v
          (Nat.mul_le_mul_right r (Nat.pow_le_pow_left hl e))))
      · exact (ih hL (by omega : 1 ≤ e+1) h3).2 p k r hp hl he' hR

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem checked : walk 16 2 1 1 0 2 0 = true := by decide +kernel

end RayErrors

open RayErrors

theorem exceptionCost_bound {g : ℕ} :
    1000 * exceptionCost g ≤ 69 * max 5000 g := by
  have hr : Rough 2 g := fun _ h _ => h.two_le
  have hw := (walk_sound 16 (by decide) (by decide) checked).sound (by decide) hr
  simpa [sumWeight,weight,exceptionCost,add_comm] using hw

theorem bound5000 {n g : ℕ} (hn : 5000 ≤ n) (hg : g < n) :
    exceptionCost g ≤ 7*n/100 := by
  have := exceptionCost_bound (g := g)
  have : max 5000 g ≤ n := max_le hn hg.le
  omega

end
end Conjectures.Erdos272.PairRay
