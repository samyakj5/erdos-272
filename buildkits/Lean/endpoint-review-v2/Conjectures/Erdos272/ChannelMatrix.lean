module

public import Conjectures.Erdos272.ChannelBalance

/-! A finite nonnegative combination of the slot and chain inequalities. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


variable {w : Block → Slot → Block} {i : Slot} {A : Block}
def high (i : Slot) := i.1
def low (i : Slot) := i.1/i.2

theorem upper (hi : i ∈ slots g) : high i ∈ g.divisors := (mem_slots.mp hi).1

theorem lower (hi : i ∈ slots g) : low i ∈ g.divisors := by
  obtain ⟨hu,hp⟩ := mem_slots.mp hi
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
    (Nat.dvd_of_mem_divisors hu),(Nat.mem_divisors.mp hu).2⟩

structure Cut where
  w : ℕ
  C : Finset Slot
  R : Finset ℕ

def covered (cuts : List Cut) (i : Slot) : ℕ :=
  (cuts.map (fun c => if i ∈ c.C then c.w else 0)).sum
def used (cuts : List Cut) (u : ℕ) : ℕ :=
  (cuts.map (fun c => if u ∈ c.R then c.w else 0)).sum

def fiber (g : ℕ) (f : Slot → ℕ) (a : Slot → ℕ) (u : ℕ) :=
  ∑ i ∈ slots g, if f i=u then a i else 0

theorem transport (f : Slot → ℕ) (hf : ∀ {i}, i ∈ slots g → f i ∈ g.divisors)
    (a : Slot → ℕ) (v : ℕ → ℕ) :
    (∑ u ∈ g.divisors, fiber g f a u * v u) = ∑ i ∈ slots g, a i * v (f i) := by
  unfold fiber
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul,hf hi,eq_comm]

theorem cutting (E : Slot → ℕ) (Q : ℕ → ℕ)
    (hc : ∀ C R, Chain g C R → (∑ i ∈ C, E i) ≤ ∑ u ∈ R, Q u)
    (cuts : List Cut) (h : ∀ c ∈ cuts, Chain g c.C c.R) :
    ∑ i ∈ slots g, covered cuts i * E i ≤ ∑ u ∈ g.divisors, used cuts u * Q u := by
  induction cuts with
  | nil => simp [covered,used]
  | cons c cs ih =>
    have hv := h c (by simp)
    have hp := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    have ht := Nat.mul_le_mul_left c.w (hc c.C c.R hv)
    simp only [covered,used,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at hp ⊢
    apply Nat.add_le_add _ hp
    simpa only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr hv.1,inter_eq_right.mpr hv.2.1,← mul_sum] using ht

structure Plan where
  scale : ℕ
  lim : Slot → ℕ
  debt : Slot → ℕ
  carry : Slot → ℕ
  cuts : List Cut

def Plan.out (P : Plan) (m t g : ℕ) (i : Slot) := P.lim i * room m t g i + P.debt i * bump t i
def Plan.bill (P : Plan) (m t g u : ℕ) :=
  fiber g high (P.out m t g) u + fiber g low P.carry u -
    (fiber g high P.carry u + seats u*P.scale)

def Plan.Valid (P : Plan) (t g : ℕ) : Prop :=
  (∀ c ∈ P.cuts, Chain g c.C c.R) ∧
  (∀ i ∈ slots g, P.scale ≤ P.lim i + P.debt i + covered P.cuts i) ∧
  (∀ u ∈ g.divisors, fiber g low P.debt u + used P.cuts u ≤ P.scale ∧
    (2 ≤ u.primeFactors.card → t*P.scale ≤ fiber g high P.carry u))

instance (P : Plan) (t g : ℕ) : Decidable (P.Valid t g) := by
  unfold Plan.Valid
  infer_instance

structure Ledger (m t g : ℕ) (E : Slot → ℕ) (Q U B : ℕ → ℕ) : Prop where
  chain : ∀ C R, Chain g C R → (∑ i ∈ C, E i) ≤ ∑ u ∈ R, Q u
  one : ∀ u, U u ≤ 1
  holes : ∀ u, B u ≠ 0 → 2 ≤ u.primeFactors.card
  link : ∀ i ∈ slots g, U (high i) + B (high i) ≤ U (low i)
  limited : ∀ i ∈ slots g, E i ≤ room m t g i * U (high i)
  credit : ∀ i ∈ slots g, E i ≤ bump t i * U (high i) + Q (low i)


variable {E : Slot → ℕ} {Q U B : ℕ → ℕ} {P : Plan}

theorem Ledger.spent (l : Ledger m t g E Q U B) (hp : P.Valid t g) :
    P.scale*(∑ i ∈ slots g, E i) ≤
      (∑ u ∈ g.divisors, fiber g high (P.out m t g) u * U u) +
      P.scale*(∑ u ∈ g.divisors, Q u) := by
  have h₁ := cutting E Q l.chain P.cuts hp.1
  have h₂ (i) (hi : i ∈ slots g) : P.scale*E i ≤ P.out m t g i*U (high i) +
      P.debt i*Q (low i) + covered P.cuts i*E i := by
    have h := Nat.mul_le_mul_right (E i) (hp.2.1 i hi)
    unfold Plan.out
    nlinarith only [h,Nat.mul_le_mul_left (P.lim i) (l.limited i hi),
      Nat.mul_le_mul_left (P.debt i) (l.credit i hi)]
  have h₃ := sum_le_sum h₂
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h₃
  have h₄ := sum_le_sum (s:=g.divisors) (fun u hu => Nat.mul_le_mul_right (Q u) (hp.2.2 u hu).1)
  simp_rw [add_mul] at h₄
  rw [sum_add_distrib,← mul_sum,transport low lower] at h₄
  rw [transport high upper]
  omega

theorem Ledger.balance (l : Ledger m t g E Q U B) (hp : P.Valid t g) :
    (∑ u ∈ g.divisors, fiber g high (P.out m t g) u * U u) +
      P.scale*(∑ u ∈ g.divisors, t*B u) ≤
    (∑ u ∈ g.divisors, P.bill m t g u) + P.scale*(∑ u ∈ g.divisors, seats u * U u) := by
  have h₁ := sum_le_sum (s:=slots g) (fun i hi => Nat.mul_le_mul_left (P.carry i) (l.link i hi))
  simp_rw [mul_add] at h₁
  rw [sum_add_distrib,← transport high upper,← transport high upper,← transport low lower] at h₁
  have h₂ (u) (hu : u ∈ g.divisors) :
      fiber g high (P.out m t g) u * U u + fiber g low P.carry u * U u + P.scale*(t*B u) ≤
      P.bill m t g u + P.scale*(seats u*U u) + fiber g high P.carry u * U u +
        fiber g high P.carry u * B u := by
    have he : P.scale*t*B u ≤ fiber g high P.carry u * B u := by
      by_cases h : B u=0
      · simp [h]
      rw [mul_comm P.scale]
      exact Nat.mul_le_mul_right _ ((hp.2.2 u hu).2 (l.holes u h))
    have ha : fiber g high (P.out m t g) u + fiber g low P.carry u ≤
        P.bill m t g u + (fiber g high P.carry u + seats u*P.scale) := by
      unfold Plan.bill; omega
    nlinarith only [he,Nat.mul_le_mul_right (U u) ha,
      Nat.mul_le_mul_left (P.bill m t g u) (l.one u)]
  have h₃ := sum_le_sum h₂
  simp only [sum_add_distrib, ← mul_sum] at h₃ ⊢
  omega


def Plan.Proves (P : Plan) (m t g y : ℕ) : Prop :=
  P.Valid t g ∧ (∑ u ∈ g.divisors, P.bill m t g u) < P.scale * (y+1)

instance (P : Plan) (m t g y : ℕ) : Decidable (P.Proves m t g y) := by
  unfold Plan.Proves
  infer_instance

theorem Ledger.bound {y : ℕ} (l : Ledger m t g E Q U B) (hp : P.Proves m t g y) :
    (∑ i ∈ slots g, E i) + (∑ u ∈ g.divisors, t*B u) ≤
      (∑ u ∈ g.divisors, seats u * U u) + (∑ u ∈ g.divisors, Q u) + y := by
  have h₁ := l.spent hp.1
  have h₂ := l.balance hp.1
  have h₃ := hp.2
  by_contra! hno
  have ht := Nat.mul_le_mul_left P.scale hno
  simp only [Nat.succ_eq_add_one,mul_add,mul_one] at ht h₃
  omega

end PairRay.Channel

end
end Conjectures.Erdos272
