module

public import Conjectures.Erdos272.CliffOuter

/-! Sum the capped extensions over the available steps without paying twice for a missing ray. -/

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

def single (n k t : ℕ) (S : Block) (x y : ℤ) (r p : ℕ) :=
  (if holeFlag k ((y-x).natAbs/r) p ∧ Hole S x y (r/p) then t else 0) +
  min t (tails n S x y r p)

theorem cap_sum {ι : Type} (t : ℕ) (s : Finset ι) (f : ι → ℕ) :
    min t (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min t (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    omega

theorem covered (hxy : x < y) (hx : x ∈ S) (hy : y ∈ S) (hs : S ⊆ board n)
    (hk : rank S x y < k) :
    loss S x y t ≤ ∑ r ∈ Rank.orders k x y, ∑ p ∈ r.primeFactors, single n k t S x y r p := by
  by_cases hv : ∀ e, joins S x y e → base S x y ∣ e
  · let U := (Rank.orders k x y).sigma Nat.primeFactors
    have h₁ : (extra S x y).card ≤ ∑ i ∈ U, tails n S x y i.1 i.2 := by
      apply le_trans _ (sum_le_sum (s:=U) (fun i hi => trail_card n S x y
        (Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp hi).1).1) i.2))
      apply count_cover
      intro z hz
      obtain ⟨r,hr,p,hp,ht⟩ := outer_point hxy hx hy hs hv hk hz
      exact ⟨⟨r,p⟩,mem_sigma.mpr ⟨hr,hp⟩,ht⟩
    have h₂ := (min_le_min (le_refl t) h₁).trans (cap_sum _ _ _)
    unfold U at h₂
    rw [sum_sigma] at h₂
    exact h₂.trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.le_add_left ..)
  push Not at hv
  obtain ⟨e,he,hn⟩ := hv
  obtain ⟨d,hd⟩ := hole_exists hxy (joined hx hy) he hn
  obtain ⟨r,hr,p,hp,hh,hf⟩ := holeSlot hxy hd hk
  refine le_trans ?_ (single_le_sum (f:=fun u =>
    ∑ q ∈ u.primeFactors, single n k t S x y u q) (fun _ _ => Nat.zero_le _) hr)
  refine le_trans ?_ (single_le_sum (f:=single n k t S x y r) (fun _ _ => Nat.zero_le _) hp)
  exact (min_le_left ..).trans ((le_of_eq (ite_eq_left (show
    holeFlag k ((y-x).natAbs/r) p ∧ Hole S x y (r/p) from ⟨hf,hh⟩)).symm).trans (Nat.le_add_right ..))

def cost (k t i l h p : ℕ) :=
  max (if holeFlag k i p then t else 0)
    (if i*p < k then min t l + min t h else 0)

theorem turn {b : Bool} (hf : Good G) (hxy : x < y) (v : ℕ) :
    (∑ S ∈ G, if Outer S x y r p b then v else 0) ≤ v := by
  have h₁ : (G.filter fun S => Outer S x y r p b).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    exact Outer.unique hf hs ht hxy hS hT
  rw [← sum_filter,sum_const,smul_eq_mul]
  simpa using Nat.mul_le_mul_right v h₁

theorem charged (hf : Good G) (hxy : x < y) (hk : ∀ S ∈ G, rank S x y < k) :
    (∑ S ∈ G, single n k t S x y r p) ≤
      cost k t ((y-x).natAbs/r) (left r x) (right n r y) p := by
  unfold single cost
  rw [sum_add_distrib]
  by_cases hp : (holes G x y (r/p)).Nonempty
  · obtain ⟨T,ht⟩ := hp
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    have h₁ : (∑ S ∈ G, min t (tails n S x y r p)) = 0 := by
      apply sum_eq_zero
      intro S hs
      have no (b : Bool) : ¬ Outer S x y r p b :=
        fun he => SharpClip.no_join hf ht hs hxy hT he.inner
      simp only [tails,ite_eq_right (no _),add_zero,Nat.min_zero]
    rw [h₁,add_zero]
    apply le_trans _ (le_max_left ..)
    by_cases hh : holeFlag k ((y-x).natAbs/r) p
    · simp_rw [hh,true_and,ite_true]
      have he : (holes G x y (r/p)).card ≤ 1 := by
        have := holes_bound hf hxy (r/p)
        split at this <;> omega
      rw [← sum_filter,sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right t he).trans_eq (one_mul t)
    simp [hh]
  have h₁ : (∑ S ∈ G, if holeFlag k ((y-x).natAbs/r) p ∧ Hole S x y (r/p) then t else 0) = 0 := by
    apply sum_eq_zero
    intro S hs
    exact ite_eq_right fun h => hp ⟨S,mem_filter.mpr ⟨hs,h.2⟩⟩
  rw [h₁,zero_add]
  apply le_trans _ (le_max_right ..)
  split
  · have he := Nat.add_le_add (turn (r:=r) (p:=p) (b:=false) hf hxy (min t (left r x)))
      (turn (r:=r) (p:=p) (b:=true) hf hxy (min t (right n r y)))
    rw [← sum_add_distrib] at he
    refine (sum_le_sum ?_).trans he
    intro S hs
    unfold tails
    split_ifs <;> omega
  next hg =>
    apply le_of_eq
    apply sum_eq_zero
    intro S hs
    have no (b : Bool) : ¬ Outer S x y r p b :=
      fun he => hg ((RankPrime.order_outer hxy he).trans_lt (hk S hs))
    simp [tails,no]

end PairRay.Cliff

end
end Conjectures.Erdos272
