module

public import Conjectures.Erdos272.PairRayWitness

/-! Counting rows for which the progression union at a fixed pair fails to be a progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

/-- A non-prime-power divisor and two prime-factor counts, per divisor. -/
def exceptionCost (g : ℕ) : ℕ :=
  ∑ u ∈ g.divisors, ((if 2 ≤ u.primeFactors.card then 1 else 0) + 2*u.primeFactors.card)

def holes (F : Family) (x y : ℤ) (r : ℕ) := F.filter fun S => Hole S x y r
def exts (F : Family) (x y : ℤ) (r : ℕ) (b : Bool) :=
  F.filter fun S => ∃ p, Outer S x y r p b

theorem holes_bound (hf : Good F) (hxy : x < y) (r : ℕ) :
    (holes F x y r).card ≤ if 2 ≤ ((y-x).natAbs / r).primeFactors.card then 1 else 0 := by
  split
  · apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs, hS⟩ := mem_filter.mp hs
    obtain ⟨ht, hT⟩ := mem_filter.mp ht
    exact Hole.unique hf hs ht hxy hS hT
  · rename_i hn
    exact Nat.le_zero.mpr (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun ⟨_,h⟩ => hn (mem_filter.mp h).2.many)))

theorem exts_bound (hf : Good F) (hxy : x < y) (r : ℕ) (b : Bool) :
    (exts F x y r b).card ≤ r.primeFactors.card := by
  apply count_cert (fun S p => Outer S x y r p b)
  · intro S hs
    obtain ⟨_,p,hp⟩ := mem_filter.mp hs
    exact ⟨p,hp.prime,hp⟩
  · intro S hs T ht p _ h1 h2
    exact Outer.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 hxy h1 h2

theorem exceptional_lt (hf : Good F) (hx : Star F x) (hy : Star F y) (hxy : x < y) :
    (F.filter fun S => ¬ AP (reach S x y)).card ≤ exceptionCost (y-x).natAbs := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  let C := fun r => holes F x y (g/r) ∪ (exts F x y r false ∪ exts F x y r true)
  refine le_trans (count_cover (B := g.divisors) C ?_) ?_
  · intro S hs
    obtain ⟨hs, hb⟩ := mem_filter.mp hs
    rcases certificates hxy (hx hs) (hy hs) hb with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
    · refine ⟨g/r, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr.dv,hg⟩,
        mem_union_left _ (mem_filter.mpr ⟨hs,?_⟩)⟩
      rw [Nat.div_div_self hr.dv hg]
      exact hr
    · refine ⟨r,Nat.mem_divisors.mpr ⟨hp.dv,hg⟩,mem_union_right _ ?_⟩
      cases b
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,p,hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hs,p,hp⟩)
  · apply sum_le_sum
    intro r hr
    have h := holes_bound hf hxy (g/r)
    rw [show (y-x).natAbs = g from rfl,Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hg] at h
    refine le_trans (card_union_le _ _) (Nat.add_le_add h ?_)
    rw [two_mul]
    exact le_trans (card_union_le _ _)
      (Nat.add_le_add (exts_bound hf hxy r false) (exts_bound hf hxy r true))

/-- At a fixed pair, only a divisor-counted number of rows have a crooked span union. -/
theorem exceptional (hf : Good F) (hx : Star F x) (hy : Star F y) (hne : x ≠ y) :
    (F.filter fun S => ¬ AP (S.filter (Spans S x y))).card ≤ exceptionCost (y-x).natAbs := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact exceptional_lt hf hx hy h
  · change (F.filter fun S => ¬ AP (reach S x y)).card ≤ _
    simp_rw [reach_comm _ x y]
    rw [show (y-x).natAbs = (x-y).natAbs by omega]
    exact exceptional_lt hf hy hx h

end PairRay

end
end Conjectures.Erdos272
