module

public import Conjectures.Erdos272.ReserveGridAllocation
public import Conjectures.Erdos272.ReserveGridMixed

/-! Weighted rooted count when each avoider has size at least h. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace Dominant

variable {A R U h n D : ℕ}

variable {F : Family} {c : ℤ}

open ReserveGrid

theorem limited (hb : Inside n F) (hmin : ∀ S ∈ avoids F c, h ≤ S.card)
    (hh : 0 < h-1) : Limited F c ((n-1)/(h-1)) := by
  intro S hs
  obtain ⟨hr,ha⟩ := mem_avoids.mp hs
  obtain ⟨hs,ap,-⟩ := mem_regular.mp hr
  have hw := (ap.line.bounds (hb hs)).2.2
  have h1 := hmin _ (mem_avoids.mpr ⟨hs,ha⟩)
  have h2 := Nat.mul_le_mul_right (step S) (Nat.sub_le_sub_right h1 1)
  rw [Nat.le_div_iff_mul_le hh,Nat.mul_comm]
  omega

theorem weighted_rate {k : ℕ}
    (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 5000 ≤ n)
    (hmin : ∀ S ∈ avoids F c, h ≤ S.card)
    (hp : ∃ u : ℕ → ℕ, (∀ d ∈ Icc 1 n, RootedEstimate n d (u d)) ∧
      ∑ d ∈ Icc 1 n, u d ≤ k*n)
    (hh : 2*n < 25*h) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + k*n + 36*n*((n-1)/(h-1)) := by
  obtain ⟨u,hpure,hs⟩ := hp
  have hh' : 0 < h-1 := by omega
  have ht : (n-1)/(h-1) ≤ 12 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
  have h1 := allocation (v := fun _ => 36*n) hf hb hc hn ht
    (limited hb hmin hh') hpure (fun _ hd => mixed_sharp hn (mem_Icc.mp hd).1)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm _ (36*n)] at h1
  omega

theorem weighted
    (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 5000 ≤ n)
    (hmin : ∀ S ∈ avoids F c, h ≤ S.card)
    (hp : ∃ u : ℕ → ℕ, (∀ d ∈ Icc 1 n, RootedEstimate n d (u d)) ∧
      ∑ d ∈ Icc 1 n, u d ≤ 20*n) (hh : 2*n < 25*h) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + 20*n + 36*n*((n-1)/(h-1)) :=
  weighted_rate hf hb hc hn hmin hp hh

end Dominant

end
end Conjectures.Erdos272
