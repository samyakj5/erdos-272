module

public import Conjectures.Erdos272.ReserveGridBill
public import Conjectures.Erdos272.ReserveGridOrientation

/-! Payment of all regular members and rooted crooked members. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {F : Family} {n t : ℕ} {c : ℤ}

theorem balance (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 551 ≤ n) (ht : t ≤ 12) (hA : Limited F c t) : Balance n F c := by
  have ha := allowed_blocks F c
  have h1 := bill_mass hf hb ht (by omega) hA
  have h2 := zone_sum ha hc
  have h3 := double_sum ha hc
  have h4 := quota_sum ha hc
  have h5 := Nat.mul_le_mul_left (denom^2) (bonferroni n c (blocks F c))
  have h6 := Nat.mul_le_mul_left (n-1) (ha.compare (n := n-1) (by omega))
  unfold income expense linearMass at h6
  unfold Balance
  apply (Nat.le_of_mul_le_mul_left _ (show 0 < 4*denom^2 by decide))
  linarith only [h1,h2,h3,h4,h5,h6]

theorem allocation {u v : ℕ → ℕ}
    (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 5000 ≤ n)
    (ht : t ≤ 12) (hA : Limited F c t)
    (pure : ∀ d ∈ Icc 1 n, RootedEstimate n d (u d))
    (mixed : ∀ d ∈ Icc 1 t, MixedEstimate n d (v d)) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + (∑ d ∈ Icc 1 n, u d) + ∑ d ∈ Icc 1 t, v d :=
  allocate_both hf hb hc ht (by omega) hA pure mixed
    (fun _ _ hf' hb' hc' => balance hf' hb' hc' (by omega) ht)

end ReserveGrid

end
end Conjectures.Erdos272
