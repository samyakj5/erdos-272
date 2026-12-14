module

public import Conjectures.Erdos272.CoprimeWeighted

/-! Assignment and payment of one aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n b t cost fee : ℕ} {F : Family} {c : ℤ}

namespace Plane

theorem elig24 : Eligible 24 8400 := by norm_num [Eligible,rate,rho]

theorem full_price {l r : ℕ} {U : Pool} (hg : Grid U l r) (hc : Checked n) (hm : l+r ≤ n) :
    24*U.card ≤ 20*(bills U l r).card + 8400 := by
  have h1 := parabola elig24 ((l:ℚ)+r)
  have h2 := root_lower hc hm
  have he : (sift (pairs (marks l r))).card = (prim l r).card := rfl
  rw [he,marks_card] at h2
  unfold rate at h1
  push_cast at h1 h2
  have ht : 24*((box l r).card:ℚ) ≤ 20*(prim l r).card+8400 := by
    rw [card_box]
    push_cast
    linarith only [h1,h2,sq_nonneg ((l:ℚ)-r),
      show (0:ℚ) ≤ l from Nat.cast_nonneg _,show (0:ℚ) ≤ r from Nat.cast_nonneg _]
  have hv : 24*(box l r).card ≤ 20*(prim l r).card+8400 := by exact_mod_cast ht
  have hu' := hg.refill
  have hh := card_le_card hg.cells
  omega


end Plane

theorem aligned_full (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (_hn : 3 ≤ n) (hu : n ≤ 574) (ha : Aligned F c 1) (hr : Right F c) :
    ∃ (K : Pool) (A : Family), Slot n F c 1 K A ∧
      24*(byStep (regular F) 1).card + 20*A.card ≤
        20*K.card + 8400 := by
  have hd : 0 < (1:ℕ) := by decide
  obtain ⟨l,r,hg,hw⟩ := root_bounds hb hc 1
  have cr := (roots_slice F c 1).count
  have cv := ha.card_visitors
  have ct := visitors_roots F c 1
  by_cases hv : (visitors F c 1).Nonempty
  · obtain ⟨α,p,q,β,h⟩ := ha.window hf hr hv
    refine ⟨_,_,mixed_slot hf hb hc hd ha h l r,?_⟩

    rw [card_image_of_injective _ (pair_inj c hd),joint]
    have he := ha.width hb hc h
    have hfr : Frame _ _ _ _ _ _ _ _ := ⟨h,hg,ha.reach hf h⟩
    have hrate := Plane.extreme_payment hfr Plane.checked Plane.elig24 (by omega) (by simp at he;omega) (by decide)
    have htrap := trapped_le hf hd h c
    omega
  · refine ⟨_,_,pure_slot hf hb c hd l r,?_⟩
    have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
    rw [card_image_of_injective _ (pair_inj c hd),card_empty]
    rcases hg with hg | ⟨hg,-⟩
    · have hrate := Plane.full_price hg Plane.checked (by omega)
      omega
    · rw [hg,card_empty] at cr
      omega

end ReserveGrid

end
end Conjectures.Erdos272



