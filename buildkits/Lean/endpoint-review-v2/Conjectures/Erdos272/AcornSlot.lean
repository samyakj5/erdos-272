module

public import Conjectures.Erdos272.AcornMixed
public import Conjectures.Erdos272.AcornPure

/-! Assignment and payment of one aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n b t cost fee : ℕ} {F : Family} {c : ℤ}

theorem aligned_acorn (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 3 ≤ n) (hu : n ≤ 999) (ha : Aligned F c 1) (hr : Right F c) :
    ∃ (K : Pool) (A : Family), Slot n F c 1 K A ∧
      22*(byStep (regular F) 1).card + 20*A.card ≤
        20*K.card + 16500 := by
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
    have hrate := hfr.acorn_paid hu (d:=1) hd (m:=n) (by omega) hn (by omega) (by simp at he;omega)
    have htrap := trapped_le hf hd h c
    omega
  · refine ⟨_,_,pure_slot hf hb c hd l r,?_⟩
    have he := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hv)
    rw [card_image_of_injective _ (pair_inj c hd),card_empty]
    rcases hg with hg | ⟨hg,-⟩
    · have hrate := Refined.Acorn.pure hg hn hu (by omega)
      omega
    · rw [hg,card_empty] at cr
      omega

end ReserveGrid

end
end Conjectures.Erdos272

