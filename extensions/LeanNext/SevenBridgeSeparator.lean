module

public import LeanNext.SevenBridgeHidden
public import LeanNext.GramBridgeSeparator
public import Conjectures.Erdos272.PineProbe

/-!
Small core steps in Proposition lg:seven. Every row charged to a
failed separator is counted once via the fan bound and once via
the two-sided incidence bound. The remaining rows have at most
three visible terms and pay the centered interval bound.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset ShortBound Holes CloseRows
open scoped Classical BigOperators
noncomputable section

variable {n k d m b v : ℕ} {A G H : Family} {Z V : Block} {a : ℤ}

theorem failed_hits (h : Batch n k 2 d Z H) (base : Hit.Base H b)
    (pay : ∀ S ∈ H, ∃ x ∈ V, x ∈ fringe S) (cap : V.card ≤ v) :
    H.card ≤ min (2*b*v) (Pine.units k 2*v+16*b) := by
  have fan := Hit.witness_fan h base
  apply le_min
  · rw [mul_comm]
    apply le_trans _ (Nat.mul_le_mul_right _ cap)
    apply count_cover_le (fans H) _ _ (fun x _ => fan x)
    intro S hs
    obtain ⟨x,hx,sx⟩ := pay S hs
    exact ⟨x,hx,mem_filter.mpr ⟨hs,sx⟩⟩
  have fee := Pine.counting h pay fan
  have mono := Nat.mul_le_mul_left (Pine.units k 2) cap
  omega

theorem low_step (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (base : Hit.Base H b) (low : 8 ≤ k)
    (gap : (exterior n A).card < (k-6)*d ∨ Hides n d m A)
    (fail : (GramBridge.failed n d A a).card ≤ v) :
    H.card ≤ min (2*b*v) (Pine.units k 2*v+16*b) +
      (if (exterior n A).card < (k-6)*d then 0 else m*((exterior n A).card/(k-5))) := by
  by_cases sm : (exterior n A).card < (k-6)*d
  · rw [ite_eq_left sm,add_zero]
    exact failed_hits h base (fun _ hs => GramBridge.separated l h sub sm hs) fail
  rw [ite_eq_right sm]
  let p := fun S : Block => ∃ x ∈ GramBridge.failed n d A a, x ∈ fringe S
  let U := H.filter p
  let T := H.filter fun S => ¬ p S
  have su : U ⊆ H := filter_subset ..
  have st : T ⊆ H := filter_subset ..
  have small : ∀ S ∈ T, (core S ∩ region A).card ≤ 3 := by
    intro S hs
    have no : ¬ p S := (mem_filter.mp hs).2
    by_contra! large
    exact no (GramBridge.separated_visible l h sub (st hs) large)
  have visible := failed_hits (h.sub su) (base.sub su) (fun _ hs => (mem_filter.mp hs).2) fail
  have other := hidden l (h.sub st) (st.trans sub) low small (gap.resolve_left sm)
  have partition : U.card + T.card = H.card := card_filter_add_card_filter_not _
  exact partition.ge.trans (Nat.add_le_add visible other)

end
end Conjectures.Erdos272.Middle.SevenBridge
