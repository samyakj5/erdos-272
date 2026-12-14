module

public import Conjectures.Erdos272.TrestlePack

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.SealGeometry
open Holes CloseRows Atoll Trestle
open scoped Classical
set_option maxHeartbeats 1000000
variable {n d e s k t q i j N M Δ H u α β g : ℕ} {x y z w a b c r : ℤ}
  {A F G : Family} {S T Z V U P Q I J K : Block}

/- A marked gap contains a fringe point. Even gaps witnessed by different
   members must spend distinct fringe points. -/
def marked (d s : ℕ) (S : Block) (x : ℤ) : Prop :=
  refines s d = true ∧ ∃ w ∈ fringe S, x < w ∧ w < x+d

theorem mark (h : Batch n k s d Z F) (hs : S ∈ F)
    (hp : AP P) (hb : P ⊆ S) (hz : z ∈ fringe S) (hz' : z ∈ P)
    (hx : x ∈ core S) (hx' : x ∈ P) (hy : x+d ∈ P) : marked d s S x := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨hr,_,hl⟩ := broken (core_longest (h.ne hs)) (h.line hs) he hb hx hx' hy hz hz' (h.count hs)
  have hv := h.step_pos
  have hw := he.pos
  have hm := he.next hx' hy (by omega)
  refine ⟨hr,x+e,mem_sdiff.mpr ⟨hb hm,?_⟩,by omega,by omega⟩
  intro ht
  have := (h.line hs).sep hx ht (by omega)
  omega

theorem marks (h : Batch n k s d Z F) (hs : S ∈ F)
    (hv : V ⊆ core S) (hm : ∀ x ∈ V, marked d s S x) :
    V.card ≤ pen s d := by
  by_cases hi : V.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hi]
  obtain ⟨x,hx⟩ := hi
  have := (hm x hx).1
  rw [pen,ite_eq_left this]
  apply le_trans _ (show (fringe S).card ≤ s from h.count hs)
  have hh : ∀ x ∈ V, ∃ w ∈ fringe S, x < w ∧ w < x+d := fun x h => (hm x h).2
  choose! p hp hw using hh
  apply count_inj p (fun x hi => hp x hi)
  intro i hi j hj he
  have h₁ := hw i hi
  have h₂ := hw j hj
  rcases lt_trichotomy i j with hl|hl|hl
  · have := (h.line hs).sep (hv hi) (hv hj) hl
    omega
  · exact hl
  have := (h.line hs).sep (hv hj) (hv hi) hl
  omega

theorem pack (h : Line P d) (ht : T ⊆ P)
    (hw : a+d ≤ b) (hi : ∀ x ∈ T, a < x ∧ x < b) :
    (T.card:ℤ)*d + 2 ≤ b-a+d := by
  have hd := h.pos
  have hp : T.card*d ≤ (Icc (a+2-d) (b-1)).card := by
    apply count_pack (fun x : ℤ => Ioc (x-d) x)
    · intro x hx w hw
      obtain ⟨h₁,h₂⟩ := hi x hx
      obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hw
      apply mem_Icc.mpr
      omega
    · intro x hx y hy z hz hz'
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
      obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hz'
      rcases lt_trichotomy x y with hl|hl|hl
      · have := h.sep (ht hx) (ht hy) hl
        omega
      · exact hl
      have := h.sep (ht hy) (ht hx) hl
      omega
    · intro x _
      rw [Int.card_Ioc]
      omega
  rw [Int.card_Icc] at hp
  have hx : (↑(T.card*d):ℤ) = (T.card:ℤ)*d := by push_cast; rfl
  omega

theorem count (h : Batch n k s d Z F) (hs : S ∈ F)
    (hw : a+d ≤ b) (hbd : b-a+e ≤ g+d)
    (hh : ∀ x ∈ core S, x+d ∈ core S → ¬ marked d s S x → a < x ∧ x < b) :
    (k-s-1)*d+e+2 ≤ g+(pen s d+2)*d := by
  let C := (core S).erase (hi (core S))
  let V := C.filter (marked d s S)
  let T := C.filter (fun x => ¬marked d s S x)
  have hp := h.line hs
  have hv : V.card ≤ pen s d := marks h hs ((filter_subset ..).trans (erase_subset ..))
    (fun _ hv => (mem_filter.mp hv).2)
  have ht := pack hp (show T ⊆ core S from (filter_subset ..).trans (erase_subset ..)) hw
    (fun x hx => by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨h₃,h₄⟩ := mem_erase.mp h₁
      exact hh x h₄ (hp.next h₄ (hi_mem hp.ne) (lt_of_le_of_ne (le_hi h₄) h₃)) h₂)
  have hc : k-s-1 ≤ T.card+V.card := by
    have he : V.card+T.card=C.card := card_filter_add_card_filter_not ..
    have hr : C.card+1=(core S).card := card_erase_add_one (hi_mem hp.ne)
    have := core_card S
    have := h.size hs
    have : (fringe S).card ≤ s := h.count hs
    omega
  have hc' := Nat.mul_le_mul_right d (hc.trans (Nat.add_le_add_left hv _))
  rw [add_mul] at hc'
  rw [add_mul (pen s d)]
  zify at hc' ⊢
  omega

end ShortBound.SealGeometry
end
end Conjectures.Erdos272
