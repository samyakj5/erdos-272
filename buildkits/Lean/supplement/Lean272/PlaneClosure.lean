module

public import Lean272.PlaneUnion
public import Lean272.PlaneDeficit
public import Lean272.PlaneCompletion

/-! Completion of the six-point lines in low60, Lemma lg:plane-price.
The ground set is unchanged. Only the original lines carry the hypotheses
coming from the extremal family. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PlaneClosure
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]
variable {U : Finset α} {F G : Finset (Finset α)}

/-- The incidence data of the completed plane of order five. -/
structure OrderFive (U : Finset α) (G : Finset (Finset α)) : Prop where
  points : U.card = 31
  lines : G.card = 31
  inside : ∀ A ∈ G, A ⊆ U
  size : ∀ A ∈ G, A.card = 6
  meet : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).card = 1
  degree : ∀ x ∈ U, (G.filter fun A => x ∈ A).card = 6
  join : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃! A : Finset α, A ∈ G ∧ x ∈ A ∧ y ∈ A

/-- No assumption about the union size, the upper bound on the number
of lines, or the availability of a degree-five point is needed. -/
theorem exists_completion (hsize : ∀ A ∈ F, A.card = 6)
    (hone : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1)
    (hdeg : ∀ x ∈ F.biUnion id, (F.filter fun A => x ∈ A).card ≤ 6)
    (hlo : 26 ≤ F.card) :
    F.card ≤ 31 ∧ ∃ G : Finset (Finset α), F ⊆ G ∧
      (G \ F).card = 31 - F.card ∧ OrderFive (F.biUnion id) G := by
  have hU := PlaneUnion.card_union_eq_31 hsize hone hdeg hlo
  have hs : ∀ A ∈ F, A ⊆ F.biUnion id := by
    intro A ha x hx
    exact mem_biUnion.mpr ⟨A, ha, hx⟩
  have hhi : F.card ≤ 31 := by
    have h := sum_le_sum hdeg
    rw [PlaneDeficit.degree_sum hs hsize, sum_const, smul_eq_mul, hU] at h
    omega
  obtain ⟨G, hFG, hc, hsub, hn, hi⟩ := PlaneCompletion.complete hU
    (fun {_} s n i lo hi => PlaneDeficit.exists_degree_five hU s n i lo hi)
    hs hsize hone hlo hhi
  have hd := PlaneDeficit.all_degree_six hU hsub hn hi hc
  refine ⟨hhi, G, hFG, ?_, ⟨hU, hc, hsub, hn, hi, hd, ?_⟩⟩
  · rw [card_sdiff_of_subset hFG, hc]
  intro x hx y hy hxy
  exact PlaneCompletion.unique_line hU hsub hn hi hx (hd x hx) hy hxy

/-- Nondegeneracy in the incidence axioms. Four distinct points can be
chosen with no three on any line. -/
theorem OrderFive.quadrangle (h : OrderFive U G) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (∀ A ∈ G, a ∈ A → b ∈ A → c ∉ A) ∧
      (∀ A ∈ G, a ∈ A → b ∈ A → d ∉ A) ∧
      (∀ A ∈ G, a ∈ A → c ∈ A → d ∉ A) ∧
      (∀ A ∈ G, b ∈ A → c ∈ A → d ∉ A) := by
  have outside (S : Finset α) (hs : S.card < 31) : ∃ x ∈ U, x ∉ S := by
    by_contra! hn
    have hsub : U ⊆ S := by
      intro x hx
      exact hn x hx
    exact hs.not_ge (h.points ▸ card_le_card hsub)
  have avoid {x y z : α} {L : Finset α} (hl : L ∈ G) (hx : x ∈ L)
      (hy : y ∈ L) (hxy : x ≠ y) (hz : z ∉ L) :
      ∀ A ∈ G, x ∈ A → y ∈ A → z ∉ A := by
    intro A ha hxa hya
    obtain ⟨_, _, hu⟩ := h.join x (h.inside L hl hx) y (h.inside L hl hy) hxy
    have he : A = L := (hu A ⟨ha, hxa, hya⟩).trans (hu L ⟨hl, hx, hy⟩).symm
    rw [he]
    exact hz
  obtain ⟨L, hl⟩ := card_pos.mp (show 0 < G.card by rw [h.lines]; decide)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < L.card by rw [h.size L hl]; decide)
  have hau := h.inside L hl ha
  have hbu := h.inside L hl hb
  obtain ⟨c, hc, hcl⟩ := outside L (by rw [h.size L hl]; decide)
  have hac : a ≠ c := fun e => hcl (e ▸ ha)
  have hbc : b ≠ c := fun e => hcl (e ▸ hb)
  obtain ⟨M, ⟨hm, ham, hcm⟩, _⟩ := h.join a hau c hc hac
  obtain ⟨N, ⟨hn, hbn, hcn⟩, _⟩ := h.join b hbu c hc hbc
  have hs : (L ∪ M ∪ N).card < 31 := by
    have h₁ := card_union_le L M
    have h₂ := card_union_le (L ∪ M) N
    rw [h.size L hl, h.size M hm] at h₁
    rw [h.size N hn] at h₂
    omega
  obtain ⟨d, hd, hdn⟩ := outside (L ∪ M ∪ N) hs
  have hdl : d ∉ L := fun t => hdn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl t))))
  have hdm : d ∉ M := fun t => hdn (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr t))))
  have hdN : d ∉ N := fun t => hdn (mem_union.mpr (Or.inr t))
  exact ⟨a, hau, b, hbu, c, hc, d, hd, hab, hac, (fun e => hdl (e ▸ ha)), hbc,
    (fun e => hdl (e ▸ hb)), (fun e => hdm (e ▸ hcm)),
    avoid hl ha hb hab hcl, avoid hl ha hb hab hdl,
    avoid hm ham hcm hac hdm, avoid hn hbn hcn hbc hdN⟩

end Conjectures.Erdos272.Middle.PlaneClosure
