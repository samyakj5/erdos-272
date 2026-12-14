module

public import Conjectures.Erdos272.ReduceMomentDegrees

/-! Save the ordered missing pairs incident to the neighbors of a fixed root. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

theorem Atlas.across (h : Atlas n A a) (hx : x ∈ region A) (hy : y ∈ region A)
    (hb : Blank A x y) : (x < a ∧ a < y) ∨ (y < a ∧ a < x) := by
  rcases le_total x y with ht|ht
  · exact .inl (h.straddle (p:=(x,y)) (mem_holes.mpr ⟨hx,hy,ht,hb⟩))
  exact .inr (h.straddle (p:=(y,x)) (mem_holes.mpr ⟨hy,hx,ht,hb.swap⟩))

theorem Atlas.triangle_free (h : Atlas n A a) (hx : x ∈ region A)
    (hy : y ∈ adjacent A x) (hz : z ∈ adjacent A x) : ¬Blank A y z := by
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  intro h'
  have := h.across hx hy hy'
  have := h.across hx hz hz'
  have := h.across hy hz h'
  omega

def leftHidden (A : Family) (x : ℤ) : Pool :=
  (graph A).filter fun p => p.1 ∈ adjacent A x
def rightHidden (A : Family) (x : ℤ) : Pool :=
  (graph A).filter fun p => p.2 ∈ adjacent A x

def around (A : Family) (x : ℤ) : ℕ :=
  ∑ y ∈ adjacent A x, deg A y

theorem left_count (A : Family) (x : ℤ) :
    (leftHidden A x).card = around A x := by
  have he : leftHidden A x =
      ((adjacent A x) ×ˢ region A).filter (fun p => Blank A p.1 p.2) := by
    ext p
    simp only [leftHidden,mem_filter,mem_graph,mem_product,adjacent]
    tauto
  have hm (R : Pool) : R.card = ∑ _ ∈ R, (1:ℕ) := by simp
  rw [he,hm,sum_filter,sum_product]
  apply sum_congr rfl
  intro y _
  simp [deg,adjacent]

theorem right_count (A : Family) (x : ℤ) :
    (rightHidden A x).card = around A x := by
  rw [← left_count]
  have he := graph_flip A (fun p => if p.1 ∈ adjacent A x then 1 else 0)
  simpa only [rightHidden,leftHidden,Prod.fst_swap,sum_boole,Nat.cast_id] using he

theorem around_sum (A : Family) :
    ∑ x ∈ region A, around A x = ∑ x ∈ region A, (deg A x)^2 := by
  have he := graph_flip A (fun p => deg A p.1)
  rw [graph_sum,graph_sum] at he
  simpa only [Prod.fst_swap,around,sum_const,smul_eq_mul,sq,deg] using he

theorem Atlas.exposed_around (h : Atlas n A a) (hx : x ∈ region A) :
    (exposed n A x).card + (visible A x).card^2 + 2*around A x ≤
      n^2 + (graph A).card := by
  have hs := (visible_sub A x).trans h.sub
  let K := leftHidden A x ∪ rightHidden A x
  have hl : K ⊆ graph A := union_subset (filter_subset ..) (filter_subset ..)
  have hd : Disjoint (leftHidden A x) (rightHidden A x) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact h.triangle_free hx hl (mem_filter.mp hq).2 (mem_graph.mp hp).2.2
  have hK : K.card = 2*around A x := by
    unfold K
    rw [card_union_of_disjoint hd,left_count,right_count,two_mul]
  have hb : (exposed n A x).card ≤ (graph A \ K).card +
      (board n ×ˢ board n \ visible A x ×ˢ visible A x).card := by
    apply count_union
    intro p hp
    by_cases hw : p ∈ visible A x ×ˢ visible A x
    · obtain ⟨hl,hr⟩ := mem_product.mp hw
      left
      refine mem_sdiff.mpr ⟨h.exposed_edge hp hl hr,?_⟩
      intro he
      exact (mem_union.mp he).elim (fun hi => (mem_sdiff.mp hl).2 (mem_filter.mp hi).2)
        (fun hi => (mem_sdiff.mp hr).2 (mem_filter.mp hi).2)
    exact .inr (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hw⟩)
  have ht := card_sdiff_add_card_eq_card (product_subset_product hs hs)
  rw [card_product,card_product,card_board,← sq,← sq] at ht
  have hk := card_sdiff_add_card_eq_card hl
  omega

end Holes


end
end Conjectures.Erdos272
