module

public import Conjectures.Erdos272.LostTriples

/-! The undirected graph of missing pairs inside the region. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical

namespace Holes

variable {n : ℕ} {A : Family} {a x y z : ℤ} {p : Pair}

def graph (A : Family) : Pool :=
  ((region A) ×ˢ (region A)).filter (fun p => Blank A p.1 p.2)

def adjacent (A : Family) (x : ℤ) : Block :=
  (region A).filter (fun y => Blank A x y)

def deg (A : Family) (x : ℤ) : ℕ := (adjacent A x).card

theorem mem_graph : p ∈ graph A ↔ p.1 ∈ region A ∧ p.2 ∈ region A ∧ Blank A p.1 p.2 := by
  simp only [graph,mem_filter,mem_product,and_assoc]

theorem graph_bound (A : Family) : (graph A).card ≤ 2*(holes A).card := by
  rw [Nat.mul_comm]
  apply count_cover_le (fun p : Pair => ({p,p.swap} : Pool))
  · intro p hp
    obtain ⟨hx,hy,hb⟩ := mem_graph.mp hp
    rcases le_total p.1 p.2 with h|h
    · exact ⟨p,mem_holes.mpr ⟨hx,hy,h,hb⟩,mem_insert_self ..⟩
    exact ⟨p.swap,mem_holes.mpr ⟨hy,hx,h,hb.swap⟩,by simp⟩
  intro p _
  simpa using card_insert_le p ({p.swap} : Pool)

theorem graph_sum (A : Family) (f : Pair → ℕ) :
    ∑ p ∈ graph A, f p =
      ∑ x ∈ region A, ∑ y ∈ adjacent A x, f (x,y) := by
  simp only [graph,adjacent,sum_filter,sum_product]

theorem graph_flip (A : Family) (f : Pair → ℕ) :
    ∑ p ∈ graph A, f p.swap = ∑ p ∈ graph A, f p := by
  apply sum_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hx,hy,hb⟩ := mem_graph.mp hp
    exact mem_graph.mpr ⟨hy,hx,hb.swap⟩
  · intro p _ q _ he
    simpa using congrArg Prod.swap he
  · intro p hp
    obtain ⟨hx,hy,hb⟩ := mem_graph.mp hp
    exact ⟨p.swap,mem_graph.mpr ⟨hy,hx,hb.swap⟩,by simp⟩
  intro _ _
  rfl

theorem deg_sum (A : Family) :
    ∑ x ∈ region A, deg A x = (graph A).card := by
  simpa [deg] using (graph_sum A (fun _ => 1)).symm

theorem Atlas.deg_le (h : Atlas n A a) (x : ℤ) : deg A x ≤ n :=
  (card_filter_le ..).trans h.size

theorem graph_product (A : Family) :
    ∑ p ∈ graph A, deg A p.1 * deg A p.2 ≤ (graph A).card^2 := by
  have sub : graph A ⊆ region A ×ˢ region A := filter_subset ..
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [sum_product]
  simp only [← mul_sum,← sum_mul,deg_sum]
  exact le_of_eq (sq _).symm

def visible (A : Family) (x : ℤ) : Block := region A \ adjacent A x

theorem visible_sub (A : Family) (x : ℤ) : visible A x ⊆ region A := sdiff_subset

theorem visible_pair (h : y ∈ visible A x) : ∃ I ∈ A, x ∈ I ∧ y ∈ I := by
  by_contra! hh
  obtain ⟨hy,hn⟩ := mem_sdiff.mp h
  exact hn (mem_filter.mpr ⟨hy,hh⟩)

theorem Atlas.exposed_edge (h : Atlas n A a) (he : p ∈ exposed n A x)
    (hy : p.1 ∈ visible A x) (hz : p.2 ∈ visible A x) : p ∈ graph A := by
  obtain ⟨I,hi,hx,hy'⟩ := visible_pair hy
  obtain ⟨J,hj,hx',hz'⟩ := visible_pair hz
  refine mem_graph.mpr ⟨visible_sub A x hy,visible_sub A x hz,?_⟩
  intro K hk hy'' hz''
  have hn := (mem_filter.mp he).2
  rcases le_total p.1 p.2 with h1|h1
  · rcases le_total x p.1 with h2|h2
    · exact hn J hj hx' (segment (h.line hj) hx' hz' h2 h1) hz'
    rcases le_total x p.2 with h3|h3
    · exact hn K hk (segment (h.line hk) hy'' hz'' h2 h3) hy'' hz''
    exact hn I hi hx hy' (segment (h.line hi) hy' hx h1 h3)
  rcases le_total x p.2 with h2|h2
  · exact hn I hi hx hy' (segment (h.line hi) hx hy' h2 h1)
  rcases le_total x p.1 with h3|h3
  · exact hn K hk (segment (h.line hk) hz'' hy'' h2 h3) hy'' hz''
  exact hn J hj hx' (segment (h.line hj) hz' hx' h1 h3) hz'

theorem Atlas.exposed_graph (h : Atlas n A a) (x : ℤ) :
    (exposed n A x).card + (visible A x).card^2 ≤ n^2 + (graph A).card := by
  have hs := (visible_sub A x).trans h.sub
  have hb : (exposed n A x).card ≤ (graph A).card +
      (board n ×ˢ board n \ visible A x ×ˢ visible A x).card := by
    apply count_union
    intro p hp
    by_cases hw : p ∈ visible A x ×ˢ visible A x
    · exact .inl (h.exposed_edge hp (mem_product.mp hw).1 (mem_product.mp hw).2)
    exact .inr (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hw⟩)
  have ht := card_sdiff_add_card_eq_card (product_subset_product hs hs)
  rw [card_product,card_product,card_board,← sq,← sq] at ht
  omega

theorem Atlas.point_bound (h : Atlas n A a) (x : ℤ) :
    (exposed n A x).card ≤ (n^2 - (region A).card^2) + (graph A).card +
      deg A x*(2*n-deg A x) := by
  have hv : (visible A x).card + deg A x = (region A).card :=
    card_sdiff_add_card_eq_card (show adjacent A x ⊆ region A from filter_subset ..)
  have ht := h.exposed_graph x
  have hn := h.size
  have hh := Nat.sub_add_cancel (Nat.pow_le_pow_left hn 2)
  have hu := Nat.sub_add_cancel (show deg A x ≤ 2*n by omega)
  have hb := Nat.mul_le_mul_left (deg A x) hn
  rw [← hv] at hh hb ⊢
  nlinarith only [ht,hh,hb,congrArg (fun v => deg A x*v) hu]

theorem Atlas.deficit_graph (h : Atlas n A a) :
    n^2 - (region A).card^2 + 2*(graph A).card ≤ deficit n A := by
  have ht := h.size
  have hs := Nat.sub_add_cancel (Nat.pow_le_pow_left ht 2)
  nlinarith only [ht,hs,h.eq,h.cells,graph_bound A]


end Holes


end
end Conjectures.Erdos272
