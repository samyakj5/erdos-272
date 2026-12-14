module

public import Conjectures.Erdos272.Scale

/-! Endpoint rectangles, available intervals, and primitive pairs on a positive grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

def rect (α p q β : ℤ) : Pool := Icc α p ×ˢ Icc q β

structure Window (G : Pool) (α p q β : ℤ) : Prop where
  pos : 0 < α
  lower : α ≤ p
  middle : p ≤ q
  upper : q ≤ β
  cells : G ⊆ rect α p q β
  first : ∃ e ∈ G, e.1 = α
  start : ∃ e ∈ G, e.1 = p
  finish : ∃ e ∈ G, e.2 = q
  last : ∃ e ∈ G, e.2 = β

def Active (α p q β x : ℤ) : Prop := (α ≤ x ∧ x < p) ∨ (q < x ∧ x ≤ β)
def Cross (α p q β x z : ℤ) : Prop := α ≤ x ∧ x < p ∧ q < z ∧ z ≤ β
def Transversal (G : Pool) (x z : ℤ) : Prop :=
  ∀ e ∈ G, x ∈ Icc e.1 e.2 ∨ z ∈ Icc e.1 e.2

def reserved (G : Pool) (α p q β : ℤ) : Pool := by
  classical
  exact (pairs (Icc α β)).filter fun e =>
    Int.gcd e.1 e.2 = 1 ∧ Active α p q β e.1 ∧ Active α p q β e.2 ∧
      ¬ Transversal G e.1 e.2

def transversals (G : Pool) (α p q β : ℤ) : Pool := by
  classical
  exact (pairs (Icc α β)).filter fun e =>
    Int.gcd e.1 e.2 = 1 ∧ Cross α p q β e.1 e.2 ∧ Transversal G e.1 e.2

@[simp] theorem mem_rect {e : Pair} : e ∈ rect α p q β ↔
    (α ≤ e.1 ∧ e.1 ≤ p) ∧ (q ≤ e.2 ∧ e.2 ≤ β) := by
  simp [rect]

theorem Window.mem_reserved (a : Window G α p q β) {e : Pair} :
    e ∈ reserved G α p q β ↔ e.1 < e.2 ∧ Int.gcd e.1 e.2 = 1 ∧
      Active α p q β e.1 ∧ Active α p q β e.2 ∧ ¬ Transversal G e.1 e.2 := by
  classical
  simp only [reserved, mem_filter, mem_pairs, mem_Icc]
  have := a.middle
  have := a.lower
  have := a.upper
  unfold Active
  grind

theorem Window.mem_transversals (a : Window G α p q β) {e : Pair} :
    e ∈ transversals G α p q β ↔
      Int.gcd e.1 e.2 = 1 ∧ Cross α p q β e.1 e.2 ∧ Transversal G e.1 e.2 := by
  classical
  simp only [transversals, mem_filter, mem_pairs, mem_Icc]
  have := a.middle
  unfold Cross
  grind

def inner (e : Pair) : Pair := (e.1+1,e.2-1)

theorem inner_inj : Function.Injective inner := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  simp only [inner, Prod.mk.injEq] at he
  exact Prod.ext (show x = u by omega) (show y = v by omega)

def ContainsCell (G : Pool) (e : Pair) : Prop :=
  ∃ r ∈ G, e.1 ≤ r.1 ∧ r.2 ≤ e.2

theorem inner_empty (ht : Transversal G x z) : ¬ ContainsCell G (inner (x,z)) := by
  rintro ⟨r,hr,h1,h2⟩
  have := ht r hr
  simp only [inner, mem_Icc] at *
  omega

theorem Window.inside_cell (a : Window G α p q β) (hc : Cross α p q β x z)
    (hn : ¬ Transversal G x z) : ContainsCell G (x,z) := by
  unfold Transversal at hn
  push Not at hn
  obtain ⟨e,he,hx,hz⟩ := hn
  have := mem_rect.mp (a.cells he)
  have := a.middle
  unfold Cross at hc
  rw [mem_Icc] at hx hz
  exact ⟨e,he,by dsimp; omega⟩

theorem Window.inner_mem (a : Window G α p q β) (hc : Cross α p q β x z)
    (ht : Transversal G x z) : inner (x,z) ∈ rect α p q β \ G := by
  have hh : ¬ ContainsCell G (inner (x,z)) := inner_empty ht
  refine mem_sdiff.mpr ⟨?_,fun he => hh ⟨_,he,le_rfl,le_rfl⟩⟩
  unfold Cross at hc
  have := a.middle
  simp only [inner, mem_rect]
  omega

def spare (G : Pool) (α p q β : ℤ) : Pool :=
  (rect α p q β \ G) \ (transversals G α p q β).image inner

theorem Window.spare_card (a : Window G α p q β) :
    G.card + (spare G α p q β).card + (transversals G α p q β).card =
      (rect α p q β).card := by
  have sub : (transversals G α p q β).image inner ⊆ rect α p q β \ G := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨-,hc,ht⟩ := a.mem_transversals.mp hf
    exact a.inner_mem hc ht
  have h1 := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ inner_inj] at h1
  have h2 := card_sdiff_add_card_eq_card a.cells
  unfold spare
  omega

end ReserveGrid

end
end Conjectures.Erdos272
