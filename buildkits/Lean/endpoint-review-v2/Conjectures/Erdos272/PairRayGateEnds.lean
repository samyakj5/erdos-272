module

public import Conjectures.Erdos272.PairRayGatePay

/-! A common point and interval intersections give an exclusive fringe for each avoider. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}


structure Common (F : Family) (n : ℕ) (c p : ℤ) : Prop where
  centre : c ∈ board n
  point : p ∈ board n
  lt : c < p
  inside : Inside n F
  middle : Star (avoids F c) p
  cuts : ∀ ⦃B⦄, B ∈ avoids F c → ∀ ⦃C⦄, C ∈ avoids F c → B ≠ C → Line (B ∩ C) 1

def leftEnd (p : ℤ) (B : Block) := hi (Icc 1 (p-1) \ B)
def rightEnd (n : ℕ) (p : ℤ) (B : Block) :=
  lo (insert ((n:ℤ)+1) (Icc (p+1) (n:ℤ) \ B))
def trunk (n : ℕ) (p : ℤ) (B : Block) : Block := Ioo (leftEnd p B) (rightEnd n p B)
def extra (n : ℕ) (p : ℤ) (B : Block) : Block := B \ trunk n p B

theorem Common.left_end (h : Common F n c p) (hb : B ∈ avoids F c) :
    c ≤ leftEnd p B ∧ leftEnd p B < p ∧ leftEnd p B ∉ B := by
  have hc : c ∈ Icc 1 (p-1) \ B :=
    mem_sdiff.mpr ⟨mem_Icc.mpr ⟨(mem_board.mp h.centre).1,by have := h.lt; omega⟩,
      (mem_avoids.mp hb).2⟩
  have hl : leftEnd p B ∈ Icc 1 (p-1) \ B := hi_mem ⟨_,hc⟩
  have := mem_Icc.mp (mem_sdiff.mp hl).1
  exact ⟨le_hi hc,by omega,(mem_sdiff.mp hl).2⟩

theorem Common.right_end (h : Common F n c p) (hb : B ∈ avoids F c) :
    p < rightEnd n p B ∧ rightEnd n p B ≤ (n:ℤ)+1 ∧ rightEnd n p B ∉ B := by
  have hx : rightEnd n p B ∈ insert ((n:ℤ)+1) (Icc (p+1) (n:ℤ) \ B) :=
    lo_mem ⟨_,mem_insert_self ..⟩
  simp only [mem_insert,mem_sdiff,mem_Icc] at hx
  have hy : (n:ℤ)+1 ∉ B := fun e => by
    have := mem_board.mp (h.inside (avoids_sub _ _ hb) e)
    omega
  have := mem_board.mp h.point
  rcases hx with he|he
  · rw [he]; exact ⟨by omega,le_rfl,hy⟩
  · exact ⟨by omega,by omega,he.2⟩

theorem Common.trunk_sub (h : Common F n c p) (hb : B ∈ avoids F c) :
    trunk n p B ⊆ B := by
  intro x hx
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hx
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have h3 := mem_board.mp h.centre
  by_contra hn
  rcases lt_trichotomy x p with ht|rfl|ht
  · have he : x ∈ Icc 1 (p-1) \ B := mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),hn⟩
    exact hl.not_ge (le_hi he)
  · exact hn (h.middle hb)
  · have he : x ∈ insert ((n:ℤ)+1) (Icc (p+1) (n:ℤ) \ B) :=
      mem_insert_of_mem (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega),hn⟩)
    exact hr.not_ge (lo_le he)

theorem Common.common (h : Common F n c p) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hne : B ≠ C) (hx : x ∈ B) (hy : x ∈ C) : x ∈ trunk n p B := by
  have hh := h.cuts hb ht hne
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have hc : p ∈ B ∩ C := mem_inter.mpr ⟨h.middle hb,h.middle ht⟩
  have hm : x ∈ B ∩ C := mem_inter.mpr ⟨hx,hy⟩
  apply mem_Ioo.mpr
  constructor
  · by_contra! hn
    exact h1.2.2 (mem_inter.mp (hh.fills hm hc hn (by omega) (by simp))).1
  · by_contra! hn
    exact h2.2.2 (mem_inter.mp (hh.fills hc hm (by omega) hn (by simp))).1

theorem Common.exclusive (h : Common F n c p) (hb : B ∈ avoids F c)
    (ht : C ∈ avoids F c) (hx : x ∈ extra n p B) (hy : x ∈ C) : B = C := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_contra he
  exact hn (h.common hb ht he hx hy)

end GatePay

end
end Conjectures.Erdos272
