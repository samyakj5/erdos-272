module

public import Conjectures.Erdos272.Account

/-! Reflection in the midpoint of the ground interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


def mirror (n : ℕ) (x : ℤ) : ℤ := (n:ℤ) + 1 - x
def reflected (n : ℕ) (S : Block) := S.image (mirror n)
def reflect (n : ℕ) (F : Family) := F.image (reflected n)

@[simp] theorem mirror_mirror (n : ℕ) (x : ℤ) : mirror n (mirror n x) = x := by
  unfold mirror
  omega

@[simp] theorem mirror_board : mirror n x ∈ board n ↔ x ∈ board n := by
  rw [mem_board,mem_board,mirror]
  omega

@[simp] theorem mem_reflected : x ∈ reflected n S ↔ mirror n x ∈ S := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,mirror_mirror ..⟩

@[simp] theorem reflected_reflected (n : ℕ) (S : Block) : reflected n (reflected n S) = S := by
  ext; simp

@[simp] theorem reflected_card (n : ℕ) (S : Block) : (reflected n S).card = S.card :=
  card_image_of_injective S (Function.LeftInverse.injective (mirror_mirror n))

@[simp] theorem mem_reflect : S ∈ reflect n F ↔ reflected n S ∈ F := by
  constructor
  · intro h
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    simpa
  · exact fun h => mem_image.mpr ⟨_,h,reflected_reflected ..⟩

@[simp] theorem reflect_card (n : ℕ) (F : Family) : (reflect n F).card = F.card :=
  card_image_of_injective F (Function.LeftInverse.injective (reflected_reflected n))

theorem reflected_inter (n : ℕ) (S T : Block) :
    reflected n (S ∩ T) = reflected n S ∩ reflected n T := by
  ext; simp

theorem Line.reverse (h : Line S d) (n : ℕ) : Line (reflected n S) d := by
  refine ⟨h.pos, (h.ne.image _), ?_, ?_⟩
  · intro x y hx hy
    have hd := h.divides (mem_reflected.mp hy) (mem_reflected.mp hx)
    rwa [show mirror n x - mirror n y = y - x by unfold mirror; omega] at hd
  intro x y z hx hy hl hr hd
  apply mem_reflected.mpr
  apply h.fills (mem_reflected.mp hy) (mem_reflected.mp hx)
    (by unfold mirror; omega) (by unfold mirror; omega)
  rw [show mirror n z - mirror n y = (mirror n x - mirror n y) - (z-x) by unfold mirror; omega]
  exact dvd_sub (h.divides (mem_reflected.mp hy) (mem_reflected.mp hx)) hd

theorem Good.reverse (h : Good F) (n : ℕ) : Good (reflect n F) := by
  intro S hs T ht hn
  have ha := h (mem_reflect.mp hs) (mem_reflect.mp ht)
    (fun hv => hn (Function.LeftInverse.injective (reflected_reflected n) hv))
  simpa [reflected_inter] using (ha.line.reverse n).ap

theorem Inside.reverse (h : Inside n F) : Inside n (reflect n F) := by
  intro S hs x hx
  apply mirror_board.mp
  apply h (mem_reflect.mp hs)
  simpa

theorem avoids_reverse (F : Family) (n : ℕ) (c : ℤ) :
    avoids (reflect n F) (mirror n c) = reflect n (avoids F c) := by
  ext; simp

theorem Star.reverse (h : Star F c) (n : ℕ) : Star (reflect n F) (mirror n c) := by
  intro S hs
  exact mem_reflected.mp (h (mem_reflect.mp hs))

end
end Conjectures.Erdos272
