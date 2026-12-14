module

public import Conjectures.Erdos272.BasinJoint

/-! Separate one large column and count all remaining rows against the shorter contact budget. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


variable {b g v : ℕ}

def apart (G : Family) (d : ℕ) (x : ℤ) :=
  G.filter fun S => ¬(d:ℤ) ∣ lo (core S)-x

theorem split (G : Family) (s d : ℕ) (x : ℤ) :
    atStep (apart G d x) s d = atStep G s d \ column (atStep G s d) d x := by
  ext S
  simp [atStep,near,column,apart]
  tauto

theorem split_sum (G : Family) (s d : ℕ) (x : ℤ) :
    running (fun j => (atStep (apart G d x) j d).card) s +
      running (fun j => (column (atStep G j d) d x).card) s =
      running (fun j => (atStep G j d).card) s := by
  rw [running_eq,running_eq,running_eq,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by rw [split,card_sdiff_add_card_eq_card (column_sub ..)])

theorem divide (h : Batch n k s d Z (atStep G s d))
    (hg : ∀ z, (fans (atStep G s d) z).card ≤ g)
    (hv : ∀ x z, (fans (column (atStep G s d) d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column (atStep G s d) d x) (Z ∩ stripe n d y)).card ≤ b) :
    8*running (fun i => (atStep G i d).card) (s+1) ≤
      (2*s+3)^2*(b+s*v)+2*(s+1)^2*g ∨
    ∃ x, 8*running (fun i => (atStep (apart G d x) i d).card) (s+1) ≤
      (2*s+1)^2*b+2*(s+1)^2*g := by
  by_cases hc : ∀ x, (column (atStep G s d) d x).card ≤ b+s*v
  · left
    simpa using simultaneous (V:=∅) (j:=0) h hg hc
      (by simp [f]) (by simp) (by decide)
  right
  push Not at hc
  obtain ⟨x,hx⟩ := hc
  let H := atStep (apart G d x) s d
  have hs : H ⊆ atStep G s d := by rw [show H = _ from split G s d x]; exact sdiff_subset
  have hg' (z : ℤ) : (fans H z).card ≤ g :=
    (card_le_card (filter_subset_filter _ hs)).trans (hg z)
  have hc' (y : ℤ) : (column H d y).card ≤ b := by
    rw [show H = _ from split G s d x]
    exact h.fan_other hv hw hx y
  have hn (S : Block) (hS : S ∈ H) : S ∉ column (atStep G s d) d x := by
    rw [show H = _ from split G s d x] at hS
    exact (mem_sdiff.mp hS).2
  have hj (S : Block) (hS : S ∈ H) :
      (fringe S \ stripe n d x).card + 1 ≤ f S := by
    obtain ⟨z,hz,hz'⟩ := h.fan_force hv hw (hs hS) (hn S hS) hx
    have ht : fringe S \ stripe n d x ⊆ (fringe S).erase z := by
      intro y hy
      obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun he => hno (he.symm ▸ (mem_inter.mp hz).2),hy⟩
    exact (Nat.add_le_add_right (card_le_card ht) 1).trans_eq (card_erase_add_one hz')
  have hno (S : Block) (hS : S ∈ H) (y : ℤ) (hy : y ∈ core S) : y ∉ stripe n d x := by
    intro hy'
    exact hn S hS (mem_column.mpr ⟨hs hS,across (mem_stripe.mp hy').2
      (mem_column.mp (h.entry (hs hS) hy)).2⟩)
  refine ⟨x,?_⟩
  have he := simultaneous (h.sub hs) hg' hc' hj hno (by decide)
  rw [show 2*s+3-2*1 = 2*s+1 by omega] at he
  exact he

end ShortBound.Basin

end
end Conjectures.Erdos272
