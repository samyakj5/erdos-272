module

public import Conjectures.Erdos272.ReserveGridCost

/-! Consistent orientation of the aligned avoiders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {F : Family} {n t : ℕ} {c : ℤ} {cost fee : ℕ → ℕ}

open scoped Classical

theorem ap_reverse (n : ℕ) (S : Block) : AP (reflected n S) ↔ AP S := by
  constructor
  · intro h
    simpa using (h.line.reverse n).ap
  · exact fun h => (h.line.reverse n).ap

theorem regular_reverse (n : ℕ) (F : Family) :
    regular (reflect n F) = reflect n (regular F) := by
  ext S
  simp [ap_reverse]

theorem source_reverse (n : ℕ) (F : Family) (c : ℤ) :
    source (reflect n F) (mirror n c) = reflect n (source F c) := by
  ext S
  simp [ap_reverse]

theorem Limited.reverse (hA : Limited F c t) (n : ℕ) :
    Limited (reflect n F) (mirror n c) t := by
  unfold Limited
  rw [regular_reverse,avoids_reverse]
  intro S hs
  have h := mem_reflect.mp hs
  have lim := hA _ h
  obtain ⟨-,hp,hl⟩ := mem_regular.mp (mem_avoids.mp h).1
  rw [reflected_card] at hl
  rw [((ap_reverse n S).mp hp).line.reverse n |>.step_eq (by rw [reflected_card]; omega)] at lim
  exact lim

theorem orientation (hf : Good F) (n : ℕ) (c : ℤ) :
    Right F c ∨ Right (reflect n F) (mirror n c) := by
  by_cases h : Right F c
  · exact Or.inl h
  right
  unfold Right at h
  push Not at h
  obtain ⟨S,hs,hg,ha,hl⟩ := h
  obtain ⟨hs,hp,-⟩ := mem_regular.mp hs
  have hh := (hg.side hp.line ha).resolve_left (not_lt.mpr hl)
  intro T ht ht' hn
  obtain ⟨ht,ap,-⟩ := mem_regular.mp ht
  apply (ht'.side ap.line hn).resolve_right
  obtain ⟨x,hx,hx'⟩ := hf.hits hs (mem_reflect.mp ht) hp.ne
  have he := le_hi (mem_reflected.mp hx')
  have le := le_hi hx
  unfold mirror at *
  omega

theorem allocate_both (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (ht : t ≤ 12) (ht' : t ≤ n) (hA : Limited F c t)
    (hp : ∀ d ∈ Icc 1 n, RootedEstimate n d (cost d))
    (hm : ∀ d ∈ Icc 1 t, MixedEstimate n d (fee d))
    (hbal : ∀ (F : Family) (c : ℤ), Good F → Inside n F → c ∈ board n →
      Limited F c t → Balance n F c) :
    20*(source F c).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + (∑ d ∈ Icc 1 n, cost d) + ∑ d ∈ Icc 1 t, fee d := by
  rcases orientation hf n c with hr|hr
  · exact allocate_right hf hb hc ht ht' hA hr hp hm (hbal F c hf hb hc hA)
  · have h := allocate_right (hf.reverse n) hb.reverse (mirror_board.mpr hc) ht ht'
      (hA.reverse n) hr hp hm
      (hbal _ _ (hf.reverse n) hb.reverse (mirror_board.mpr hc) (hA.reverse n))
    rwa [source_reverse,regular_reverse,reflect_card,reflect_card] at h

end ReserveGrid

end
end Conjectures.Erdos272
