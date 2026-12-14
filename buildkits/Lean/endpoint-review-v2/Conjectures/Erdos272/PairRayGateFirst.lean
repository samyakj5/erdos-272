module

public import Conjectures.Erdos272.PairRayGateGap

/-! Any two trapped rows with the same initial step have different gap endpoints. Only the last may exceed the fourth position. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

theorem Gap.four (h : Gap S c d y) : c + 4*d ≤ y := by
  have := h.room
  have := h.jump
  omega

theorem Gap.first (h : Gap S c d y) : c + (d:ℤ) ∈ S :=
  front_sub _ _ (h.line.next h.centre (hi_mem h.line.ne)
    (by have := h.room; have := h.line.pos; omega))

theorem Gap.second (h : Gap S c d y) : c + 2*d ∈ S := by
  apply front_sub S y
  apply h.line.fills h.centre (hi_mem h.line.ne) (by omega) h.room
  rw [add_sub_cancel_left]
  exact dvd_mul_left .. 

theorem Gap.third (h : Gap S c d y) (hl : c + 4*d < y) : c + 3*d ∈ S := by
  have hhalf := h.half
  have h2 : c + 2*d ∈ front S y := mem_front.mpr ⟨h.second,by omega⟩
  have h3 := h.line.next h2 (hi_mem h.line.ne) (by omega)
  rw [show c+2*(d:ℤ)+d = c+3*d by omega] at h3
  exact front_sub _ _ h3

theorem Gap.missed (h : Gap S c d y) : hi (front S y) + d ∉ S := by
  intro hm
  have hd := h.line.pos
  have hj := h.jump
  have hle := le_hi (mem_front.mpr (show hi (front S y)+(d:ℤ) ∈ S ∧
    hi (front S y)+(d:ℤ) < y from ⟨hm,by omega⟩))
  omega

theorem Gap.unspanned (h : Gap S c d y) : ¬ Spans S c (c+d) y := by
  rintro ⟨P,hP,⟨e,hl⟩,hc,hx,hy⟩
  have hd : (e : ℤ) ∣ d := by simpa using hl.divides hc hx
  have h1 := h.room
  have h2 := h.jump
  apply h.missed
  apply hP
  apply hl.fills hc hy (by omega) (by omega)
  rw [show hi (front S y)+(d:ℤ)-c = hi (front S y)-c+d by omega]
  exact dvd_add (dvd_trans hd (h.line.divides h.centre (hi_mem h.line.ne))) hd

theorem Gap.opening (h : Gap S c d y) (ht : Trapped S c (openings F n c)) :
    (c+d,y) ∈ openings F n c := by
  have := h.line.pos
  have := h.four
  exact ht _ h.first (by omega) _ h.finish (by omega) (by omega) h.unspanned

theorem Gap.second_opening (h : Gap S c d y) (ht : Trapped S c (openings F n c))
    (hl : c+4*d < y) (hn : c+4*d ∉ S) : (c+2*d,y) ∈ openings F n c := by
  have := h.line.pos
  apply ht _ h.second (by omega) _ h.finish (by omega) (by omega)
  rintro ⟨P,hP,⟨e,he⟩,hc,hx,hy⟩
  have hd : (e:ℤ) ∣ 2*d := by simpa using he.divides hc hx
  apply hn
  apply hP
  apply he.fills hc hy (by omega) (by omega)
  rw [add_sub_cancel_left,show (4:ℤ)*d=2*d+2*d by omega]
  exact dvd_add hd hd

theorem Gap.unique (h : Gap S c d y) (h' : Gap T c d y)
    (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) : S = T :=
  hf.unique hs ht (front_sub _ _ h.centre) h.first h.finish
    (front_sub _ _ h'.centre) h'.first h'.finish h.unspanned

/-- A later gate sees the earlier gap. Two consecutive positions in that gate
would force the intersection to fill the earlier missing point. -/
theorem Gap.earlier (h : Gap S c d y) (hf : Good F) (hs : S ∈ F)
    (ho : (c+d,t) ∈ openings F n c) (hyt : y < t) : y = c+4*d := by
  have hg := open_mem ho
  dsimp only at hg
  by_contra hn
  have h4 := h.four
  have hd := h.line.pos
  have hcw : c ∈ S := front_sub _ _ h.centre
  have hne : S ≠ Ioo (c+d) t := by
    intro he
    rw [he, mem_Ioo] at hcw
    omega
  obtain ⟨e,he⟩ := hf hs hg hne
  have h2 : c+2*d ∈ S ∩ Ioo (c+d) t := mem_inter.mpr ⟨h.second,mem_Ioo.mpr (by omega)⟩
  have h3 : c+3*d ∈ S ∩ Ioo (c+d) t :=
    mem_inter.mpr ⟨h.third (by omega),mem_Ioo.mpr (by omega)⟩
  have hy : y ∈ S ∩ Ioo (c+d) t := mem_inter.mpr ⟨h.finish,mem_Ioo.mpr (by omega)⟩
  have he' := he.divides h2 h3
  rw [show c+3*(d:ℤ)-(c+2*d)=d by omega] at he'
  have hr := h.room
  have hj := h.jump
  apply h.missed
  have hw : hi (front S y) + d ∈ S ∩ Ioo (c+d) t := by
    apply he.fills h2 hy (by omega) (by omega)
    rw [show hi (front S y)+(d:ℤ)-(c+2*d)=hi (front S y)-c-d by omega]
    exact dvd_sub (dvd_trans he' (h.line.divides h.centre (hi_mem h.line.ne))) he'
  exact (mem_inter.mp hw).1

end GatePay

end
end Conjectures.Erdos272
