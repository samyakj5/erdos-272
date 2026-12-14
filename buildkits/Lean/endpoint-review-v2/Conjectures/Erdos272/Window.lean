module

public import Conjectures.Erdos272.Construction

/-! The three long windows and the only two forbidden triples in Szabó's construction. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


def win5 (c : ℤ) (d : ℕ) : Block := {c-2*d,c-d,c,c+d,c+2*d}
def winL (c : ℤ) (d : ℕ) : Block := {c-2*d,c-d,c,c+d}
def winR (c : ℤ) (d : ℕ) : Block := {c-d,c,c+d,c+2*d}
def windows (c : ℤ) (d : ℕ) : Family := {win5 c d,winL c d,winR c d}
def omitTriples (c : ℤ) (d : ℕ) : Family := {{c,c-2*d,c+d},{c,c-d,c+2*d}}

theorem triple_line (a : ℤ) (hd : 0 < d) :
    AP {a, a+d, a+2*d} := by
  have hh : seqAP a d 3 = {a,a+d,a+2*d} := by
    rw [seqAP,show range 3 = {0,1,2} by decide]
    simp
  rw [← hh]
  exact (seqAP_line _ hd (by decide : 0 < 3)).ap

theorem win5_seq (c : ℤ) (d : ℕ) : win5 c d = seqAP (c-2*d) d 5 := by
  rw [seqAP,show range 5 = {0,1,2,3,4} by decide]
  simp only [image_insert,image_singleton,win5]
  push_cast
  ring_nf

theorem winL_seq (c : ℤ) (d : ℕ) : winL c d = seqAP (c-2*d) d 4 := by
  rw [seqAP,show range 4 = {0,1,2,3} by decide]
  simp only [image_insert,image_singleton,winL]
  push_cast
  ring_nf

theorem winR_seq (c : ℤ) (d : ℕ) : winR c d = seqAP (c-d) d 4 := by
  rw [seqAP,show range 4 = {0,1,2,3} by decide]
  simp only [image_insert,image_singleton,winR]
  push_cast
  ring_nf

theorem windows_three (c : ℤ) (hd : 0 < d) : (windows c d).card = 3 := by
  have h1 : win5 c d ≠ winL c d := by
    intro he
    have h : c+2*d ∈ win5 c d := by simp [win5]
    rw [he] at h
    simp only [winL,mem_insert,mem_singleton] at h
    omega
  have h2 : win5 c d ≠ winR c d := by
    intro he
    have h : c-2*d ∈ win5 c d := by simp [win5]
    rw [he] at h
    simp only [winR,mem_insert,mem_singleton] at h
    omega
  have h3 : winL c d ≠ winR c d := by
    intro he
    have h : c-2*d ∈ winL c d := by simp [winL]
    rw [he] at h
    simp only [winR,mem_insert,mem_singleton] at h
    omega
  simp [windows,h1,h2,h3]

theorem window_props (hd : 0 < d) (hs : S ∈ windows c d) :
    Line S d ∧ 4 ≤ S.card ∧ c ∈ S ∧ S ⊆ win5 c d := by
  have h1 : c ∈ S ∧ S ⊆ win5 c d := by
    simp only [windows,mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨by simp [win5],Subset.rfl⟩
    · refine ⟨by simp [winL],fun x hx => ?_⟩
      simp only [win5,winL,mem_insert,mem_singleton] at hx ⊢
      tauto
    · refine ⟨by simp [winR],fun x hx => ?_⟩
      simp only [win5,winR,mem_insert,mem_singleton] at hx ⊢
      tauto
  simp only [windows,mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · refine ⟨?_,?_,h1⟩
    · rw [win5_seq]; exact seqAP_line _ hd (by decide)
    rw [win5_seq,seqAP_card _ hd]; decide
  · refine ⟨?_,?_,h1⟩
    · rw [winL_seq]; exact seqAP_line _ hd (by decide)
    rw [winL_seq,seqAP_card _ hd]
  · refine ⟨?_,?_,h1⟩
    · rw [winR_seq]; exact seqAP_line _ hd (by decide)
    rw [winR_seq,seqAP_card _ hd]

theorem win5_triples (hd : 0 < d) (hx : x ∈ win5 c d) (hy : y ∈ win5 c d)
    (hn : x ≠ c) (hm : y ≠ c) (hlt : x < y) (he : {c,x,y} ∉ omitTriples c d) :
    AP {c,x,y} := by
  have h1 : AP {c,c-2*d,c-d} := by
    have h := triple_line (c-2*d) hd
    rw [show c-2*d+d=c-d by ring,sub_add_cancel] at h
    convert h using 1
    ext; simp only [mem_insert,mem_singleton]; tauto
  have h2 : AP {c,c-d,c+d} := by
    have h := triple_line (c-d) hd
    rw [sub_add_cancel,show c-d+2*d=c+d by ring] at h
    convert h using 1
    ext; simp only [mem_insert,mem_singleton]; tauto
  have h3 : AP {c,c+d,c+2*d} := triple_line c hd
  have h4 : AP {c,c-2*d,c+2*d} := by
    have h := triple_line (c-2*d) (by omega : 0 < 2*d)
    push_cast at h
    rw [sub_add_cancel,show c-2*d+2*(2*d)=c+2*d by ring] at h
    convert h using 1
    ext; simp only [mem_insert,mem_singleton]; tauto
  simp only [win5,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    first | assumption | omega | exact (he (by simp [omitTriples])).elim

theorem window_short (hc : c ∈ board n) (hd : 0 < d)
    (hs : S ∈ shortFamily n c) (ht : T ∈ windows c d) (he : S ∉ omitTriples c d) :
    AP (S ∩ T) := by
  obtain ⟨_,cs,h3⟩ := short_props hc hs
  obtain ⟨_,_,ct,st⟩ := window_props hd ht
  by_cases h : (S ∩ T).card ≤ 2
  · exact small_ap ⟨_,mem_inter.mpr ⟨cs,ct⟩⟩ h
  have heq : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
  have sub : S ⊆ win5 c d := by
    conv => lhs; rw [← heq]
    exact (inter_subset_right).trans st
  rw [heq] at h ⊢
  rcases mem_union.mp hs with h1|h1
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h1
    exact (h card_le_two).elim
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
  obtain ⟨_,_,hn,hm,hlt⟩ := mem_links.mp hp
  exact win5_triples hd (sub (by simp [triple] : p.1 ∈ triple c p))
    (sub (by simp [triple])) hn hm hlt he

end
end Conjectures.Erdos272
