module

public import Conjectures.Erdos272.ReserveGridRigid

/-! Injective assignment of the trapped sets to spare cells on one aligned grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

structure Certificate (G : Pool) (α p q β : ℤ) (T : Block) (x z : ℤ) : Prop where
  cross : Cross α p q β x z
  first : x ∈ T
  last : z ∈ T
  original : ¬ Spans T 0 x z ∨ (x = 2 ∧ z = 6 ∧ 3 ∈ T ∧ ¬ Spans T 0 2 3)
  trans : Transversal G x z → Int.gcd x z ≠ 1
  inside : ¬ Transversal G x z → ¬ AP (T ∩ Icc x z)

theorem Trap.cert (t : Trap G α p q β T) (a : Window G α p q β) :
    ∃ x z, Certificate G α p q β T x z := by
  by_cases hit : ∃ z ∈ T, p ≤ z ∧ z ≤ q
  · obtain ⟨z,hz,hz1,hz2⟩ := hit
    obtain ⟨i,hi,j,hj,hc,hn,ht,ha⟩ := t.central a hz hz1 hz2
    exact ⟨i,j,hc,hi,hj,Or.inl hn,fun hh => (ht hh).elim,fun _ => ha⟩
  obtain ⟨u,v,g,c,uv⟩ := t.gap a hit
  have ca := c
  unfold Cross at ca
  have ha := a.pos
  have hm := a.middle
  have gw := g.wide
  by_cases sp : Spans T 0 u v
  · by_cases all : AllSpanned T α p q β
    · obtain ⟨h,h2,h3,h6,hn,hn'⟩ := t.exception a g c all
      exact ⟨2,6,h,h2,h6,Or.inr ⟨rfl,rfl,h3,hn⟩,fun _ => by decide,fun _ => hn'⟩
    unfold AllSpanned at all
    push Not at all
    obtain ⟨x,hx,z,hz,c',hn⟩ := all
    have hc := c'
    unfold Cross at hc
    refine ⟨x,z,c',hx,hz,Or.inl hn,?_,?_⟩
    · intro ht hg
      exact (t.info a hx hz (by omega) (by omega) hg hn).2.2 ht
    · intro _ h
      have := g.skips x hx
      have := g.skips z hz
      exact hn (g.crosses (g.ray sp).1 hx hz (by omega) (by omega) (by omega) h)
  · exact ⟨u,v,c,g.left,g.right,Or.inl sp,
      fun _ hg => (t.info a g.left g.right g.pos (by omega) hg sp).2.2 uv,
      fun hn => (hn uv).elim⟩

def payment (G : Pool) (x z : ℤ) : Pair := by
  classical
  exact if Transversal G x z then inner (x,z) else (x,z)

theorem Certificate.spare (c : Certificate G α p q β T x z)
    (t : Trap G α p q β T) (a : Window G α p q β) :
    payment G x z ∈ spare G α p q β := by
  classical
  by_cases h : Transversal G x z
  · rw [payment, ite_eq_left h]
    refine mem_sdiff.mpr ⟨a.inner_mem c.cross h,?_⟩
    intro he
    obtain ⟨e,he,eq⟩ := mem_image.mp he
    have h' := inner_inj eq
    subst e
    exact c.trans h (a.mem_transversals.mp he).1
  · rw [payment, ite_eq_right h]
    have cm := c.cross
    unfold Cross at cm
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_rect.mpr (by dsimp; omega),
      fun he => c.inside h (t.meets (x,z) he)⟩,?_⟩
    intro he
    obtain ⟨e,he,eq⟩ := mem_image.mp he
    have hn := inner_empty (a.mem_transversals.mp he).2.2
    have hi := a.inside_cell c.cross h
    rw [← eq] at hi
    exact hn hi

theorem Certificate.recover (a : Window G α p q β)
    (c : Certificate G α p q β T x z) (e : Certificate G α p q β S u v)
    (he : payment G x z = payment G u v) : (x,z) = (u,v) := by
  classical
  unfold payment at he
  split_ifs at he with h k k
  · exact inner_inj he
  · exact False.elim (inner_empty h (he.symm ▸ a.inside_cell e.cross k))
  · exact False.elim (inner_empty k (he ▸ a.inside_cell c.cross h))
  · exact he

section Assignment
variable {ι : Type} {F : Finset ι} {proj : ι → Block}

def Private (F : Finset ι) (proj : ι → Block) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ x ∈ proj A, ∀ z ∈ proj A, x ∈ proj B → z ∈ proj B →
    ¬ Spans (proj A) 0 x z → A = B

theorem Certificate.unique {A B : ι} (a : Window G α p q β)
    (h : Private F proj) (ha : A ∈ F) (hb : B ∈ F)
    (c : Certificate G α p q β (proj A) x z)
    (e : Certificate G α p q β (proj B) u v)
    (he : payment G x z = payment G u v) : A = B := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (c.recover a e he)
  rcases c.original with hn | ⟨hx,hz,h3,hn⟩
  · exact h _ ha _ hb _ c.first _ c.last e.first e.last hn
  rcases e.original with hne | ⟨-, -,he3,-⟩
  · exact (h _ hb _ ha _ e.first _ e.last c.first c.last hne).symm
  subst x
  exact h _ ha _ hb 2 c.first 3 h3 e.first he3 hn

theorem Window.trap_le (a : Window G α p q β) (h : Private F proj)
    (ht : ∀ A ∈ F, Trap G α p q β (proj A)) : F.card ≤ (spare G α p q β).card := by
  apply count_cert (fun A e => ∃ x z, Certificate G α p q β (proj A) x z ∧
    payment G x z = e)
  · intro A ha
    obtain ⟨x,z,c⟩ := (ht _ ha).cert a
    exact ⟨_,c.spare (ht _ ha) a,x,z,c,rfl⟩
  · rintro A ha B hb e _ ⟨x,z,c,rfl⟩ ⟨u,v,t,he⟩
    exact c.unique a h ha hb t he.symm

theorem Window.account (a : Window G α p q β) (h : Private F proj)
    (ht : ∀ A ∈ F, Trap G α p q β (proj A)) :
    G.card + F.card + (transversals G α p q β).card ≤ (rect α p q β).card := by
  have := a.trap_le h ht
  have := a.spare_card
  omega

end Assignment

end ReserveGrid

end
end Conjectures.Erdos272
