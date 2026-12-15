module

public import LeanNext.TripleSteps

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, seven required
pairs and the deductions in eq:pairs-fee. Record a uniform deduction
at every distinct pair inside a prescribed block. The pair case
reserves one place for the tiny member in the empty last class. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleContacts
open Finset WorstPoint TripleCore TripleSteps
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {D W Y A : Block} {n g t : ℕ} {a b c x y z u : ℤ}

def mark (D : Block) (e : ℤ × ℤ) : Prop :=
  e.1 ∈ D ∧ e.2 ∈ D ∧ e.1 ≠ e.2

def load (D : Block) (g : ℕ) (P : Finset (ℤ × ℤ)) :=
  (P.filter (mark D)).card*g

def fee (D : Block) (g : ℕ) (e : ℤ × ℤ) : ℕ := if mark D e then g else 0

def Reduced (n : ℕ) (F : Family) (D : Block) (g : ℕ) : Prop :=
  0 < g → ∀ {x y : ℤ}, x ∈ D → y ∈ D → x ≠ y →
    ∀ G ⊆ crooked F, Star G x → Star G y → G.card ≤ n-5-g

theorem push (D : Block) (g : ℕ) (e : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    load D g (insert e P) ≤ fee D g e + load D g P := by
  unfold load fee
  rw [filter_insert]
  split
  · have := Nat.mul_le_mul_right g (card_insert_le e (P.filter (mark D)))
    rw [Nat.add_mul,one_mul] at this
    omega
  omega

private theorem push_all (D : Block) (g : ℕ) (a b c x y z : ℤ) :
    load D g (contacts a b c x y z) ≤
      fee D g (a,b) + (fee D g (a,c) + (fee D g (b,c) +
      (fee D g (a,x) + (fee D g (b,y) + (fee D g (c,z) + fee D g (x,z)))))) := by
  unfold contacts
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  refine (push ..).trans (Nat.add_le_add_left ?_ _)
  exact (push D g (x,z) ∅).trans (by simp [load])

private theorem saved (hf : Good F) (hb : Inside n F) (small : Reduced n F D g)
    (ne : x ≠ y) (ha : A ⊆ board n) (t : ℕ) (ht : A.card + 2 = t) (le : t ≤ 5) :
    Cost F (Pinned x y A) (n-t-fee D g (x,y)) := by
  by_cases yes : mark D (x,y)
  case neg =>
    rw [fee,ite_eq_right yes,Nat.sub_zero]
    exact pinned_price hf hb ne ha t ht
  by_cases pos : 0 < g
  case neg =>
    rw [fee,ite_eq_left yes,show g = 0 by omega,Nat.sub_zero]
    exact pinned_price hf hb ne ha t ht
  rw [fee,ite_eq_left yes]
  intro G sub hit
  have s := small pos yes.1 yes.2.1 ne G sub (fun {_} h => (hit _ h).1)
    (fun {_} h => (hit _ h).2.1)
  omega

set_option maxHeartbeats 1500000 in
theorem account (hf : Good F) (hb : Inside n F) (room : g+6 ≤ n)
    (small : Reduced n F D g) (f : TripleCore.Frame F a b c x y z)
    (first : ∀ S ∈ F, b ∈ S ∨ c ∈ S ∨ x ∈ S)
    (last : Cost F (fun S => a ∉ S ∧ b ∉ S ∧ c ∉ S) t)
    (final : t + (tiny F).card + fee D g (x,z) ≤ n-5) :
    (crooked F).card + (tiny F).card + load D g (contacts a b c x y z) ≤ 7*n-25 := by
  obtain ⟨ha,hb',hc⟩ := f.points hb
  have p1 := saved hf hb small f.ab (empty_subset (board n)) 2 (by simp) (by decide)
  have p2 := saved hf hb small f.ac (singleton_subset_iff.mpr hb') 3 (by simp) (by decide)
  have p3 := saved hf hb small f.bc (singleton_subset_iff.mpr ha) 3 (by simp) (by decide)
  have p4 := saved hf hb small f.ox.1.symm (insert_subset hb' (singleton_subset_iff.mpr hc))
    4 (by simp [f.bc]) (by decide)
  have p5 := saved hf hb small f.oy.2.1.symm (insert_subset ha (singleton_subset_iff.mpr hc))
    4 (by simp [f.ac]) (by decide)
  have p6 := saved hf hb small f.oz.2.2.symm (insert_subset ha (singleton_subset_iff.mpr hb'))
    4 (by simp [f.ab]) (by decide)
  have split := p1.join (p2.join (p3.join (p4.join (p5.join (p6.join last)))))
  refine (Nat.add_le_add
    (Nat.add_le_add_right (split (crooked F) Subset.rfl ?_) (tiny F).card)
    (push_all D g a b c x y z)).trans ?_
  swap
  · have lim (e : ℤ × ℤ) : fee D g e ≤ g := by unfold fee; split <;> omega
    have := lim (a,b)
    have := lim (a,c)
    have := lim (b,c)
    have := lim (a,x)
    have := lim (b,y)
    have := lim (c,z)
    omega
  intro S hS
  have hs := (mem_crooked.mp hS).1
  by_cases sa : a ∈ S
  · by_cases sb : b ∈ S
    · exact Or.inl ⟨sa,sb,by simp⟩
    right
    by_cases sc : c ∈ S
    · exact Or.inl ⟨sa,sc,by simp [sb]⟩
    have sx := ((first S hs).resolve_left sb).resolve_left sc
    exact Or.inr (Or.inr (Or.inl ⟨sa,sx,by simp [sb,sc]⟩))
  right
  right
  by_cases sb : b ∈ S
  · by_cases sc : c ∈ S
    · exact Or.inl ⟨sb,sc,by simp [sa]⟩
    have sy := ((hit_three hf f.second hs).resolve_left sa).resolve_left sc
    exact Or.inr (Or.inr (Or.inl ⟨sb,sy,by simp [sa,sc]⟩))
  right
  right
  right
  by_cases sc : c ∈ S
  · have sz := ((hit_three hf f.third hs).resolve_left sa).resolve_left sb
    exact Or.inl ⟨sc,sz,by simp [sa,sb]⟩
  exact Or.inr ⟨sa,sb,sc⟩

theorem contacts_bound (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (room : g+6 ≤ n)
    (small : Reduced n F D g) :
    ∃ P : Finset (ℤ × ℤ), (∀ S ∈ F, TripleSteps.hits P S) ∧
      (crooked F).card + (tiny F).card + load D g P ≤ 7*n-25 := by
  rcases TripleCore.equal_three w r hh hk with ⟨pair,a,j,t,f⟩|⟨no,G,gs,a,b,e,x,y,z,f,h⟩
  · have first (S : Block) (hs : S ∈ F) : c ∈ S ∨ u ∈ S := by
      obtain ⟨v,hv,hit⟩ := w.good.hits pair hs ⟨c,by simp⟩
      rw [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl hit
      exact Or.inr hit
    have start (S : Block) (hs : S ∈ F) : c ∈ S ∨ u ∈ S ∨ j ∈ S :=
      (first S hs).imp_right Or.inl
    refine ⟨contacts a c u j j t,?_,?_⟩
    · intro S hs
      exact frame_hits w.good f hs (start S hs) (.inr (.inr (first S hs)))
    have empty : Cost F (fun S => a ∉ S ∧ c ∉ S ∧ u ∉ S) 0 := by
      intro H sub miss
      refine (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)).le
      intro S hS
      exact (first S (mem_crooked.mp (sub hS)).1).elim (miss S hS).2.1 (miss S hS).2.2
    refine account w.good w.inside room small f start empty ?_
    have a1 := (TwoPairs.three_le_second_iff w r).mp hk.ge
    unfold fee
    split <;> omega
  have ff := f.enlarge gs
  have start := fun S (hs : S ∈ F) => hit_three w.good (gs h.1) hs
  have finish (S : Block) (hs : S ∈ F) : x ≠ z ∨ a ∈ S ∨ b ∈ S ∨ e ∈ S := by
    rcases h.2 with q|q|q
    · exact .inr (hit_three w.good (gs q.2.2.2) hs)
    · exact .inl q.2.2
    exact .inl q.2.2.1
  refine ⟨contacts a b e x y z,fun S hs => frame_hits w.good ff hs (start S hs) (finish S hs),?_⟩
  have last : Cost F (fun S => a ∉ S ∧ b ∉ S ∧ e ∉ S) (n-5-fee D g (x,z)) := by
    intro H sub miss
    by_cases ne : x ≠ z
    case neg =>
      have none : H = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hS
        obtain ⟨sa,sb,se⟩ := miss S hS
        exact se ((((finish S (mem_crooked.mp (sub hS)).1).resolve_left ne).resolve_left sa).resolve_left sb)
      rw [none,card_empty]
      exact Nat.zero_le _
    obtain ⟨ha,hb,he⟩ := ff.points w.inside
    have avail : ({a,b,e} : Block) ⊆ board n :=
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr he))
    apply saved w.good w.inside small ne avail 5 (by simp [f.ab,f.ac,f.bc]) le_rfl H sub
    intro S hS
    obtain ⟨sa,sb,se⟩ := miss S hS
    have hS' := (mem_crooked.mp (sub hS)).1
    exact ⟨((start S hS').resolve_left sb).resolve_left se,
      ((hit_three w.good ff.third hS').resolve_left sa).resolve_left sb,by simp [sa,sb,se]⟩
  refine account w.good w.inside room small ff start last ?_
  unfold fee
  split <;> omega

end
end Conjectures.Erdos272.Middle.TripleContacts
