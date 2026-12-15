module

public import LeanNext.TripleContacts
public import LeanNext.TripleCases

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal, eq:pairs-fee.
Retain the size bound for the very same set of contacts used in
the crooked estimate. A short pair is unavailable to progressions
with step greater than six. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTolls
open Finset WorstPoint TripleCore TripleSteps TripleContacts
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {D W Y A : Block} {n g t : ℕ} {a b c x y z u : ℤ}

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

theorem contacts_bound (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (room : g+6 ≤ n)
    (small : Reduced n F D g) :
    ∃ P : Finset (ℤ × ℤ), P.card ≤ 7 ∧ (∀ S ∈ F, TripleSteps.hits P S) ∧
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
    refine ⟨contacts a c u j j t,TripleSteps.size ..,?_,?_⟩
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
  refine ⟨contacts a b e x y z,TripleSteps.size ..,fun S hs => frame_hits w.good ff hs (start S hs) (finish S hs),?_⟩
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

def Large (F : Family) (Q : Pool) : Prop :=
  ∀ d : ℕ, 6 < d → ∀ S ∈ longProgressions F 3 d, TripleSteps.hits Q S

def Close (K : Pool) : Prop := ∀ e ∈ K, (e.2-e.1).natAbs ≤ 6

theorem remove {P K : Pool} (hit : ∀ S ∈ F, TripleSteps.hits P S) (small : Close K) :
    Large F (P \ K) := by
  intro d hd S hs
  have line := byStep_line (F := F) Subset.rfl (mem_filter.mp hs).1
  obtain ⟨e,he,x,y,ne⟩ := hit S (step_sub Subset.rfl d (mem_filter.mp hs).1)
  refine ⟨e,mem_sdiff.mpr ⟨he,?_⟩,x,y,ne⟩
  intro short
  have size := small e short
  have dvd : d ∣ (e.2-e.1).natAbs := Int.natCast_dvd.mp (line.divides x y)
  have bound := Nat.le_of_dvd (by omega : 0 < (e.2-e.1).natAbs) dvd
  omega

structure Record (F : Family) (n : ℕ) (P K : Pool) : Prop where
  sub : K ⊆ P
  size : P.card ≤ 7
  hit : ∀ S ∈ F, TripleSteps.hits P S
  points : ∀ e ∈ K, mark (TripleInner.core n) e
  inner : ∀ S ∈ regular F, S ⊆ TripleInner.core n → TripleSteps.hits K S
  cost : (crooked F).card + (tiny F).card + K.card*TripleCases.gain F n ≤ 7*n-25

theorem contacts_exist (w : Witness F n c W) (r : Second F c u Y)
    (hh : W.card = 3) (hk : Y.card = 3) (hn : 52 ≤ n) (hu : n ≤ 57) :
    ∃ P K, Record F n P K := by
  have space : TripleCases.gain F n + 6 ≤ n := by unfold TripleCases.gain; omega
  obtain ⟨P,size,hit,cost⟩ := TripleTolls.contacts_bound w r hh hk space (TripleCases.reduced w (by omega))
  let K := P.filter (mark (TripleInner.core n))
  refine ⟨P,K,filter_subset ..,size,hit,fun _ h => (mem_filter.mp h).2,?_,cost⟩
  intro S hs sub
  obtain ⟨e,he,x,y,ne⟩ := hit S (regular_sub _ hs)
  exact ⟨e,mem_filter.mpr ⟨he,sub x,sub y,ne⟩,x,y,ne⟩

end
end Conjectures.Erdos272.Middle.TripleTolls
