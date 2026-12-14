module

public import Conjectures.Erdos272.CoveCheck

/-! Split a chain of numerical certificates into independently kernel-reducible entries. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck
open Mid (Policy Step)
variable {b : Policy} {k H d l t r : ℕ}

def ChainAt (b : Policy) (k H d : ℕ) := ∃ xs : List Step, valid b k H d xs = true

theorem ChainAt.cons (u : entry b k H d l t r = true) (v : ChainAt b k H l) : ChainAt b k H d := by
  obtain ⟨xs,hxs⟩ := v
  exact ⟨(l,t,r)::xs,by simp only [valid, u, hxs, Bool.or_true, Bool.and_true]⟩

theorem ChainAt.endAt (u : entry b k H d 0 t r = true) : ChainAt b k H d :=
  ⟨[(0,t,r)],by simp [valid, u]⟩

end Conjectures.Erdos272.ShortBound.CoveCheck



