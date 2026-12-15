module

public import LeanNext.StarExtraTree

/-!
paper/tex/pairs.tex, Proposition pairs-pre. Each exceptional leaf in
a checked subdivision must occur in the supplied list. Independently
check every point of the list and compose those two implications.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraPages
open StarExtraTree (Test BlockOK)
open StarBoxes (Region Tree)
noncomputable section

abbrev Point := ℕ × ℕ × ℕ × ℕ

def test (xs : List Point) (n m g A : ℕ) := decide ((n,m,g,A) ∈ xs)

abbrev ok (F : Test) (xs : List Point) : Prop :=
  xs.all (fun x => F x.1 x.2.1 x.2.2.1 x.2.2.2) = true

variable {F : Test} {xs ys : List Point} {S : StarLow.Sheet} {Q : StarResidual.Allowance}
  {lo hi first stop g id : ℕ} {r : Region} {tree : Tree}

theorem combine (a : ok F xs) (b : ok F ys) : ok F (xs ++ ys) := by
  rw [ok,List.all_append,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem accept (approved : ok F xs)
    (checked : StarExtraTree.accept S Q (test xs) g r id = true) :
    StarExtraTree.accept S Q F g r id = true := by
  by_cases base : id = 0
  · rw [StarExtraTree.accept,ite_eq_left base] at checked ⊢
    exact checked
  rw [StarExtraTree.accept,ite_eq_right base,Bool.and_eq_true] at checked ⊢
  have mem : (r.lo,r.ml,g,r.al) ∈ xs := of_decide_eq_true checked.2
  exact ⟨checked.1,List.all_eq_true.mp approved _ mem⟩

theorem sound (approved : ok F xs)
    (checked : StarExtraTree.check S Q (test xs) g r tree = true) :
    StarExtraTree.check S Q F g r tree = true := by
  induction tree generalizing r with
  | skip => exact checked
  | cut => exact checked
  | pay i => exact accept approved checked
  | board mid l h il ih =>
    simp only [StarExtraTree.check,Bool.and_eq_true] at checked ⊢
    exact ⟨il checked.1,ih checked.2⟩
  | height mid l h il ih =>
    simp only [StarExtraTree.check,Bool.and_eq_true] at checked ⊢
    exact ⟨il checked.1,ih checked.2⟩
  | count mid l h il ih =>
    simp only [StarExtraTree.check,Bool.and_eq_true] at checked ⊢
    exact ⟨il checked.1,ih checked.2⟩

theorem transfer (approved : ok F xs) (checked : BlockOK S Q (test xs) lo hi first stop) :
    BlockOK S Q F lo hi first stop := by
  intro g hl hu
  obtain ⟨t,h⟩ := checked g hl hu
  exact ⟨t,sound approved h⟩

end
end Conjectures.Erdos272.Middle.StarExtraPages
