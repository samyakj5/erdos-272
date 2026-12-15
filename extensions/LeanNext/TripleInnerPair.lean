module

public import LeanNext.TripleInnerStep

/-! Two prescribed contacts in the middle interval. Charge every inner
progression to a contact it contains, using the same outer rectangle
deduction as for a single contact. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleInnerPair
open Finset WorstPoint
open TripleInnerStep (D)
open scoped Classical BigOperators
noncomputable section

variable {n d : ℕ} {F A : Family} {W : Block} {c : ℤ}

def loss (n a b d : ℕ) : ℕ :=
  let u := (n-1)/d+2-24/d
  u^2/4 - (if d ∣ a then (u-a/d)^2/4 else 0) -
    (if d ∣ b then (u-b/d)^2/4 else 0) - 3

private def rate (n d : ℕ) (e : ℤ × ℤ) :=
  if d ∣ (e.2-e.1).natAbs then ((n-1)/d+2-24/d-(e.2-e.1).natAbs/d)^2/4 else 0

private def rows (A : Family) (e : ℤ × ℤ) :=
  A.filter fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

private theorem charge (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)
    (sub : A ⊆ byStep (regular F) d) (inside : ∀ S ∈ A, S ⊆ D n) (e : ℤ × ℤ) :
    (rows A e).card ≤ rate n d e := by
  by_cases many : (rows A e).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp many,card_empty]
    exact Nat.zero_le _
  obtain ⟨S,hS⟩ := many
  obtain ⟨hs,hl,hr,ne⟩ := mem_filter.mp hS
  have incl : rows A e ⊆ A := filter_subset ..
  exact TripleInnerStep.at_pair hd
    (fun _ h => byStep_line (F := F) Subset.rfl (sub (incl h)))
    (fun T h => inside T (incl h)) (inside S hs hl) (inside S hs hr) ne
    (fun {_} h => (mem_filter.mp h).2.1) (fun {_} h => (mem_filter.mp h).2.2.1)

theorem price (w : Witness F n c W) (hn : 58 ≤ n) (_hu : n ≤ 71)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) {e f : ℤ × ℤ}
    (fixed : ∀ S ∈ regular F, S ⊆ D n → TripleSteps.hits {e,f} S) :
    (longProgressions F 3 d).card + loss n (e.2-e.1).natAbs (f.2-f.1).natAbs d ≤
      TripleEnd.stepCost (n-1) d := by
  have eq : loss n (e.2-e.1).natAbs (f.2-f.1).natAbs d =
      ((n-1)/d+2-24/d)^2/4 - (rate n d e + rate n d f) - 3 := by
    simp only [loss,rate,Nat.sub_sub]
  rw [eq]
  apply TripleInnerStep.account w hn hd
  intro A sub inside
  refine le_trans ?_ (Nat.add_le_add (charge hd sub inside e) (charge hd sub inside f))
  apply count_union
  intro S hs
  obtain ⟨p,hp,hit⟩ := fixed S (byStep_sub _ _ (sub hs)) (inside S hs)
  rw [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact .inl (mem_filter.mpr ⟨hs,hit⟩)
  exact .inr (mem_filter.mpr ⟨hs,hit⟩)

end
end Conjectures.Erdos272.Middle.TripleInnerPair
