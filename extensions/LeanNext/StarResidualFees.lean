module

public import LeanNext.StarResidual

/-!
paper/tex/pairs.tex, Proposition pairs-pre. The marked fixed cost can
remain positive at minimum sizes three and four. Pass a scalar bound
at the actual size to the larger allowance at a box's lower endpoint.
The proof only uses the scalar allowance here, leaving the prices of
deleted steps available for further refinements.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarResidualFees
open StarLow StarResidual
noncomputable section

variable {S : Sheet} {n m g A : ℕ} {r : StarBoxes.Region}

def rate (m : ℕ) := if m = 3 then 260 else if m = 4 then 30 else 0

def fee (m : ℕ) := if m ≤ 3 then 260 else if m ≤ 4 then 30 else 0

def allowance : Allowance := fun _ _ r => fee r.ml

theorem upper (positive : Bool) (hit : StarBoxes.Hit r n m A) :
    rate m ≤ allowance positive g r := by
  have hm := hit.2.2.1
  unfold rate allowance fee
  split_ifs <;> omega

theorem funded (fixed : ∀ m g A B, Domain n m g A B →
    Fixed n m g A S.u B (rate m : ℤ)) : Funded S allowance n := by
  intro m g A B dom r hit _ positive
  exact recover_flat (fixed m g A B dom) (upper (g := g) positive hit)

end
end Conjectures.Erdos272.Middle.StarResidualFees
