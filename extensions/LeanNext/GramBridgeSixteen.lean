module

public import LeanNext.GramBridgeThree
public import LeanNext.HeightSixteenLabels

/-!
A row with sixteen points and at least three labels costs at least
144 private triples, except for an on-lattice row with a label two
steps beyond a thirteen-term core. Even there it costs at least 126.
The exceptions are counted by HeightSixteenLabels.bound_at.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

variable {X P : Block} {j v a : ℕ}

private theorem total (size : X.card = 16) (lower : 2 ≤ a)
    (f : ℕ → ℕ) (price : v = ∑ j ∈ Ico a 16, j.totient * f j)
    (localCost : ∀ j : ℕ, a ≤ j → j < 16 → f j ≤ A 16 j - (grids X j).card) :
    v ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size,price]
  have sub : Ico a 16 ⊆ Ico 2 16 := fun j hj =>
    mem_Ico.mpr ⟨lower.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (localCost j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)

private theorem highThree (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (high : 10 ≤ j) (top : j < 16) :
    min 3 (16-j) ≤ A 16 j - (grids X j).card := by
  have paid := deficit hp (j := j) (by omega) (by omega) (.inr (by omega))
  rw [size,core] at paid
  exact paid

private theorem cheap (hp : Longest X P) (size : X.card = 16) (core : P.card = 13) :
    126 ≤ (privateSet X).card := by
  obtain ⟨eight,nine⟩ := threeBase hp size core
  refine total size (by decide : 2 ≤ 8)
    (fun j => if j ≤ 9 then j-7 else min 3 (16-j)) (by decide) ?_
  intro j hj top
  split
  · rcases (show j = 8 ∨ j = 9 by omega) with rfl|rfl
    · rw [show A 16 8 = 8 by rw [← GapCount.step_sum]; decide]
      omega
    rw [LargeHeight.one_step (by decide : 9 ≤ 16) (by decide)]
    omega
  exact highThree hp size core (by omega) top

private theorem fullThree (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (safe : ¬HeightSixteenLabels.NearAt 13 X) :
    148 ≤ (privateSet X).card := by
  have bounds : (grids X 7).card ≤ 9 ∧ (grids X 8).card ≤ 6 ∧ (grids X 9).card ≤ 4 := by
    by_cases grid : ∀ x ∈ X, (step P:ℤ) ∣ x-lo P
    · have far : ¬TwoBeyond X P := by
        rintro ⟨y,hy,out,side⟩
        exact safe ⟨P,y,step P,hp,hp.ap.line,core,grid,hy,out,side⟩
      have better := threeFar hp size core far
      omega
    exact threeOff hp size core grid
  refine total size (by decide : 2 ≤ 7)
    (fun j => if j ≤ 8 then 2 else min 3 (16-j)) (by decide) ?_
  intro j hj top
  split
  · rcases (show j = 7 ∨ j = 8 by omega) with rfl|rfl
    · rw [show A 16 7 = 11 by rw [← GapCount.step_sum]; decide]
      omega
    rw [show A 16 8 = 8 by rw [← GapCount.step_sum]; decide]
    omega
  by_cases eq : j = 9
  · subst j
    rw [LargeHeight.one_step (by decide : 9 ≤ 16) (by decide)]
    omega
  exact highThree hp size core (by omega) top

private theorem four (hp : Longest X P) (size : X.card = 16) (core : P.card = 12) :
    146 ≤ (privateSet X).card := by
  refine total size (by decide : 2 ≤ 9)
    (fun j => if j = 9 then 3 else min 4 (16-j)) (by decide) ?_
  intro j hj top
  split
  next eq =>
    subst j
    have miss := nine hp (by omega) (by omega) (by omega)
    rw [LargeHeight.one_step (by decide : 9 ≤ 16) (by decide)]
    omega
  have hit := deficit hp (j := j) (by omega) (by omega) (.inr (by omega))
  rw [size,core] at hit
  exact hit

private theorem five (hp : Longest X P) (size : X.card = 16) (core : P.card = 11) :
    152 ≤ (privateSet X).card := by
  refine total size (by decide : 2 ≤ 9)
    (fun j => if j ≤ 10 then 3 else 16-j) (by decide) ?_
  intro j hj top
  split
  · rcases (show j = 9 ∨ j = 10 by omega) with rfl|rfl
    · have miss := fiveWindows hp size core
      rw [LargeHeight.one_step (by decide : 9 ≤ 16) (by decide)]
      omega
    have pack := Twelve.grid_packing (j := 10) (X := X) (by omega)
      (fun R sub ap => (hp.longest sub ap).trans core.le)
    rw [size] at pack
    rw [LargeHeight.one_step (by decide : 10 ≤ 16) (by decide)]
    omega
  have hit := deficit hp (j := j) (by omega) (by omega) (.inl (by omega))
  rw [size,core] at hit
  omega

private theorem many (hp : Longest X P) (size : X.card = 16) (core : P.card ≤ 10) :
    146 ≤ (privateSet X).card := by
  refine total size (by decide : 2 ≤ 10) (fun j => 16-j) (by decide) ?_
  intro j hj top
  have empty : grids X j = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨Q,hq⟩
    obtain ⟨sub,nq,ap⟩ := mem_grids.mp hq
    have := hp.longest sub ap
    omega
  rw [empty,card_empty,Nat.sub_zero,LargeHeight.one_step (by omega : j ≤ 16) (by omega)]

theorem sixteen (hp : Longest X P) (size : X.card = 16) (more : P.card+3 ≤ X.card) :
    126 ≤ (privateSet X).card ∧
      (¬HeightSixteenLabels.NearAt 13 X → 144 ≤ (privateSet X).card) := by
  rcases (show P.card = 13 ∨ P.card = 12 ∨ P.card = 11 ∨ P.card ≤ 10 by omega)
      with core|core|core|core
  · exact ⟨cheap hp size core,fun safe => (by decide : 144 ≤ 148).trans
      (fullThree hp size core safe)⟩
  · have paid := four hp size core
    exact ⟨by omega,fun _ => by omega⟩
  · have paid := five hp size core
    exact ⟨by omega,fun _ => by omega⟩
  have paid := many hp size core
  exact ⟨by omega,fun _ => by omega⟩

end
end Conjectures.Erdos272.Middle.GramBridge
