module

public import LeanNext.SevenBridgeTest

/-!
Third clipped hit for Proposition lg:seven. The first missing unit is
paid from the shared one-label estimate. The second can be paid on the
whole family or only on the avoiders. Both options retain an explicit
two-label term so that either incidence or geometric counts can be used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint ShortBound Holes PairRay.Hit
open scoped Classical BigOperators
noncomputable section
variable {n k b s h C r : ℕ} {G H F A : Family} {c a : ℤ} {D B : Block}

def twoLabels (D : Block) (G : Family) := near (PairRay.Hit.touching D G) 2

theorem third_exact (l : Data n s A G a) (low : 8 ≤ s) (D : Block) :
    totalHit D G 3 + (twoLabels D G).card = totalHit D G 2 + G.card := by
  have x := PairRay.Hit.split l (by omega : 3*3 ≤ s+1) D
  have y := PairRay.Hit.split l (by omega : 3*2 ≤ s+1) D
  change totalHit D G 3 + (∑ i ∈ range (2+1), (near (PairRay.Hit.touching D G) i).card) =
    3*G.card at x
  rw [sum_range_succ] at x
  change totalHit D G 3 + ((∑ i ∈ range 2, (near (PairRay.Hit.touching D G) i).card)
    + (twoLabels D G).card) = 3*G.card at x
  omega

theorem third_clip (l : Data n s A G a) (size : D.card ≤ b)
    (low : 8 ≤ s) (pass : signed n s = true) :
    scale n*(6*G.card) ≤
      scale n*(2*totalHit D G 3 + overhead n s b + 2*(twoLabels D G).card) +
        rate n s*deficit n A := by
  have second := clip l size (by omega) pass
  have third := third_exact l low D
  linarith only [second,congrArg (fun z => 2*scale n*z) third]

theorem restrict_two (sub : H ⊆ G) (c : ℤ) (D : Block) :
    (twoLabels D H).card ≤ (through G c).card + (twoLabels D (avoids G c)).card := by
  apply count_union
  intro S hs
  obtain ⟨hs,few⟩ := mem_filter.mp hs
  obtain ⟨sh,hit⟩ := mem_filter.mp hs
  by_cases eq : c ∈ S
  · exact .inl (mem_through.mpr ⟨sub sh,eq⟩)
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_avoids.mpr ⟨sub sh,eq⟩,hit⟩,few⟩)

/-- This bound applies to rows whose core
hits a set of at most b points. -/
def Fee (n s b C r : ℕ) (A : Family) : Prop :=
  ∀ {a : ℤ} {P : Family}, Data n s A P a → ShortBound.Hit.Base P b →
    10000*(near P 2).card ≤ 10000*C + r*deficit n A

theorem Fee.use (hf : Fee n s b C r A) (l : Data n s A G a) (size : D.card ≤ b) :
    10000*(twoLabels D G).card ≤ 10000*C + r*deficit n A := by
  let P := PairRay.Hit.touching D G
  have sub : P ⊆ G := filter_subset ..
  have ext : P ∪ A ⊆ G ∪ A := union_subset_union sub Subset.rfl
  have h : Data n s A P a := ⟨l.atlas,l.inside.sub ext,l.good.sub ext,
    fun _ hs => l.crooked (sub hs),fun _ hs => l.big (sub hs)⟩
  exact hf h ⟨D,size,fun _ hs => (mem_filter.mp hs).2⟩

def rounded (x : ℕ) := (2*x+2)/3

def intercept (n s b T C : ℕ) := rounded (2*T + overhead n s b + 2*C)
def gradient (n s r : ℕ) := rounded (rate n s + 2*n*r)

private theorem convert_third {T Z U M L : ℕ}
    (main : scale n*(6*M) ≤ scale n*(2*T + overhead n s b + 2*Z) + rate n s*U)
    (cost : 10000*Z ≤ 10000*C + r*U)
    (reserve : L ≤ M) :
    scale n*(4*L) ≤ scale n*intercept n s b T C + gradient n s r*U := by
  have round (x : ℕ) : 2*x ≤ 3*rounded x := by unfold rounded; omega
  have first := Nat.mul_le_mul_left (scale n) (round (2*T + overhead n s b + 2*C))
  have second := Nat.mul_le_mul_right U (round (rate n s+2*n*r))
  have rem := Nat.mul_le_mul_left (scale n) reserve
  unfold intercept gradient
  unfold scale at *
  linarith only [main,Nat.mul_le_mul_left n cost,first,second,rem]

theorem third_line (l : Data n s A G a) (size : D.card ≤ b)
    (low : 8 ≤ s) (pass : signed n s = true) (hf : Fee n s b C r A) :
    scale n*(4*G.card) ≤
      scale n*intercept n s b (totalHit D G 3) C + gradient n s r*deficit n A :=
  convert_third (third_clip l size low pass) (hf.use l size) le_rfl

theorem third_mixed (l : Data n s A G a) (size : D.card ≤ b)
    (low : 8 ≤ s) (pass : signed n s = true) (hf : Fee n h b C r A)
    (height : ∀ S ∈ avoids G c, h ≤ S.card) :
    scale n*(4*G.card) ≤
      scale n*intercept n s b (totalHit D G 3) (C + (through G c).card) +
        gradient n s r*deficit n A := by
  have sub := avoids_sub G c
  have ext := union_subset_union sub (show A ⊆ A from Subset.rfl)
  have x : Data n h A (avoids G c) a := ⟨l.atlas,l.inside.sub ext,l.good.sub ext,
    fun _ hs => l.crooked (sub hs),fun _ hs => height _ hs⟩
  refine convert_third (third_clip l size low pass) ?_ le_rfl
  have := hf.use x size
  have := restrict_two (show G ⊆ G from Subset.rfl) c D
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
