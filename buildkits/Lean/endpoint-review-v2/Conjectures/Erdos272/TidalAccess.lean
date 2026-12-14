module

public import Conjectures.Erdos272.TidalGain

/-! Couple the step-two shortfall to the exposed pairs on the compressed board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


open WorstPoint
variable {B : Block} {h q j N r : ℕ}

def Access (n : ℕ) (G A : Family) (h q : ℕ) :=
  ∀ r, h ≤ r → ∃ H K b c,
    View n H K b c ∧ Good (G ∪ (A ∪ H)) ∧ Inside n (G ∪ (A ∪ H)) ∧
    (∀ T ∈ H, AP T) ∧ deficit (half n) K ≤ q+2*r*(r+1)

theorem access (w : Witness F n c B) (hN : 300 ≤ n) (hg : G ⊆ F) (ha : A ⊆ F)
    (hk : 2 ≤ k) (hs : k ≤ h+1) (hh : h ≤ 43) :
    Access n G A h (fee F n k) := by
  let D := longProgressions F k 2
  have hd : D ⊆ F := (filter_subset ..).trans (step_sub Subset.rfl _)
  have hl (S) (hs : S ∈ D) : Line S 2 := by
    obtain ⟨hs,he⟩ := mem_byStep.mp (mem_filter.mp hs).1
    rw [← he]
    exact (mem_regular.mp hs).2.1.line
  obtain ⟨b,a,K,v⟩ := view (w.good.sub hd) (w.inside.sub hd) hl
  have hw : G ∪ (A ∪ D) ⊆ F := union_subset hg (union_subset ha hd)
  intro r hr
  refine ⟨D,K,b,a,v,w.good.sub hw,w.inside.sub hw,fun S hS => (hl S hS).ap,?_⟩
  have h₁ := v.atlas.eq
  have h₂ := v.size
  have h₃ : (half n+1)^2 ≤ capacity k ((n-1)/2) + 2*r*(r+1) := by
    rw [capacity,ite_eq_right (by omega),ite_eq_left (by omega),show half n + 1 = (n-1)/2+2 by unfold half; omega]
    have he := Nat.mul_le_mul (show 2*k ≤ 2*(r+1) by omega) (show k-1 ≤ r by omega)
    rw [show 2*(r+1)*r = 2*r*(r+1) by ring] at he
    omega
  change deficit (half n) K ≤ capacity k ((n-1)/2) - 4*D.card + 2*r*(r+1)
  omega

def lifted (N r j : ℕ) := 4*j+up (2*r*(r+1)*unit) (N^2)

theorem lifted_bound (h : deficit (half n) K ≤ q+2*r*(r+1)) (hN : 0 < N) (hn : N ≤ n)
    (hq : q*unit < 4*j*n^2) :
    deficit (half n) K*unit ≤ 4*lifted N r j*(half n)^2 := by
  have hh := (up_ge (a:=2*r*(r+1)*unit) (pow_pos hN 2)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
  have he : n ≤ 2*half n := by unfold half; omega
  have hh' : deficit (half n) K*unit ≤ lifted N r j*n^2 := by
    unfold lifted
    nlinarith only [Nat.mul_le_mul_right unit h,hq,hh]
  nlinarith only [hh',Nat.mul_le_mul_left (lifted N r j) (Nat.pow_le_pow_left he 2)]

end Tidal


end
end Conjectures.Erdos272
