module

public import Conjectures.Erdos272.TidalBonus
public import Conjectures.Erdos272.Surf

/-! The exceptional rows pay for a single center column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Swell
open Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L δ N M Δ α β σ : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def charge (k t u : ℕ) := up (unit+2*t*u) (2*(k-1-t))

theorem single_cost (hk : k ≤ S.card) (ht : t < k) (δ : ℕ) :
    (k-1-t)*clipped t S ≤ adaptive (k+δ) t S := by
  have hf : clipped t S ≤ t := min_le_left ..
  rw [adaptive,rowWeight,mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem center_cost (l : Data n k A G a) (hc : c ∈ board n)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2)
    (ht : t+1 < k) :
    (∑ S ∈ through G c, clipped t S)*unit ≤ charge k t u*n^2 := by
  have h₀ := sum_le_sum (s:=through G c)
    (fun _ hs => single_cost (l.big (through_sub G c hs)) (by omega : t < k) δ)
  rw [← mul_sum] at h₀
  have h₁ := adaptive_admit l.good l.inside subset_union_right (fun _ hi => (l.atlas.line hi).ap)
    subset_union_left (fun _ hs => l.big hs) (by omega : t < k) hc δ
  have hd : 0 < 2*(k-1-t) := by omega
  have h₂ : unit+2*t*u ≤ charge k t u*(2*(k-1-t)) := up_ge hd
  unfold mass at h₁
  apply mul_cancel hd
  nlinarith only [Nat.mul_le_mul_right (2*unit) h₀,Nat.mul_le_mul_right unit h₁,
    Nat.mul_le_mul_right unit (exposed_le n A c),Nat.mul_le_mul_left (2*t) hv,
    Nat.mul_le_mul_right (n^2) h₂]

theorem reserve (l : Data n k A G a) (c : ℤ)
    (hh : ∀ S ∈ G, c ∉ S → k+δ ≤ S.card) (ht : t < k) :
    (∑ S ∈ G, rowWeight k t S) + δ*(∑ S ∈ G, clipped t S) ≤
      (∑ S ∈ G, adaptive (k+δ) t S) + δ*(∑ S ∈ through G c, clipped t S) := by
  have he (S : Block) (hs : S ∈ G) :
      rowWeight k t S+δ*clipped t S ≤
      adaptive (k+δ) t S+δ*(if c ∈ S then clipped t S else 0) := by
    have hn := l.big hs
    have hf : clipped t S ≤ t := min_le_left ..
    unfold adaptive rowWeight
    split
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    next hc =>
      rw [min_eq_right (hh S hs hc),mul_zero,add_zero,
        show k+δ-(clipped t S+1)=k-(clipped t S+1)+δ by omega,mul_add,mul_comm δ]
  have hd := sum_le_sum he
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter] at hd
  exact hd

def loss (N M k t Δ lo hi σ δ u : ℕ) :=
  Surf.loss N M k t Δ lo hi σ +
    δ*(Surf.cost N M k M t Δ lo hi σ + charge k t u)

theorem full (hcR : Surf.Valid Δ α β σ) (hcN : 300 ≤ N)
    (hband : Pine.Band n A α β) (l : Data n k A G a) (hs : 6 ≤ k)
    (hn : N ≤ n) (hM : n ≤ M) (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : 3*t ≤ k+1)
    (hc : c ∈ board n) (hh : ∀ S ∈ G, c ∉ S → k+δ ≤ S.card)
    (hv : PairRay.RankPrime.total n (k+δ)*unit ≤ u*n^2) :
    (t*(k+δ-1-t)*G.card)*unit ≤ (∑ S ∈ G, adaptive (k+δ) t S)*unit +
      loss N M k t Δ α β σ δ u*n^2 := by
  have h₀ := Surf.full_weighted hcR hcN hband l hs hn hM hu hk
  have h₁ := Surf.normal_direct hcR hcN hband l hs hn hM hu hk
  have h₂ := center_cost l hc hv (by omega : t+1 < k)
  have h₃ := reserve l c hh (by omega : t < k)
  have h₄ := layers G t
  rw [running_eq] at h₁
  rw [show k+δ-1-t=k-1-t+δ by omega]
  unfold loss
  nlinarith only [h₀,Nat.mul_le_mul_left δ h₁,Nat.mul_le_mul_left δ h₂,
    Nat.mul_le_mul_right unit h₃,congrArg (fun x => δ*x*unit) h₄]

end Swell

end
end Conjectures.Erdos272
