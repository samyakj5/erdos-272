module

public import Conjectures.Erdos272.LagoonBound
public import Conjectures.Erdos272.LagoonGate

/-! Choose independent clipping levels through and away from the largest witness. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.LagoonShift
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

open Mid (Policy)
open Lagoon (cut)
open Bar (Short)
open GramCheck (level)

def Support (lift : Bool) (F : Family) (k r : ℕ) := lift=false → Short F k r

def budget (lift : Bool) (N M k H r m v t q Δ α β u : ℕ) :=
  if lift then Lagoon.total N M (level lift k) (H-1) m v t q Δ α β u
  else total N M k H r m v t q Δ α β u

theorem total_bound {lift : Bool} (hc : Support lift F Y.card r) (hr : r=1 ∨ r=2)
    (hR : Atoll.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 368)
    (hB : B.card ≤ m) (hB' : m ≤ N) (hV : v ≤ B.card) (hh : Y.card < B.card)
    (hl : k ≤ Y.card) (hy : Y.card ≤ H) (hj : 2*H ≤ N)
    (hk : 6 ≤ level lift k) (ht : 3*t ≤ level lift k+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8)
    (hv : 6 ≤ v) (hq : 3*q ≤ v+1) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 8) :
    G.card*unit ≤ budget lift N M k H r m v t q Δ α β u*n^2 := by
  unfold budget
  split
  next hℓ =>
    have hj' : 0 < H-1 := by simp [level,hℓ] at hk;omega
    exact Lagoon.total_bound hR hb h z hg l hu hN hn hM hm hB hB' hV hh
      (Nat.sub_le_sub_right hy 1) (by omega) hj' hk ht ht₀ ht₁ hv hq hq₀ hq₁
  next hℓ =>
    have hs := Lagoon.center_cost hR hb h hg l hu hN hn hM hm hB hB' hk ht ht₀ ht₁
    simp [level,hℓ] at hs hk l
    have hx := outer_cost (hc (by simp [hℓ])) hr hR hb h z hg l hu hN hn hM hm hV hh
      (by omega) hl hy hj hv hq hq₀ hq₁
    rw [← split_through G c,add_mul,total,add_mul]
    exact Nat.add_le_add hs hx

def above (lift : Bool) (b : Policy) (k H r Δ α β u i v : ℕ) : Bool :=
  let m := cut b i
  let t := i/10%10
  let q := i%10
  decide (b.ep ≤ m ∨ (H ≤ m ∧ b.ep ≤ b.N ∧ 2*H ≤ b.N ∧
    3*t ≤ level lift k+1 ∧ 2 ≤ t ∧ t ≤ 8 ∧ 6 ≤ m+1 ∧ 3*q ≤ m+2 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    budget lift b.N b.M k H r b.ep (m+1) t q Δ α β u ≤ v))
variable {b₀ : Policy}

theorem above_bound {lift : Bool} (hc : Support lift F Y.card r) (hr : r=1 ∨ r=2)
    (hR : Atoll.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n (level lift k) A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ b₀.N)
    (hn : b₀.N ≤ n) (hM : n ≤ b₀.M) (hm : n ≤ 368)
    (hs : B.card ≤ b₀.ep) (hk : 6 ≤ level lift k) (hl : k ≤ Y.card) (hH : Y.card ≤ H)
    (ha : above lift b₀ k H r Δ α β u i v = true) (hv : cut b₀ i < B.card) :
    G.card*unit ≤ v*n^2 := by
  unfold above at ha
  dsimp only at ha
  simp only [decide_eq_true_eq] at ha
  rcases ha with he|⟨he,h₁,h₂,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
  · omega
  exact (total_bound hc hr hR hb h z hg l hu hN hn hM hm hs h₁ hv (by omega)
    hl hH h₂ hk h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).trans (Nat.mul_le_mul_right _ h₁₁)

end ShortBound.LagoonShift

end
end Conjectures.Erdos272
