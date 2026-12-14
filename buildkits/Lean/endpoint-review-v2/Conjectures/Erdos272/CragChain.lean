module

public import Conjectures.Erdos272.CragNeeds
public import Conjectures.Erdos272.CragPoint

/-! Step through a finite partition of the exterior and refine the ordinary deficit. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {F A G : Family} {n N M k H m v L P Δ α β j i t q u b D R U : ℕ}
variable {c x a : ℤ} {B Y : Block}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open Cliff CloseRows Quay
variable {low mid g V : ℕ}

def outside (N M H v q Δ α β u : ℕ) :=
  up (outer N (H-1) q + Surf.cost N M v (H-1) q Δ α β u) q

def inside (N M m k t Δ α β u : ℕ) :=
  up (center N m t + coreCost N M k t Δ α β u) t

structure Inputs (N M m k H v L P b n U V : ℕ) (A : Family) : Prop where
  upper : ∀ α β Δ, Pine.Band n A α β → deficit n A*unit ≤ 4*Δ*n^2 →
    Pine.Band n A α (min β (Maple.exteriorCost Δ))
  large : 0 < n
  off : ∀ q u Δ α β, Atoll.Valid Δ α β u → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 → 3*q ≤ v+1 → 2 ≤ q → q ≤ 8 →
    U*unit ≤ outside N M H v q Δ α β u*n^2
  on : ∀ t u Δ α β, Atoll.Valid Δ α β u → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 → 6 ≤ k → 3*t ≤ k+1 → 2 ≤ t → t ≤ 8 →
    V*unit ≤ inside N M m k t Δ α β u*n^2
  bad : ∀ g, g = 0 ∨ V*unit + g*n^2 ≤ b*n^2 → Needs n (deficit n A) U L P g

def entry (N M m k H v L P b Δ low t q u α β : ℕ) : Bool :=
  let z := min β (Maple.exteriorCost Δ)
  let y := outside N M H v q Δ α z u
  let g := if t = 0 then 0 else b-inside N M m k t Δ α z u
  decide (Atoll.Valid Δ α z u ∧ 3*q ≤ v+1 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    (t = 0 ∨ 6 ≤ k ∧ 3*t ≤ k+1 ∧ 2 ≤ t ∧ t ≤ 8) ∧
    (y + unit ≤ L+g+low ∨ 23*y + Δ ≤ P+3*g))

theorem one (l : Inputs N M m k H v L P b n U V A) (hb : Pine.Band n A α β)
    (hd : deficit n A*unit ≤ 4*Δ*n^2)
    (he : entry N M m k H v L P b Δ low t q u α β = true) :
    deficit n A*unit < 4*low*n^2 := by
  let z := min β (Maple.exteriorCost Δ)
  let y := outside N M H v q Δ α z u
  let g := if t = 0 then 0 else b-inside N M m k t Δ α z u
  have hi := l.upper _ _ _ hb hd
  unfold entry at he
  dsimp only at he
  obtain ⟨ha,hq,hq₀,hq₁,ht,hw⟩ := of_decide_eq_true he
  have hv : U*unit ≤ y*n^2 := l.off q u Δ α z ha hi hd hq hq₀ hq₁
  have hg : g = 0 ∨ V*unit + g*n^2 ≤ b*n^2 := by
    rcases ht with rfl|⟨hk,hs,hl,hu⟩
    · exact .inl rfl
    by_cases hn : b ≤ inside N M m k t Δ α z u
    · left; unfold g; split <;> omega
    right
    have hx : V*unit ≤ inside N M m k t Δ α z u*n^2 := l.on _ _ _ _ _ ha hi hd hk hs hl hu
    have h : inside N M m k t Δ α z u + g ≤ b := by unfold g; split <;> omega
    exact (Nat.add_le_add_right hx _).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ h)
  obtain ⟨hx,hy⟩ := l.bad g hg
  change y+unit ≤ L+g+low ∨ 23*y+Δ ≤ P+3*g at hw
  rcases hw with hr|hj
  · nlinarith only [hx,hv,Nat.mul_le_mul_right (n^2) hr]
  nlinarith only [hy,hv,hd,Nat.mul_le_mul_right (n^2) hj]

def ChainAt (N M m k H v L P b Δ α β : ℕ) :=
  ∀ {n U V A}, Inputs N M m k H v L P b n U V A → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 → False

theorem ChainAt.cons (he : entry N M m k H v L P b Δ low t q u α β = true)
    (next : ChainAt N M m k H v L P b low α β) :
    ChainAt N M m k H v L P b Δ α β := by
  intro n U V A l hb hd
  exact next l hb (le_of_lt (one l hb hd he))

theorem ChainAt.endAt (he : entry N M m k H v L P b Δ 0 t q u α β = true) :
    ChainAt N M m k H v L P b Δ α β := by
  intro n U V A l hb hd
  have := one l hb hd he
  omega

theorem ChainAt.close (he : min β (Maple.exteriorCost Δ) < α) :
    ChainAt N M m k H v L P b Δ α β := by
  intro n U V A l hb hd
  have hx := l.upper _ _ _ hb hd
  exact (Nat.mul_lt_mul_of_pos_right he l.large).not_ge (hx.low.trans hx.high)

theorem ChainAt.split (left : ChainAt N M m k H v L P b Δ α mid)
    (right : ChainAt N M m k H v L P b Δ mid β) : ChainAt N M m k H v L P b Δ α β := by
  intro n U V A l hb hu
  by_cases he : (exterior n A).card*unit ≤ mid*n
  · exact left l ⟨hb.low,he⟩ hu
  exact right l ⟨le_of_not_ge he,hb.high⟩ hu

def Covers (N M m k H v L P b : ℕ) := ChainAt N M m k H v L P b 254000 0 unit

end Crag
end
end Conjectures.Erdos272

