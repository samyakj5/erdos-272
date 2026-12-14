module

public import Conjectures.Erdos272.LagoonBluff
public import Conjectures.Erdos272.LagoonMiniTree

/-! Check packed step prices for nonuniform second witnesses. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.LagoonMiniBluff
open Spark Foam Fuse Bluff
open Lagoon (rate center outer)
open GramCheck (level)
variable {N M m p L k H v Δ low t q u α β X : ℕ}

def throughMini (N M m k t Δ α β u : ℕ) :=
  if t=1 then Lagoon.rate N (2*m) 0 (m*(m+3)) 2 else
  up (center N m t+Foam.coreCost N M k t Δ α β u) t

def bridge (code N M m k H v t q Δ α β u : ℕ) :=
  throughMini N M m k t Δ α β u +
    up (outer N (H-1) q + qcost code N M v (H-1) q Δ α β u) q


def miniWeight (code : ℕ) (lift : Bool) (b : Mid.Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := qloss code b.N b.M (level lift k) t Δ α β σ
  let Z := HitCheck.room b H low * (t*(level lift k-1-t))
  let L := ShortBound.Lagoon.limit b.N b.M (level lift k) H t
  decide (2 ≤ t ∧ t ≤ 8 ∧ H ≤ b.N ∧ t+1 < level lift k ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*ShortBound.Crest.square b.N Δ b.pt t L α β X ≤ 4*(Z-P)*(Z-P))

def entry (code N M m p L k H v Δ low t q u α β : ℕ) : Bool :=
  let b := min β (Maple.exteriorCost Δ)
  if 9 ≤ q then decide (Atoll.Valid Δ α b u) &&
    miniWeight code false ⟨N,M,m,k,p,L,false⟩ k H Δ low t α b u (q-9)
  else decide (Atoll.Valid Δ α b u ∧ 6 ≤ k ∧ 2 ≤ H ∧ H < v ∧ 6 ≤ v ∧
    3*t ≤ k+1 ∧ 1 ≤ t ∧ t ≤ 8 ∧ 3*q ≤ v+1 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    bridge code N M m k H v t q Δ α b u ≤ L+low)



theorem bridge_le {code : ℕ} :
    Lagoon.bridge N M m k H v t q Δ α β u ≤ bridge code N M m k H v t q Δ α β u := by
  simp only [Lagoon.bridge, Lagoon.throughMini, bridge, throughMini, Foam.core_eq, ← Foam.cost_eq]
  exact Nat.add_le_add_left (Fuse.upper (Nat.add_le_add_left bound _)) _

theorem weight_le {b : Mid.Policy} {code : ℕ}
    (h : miniWeight code false b k H Δ low t α β u X = true) :
    Lagoon.miniWeight false b k H Δ low t α β u X = true := by
  simp only [miniWeight, Lagoon.miniWeight, decide_eq_true_eq, ← Foam.loss_eq] at h ⊢
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  have hm := loss_bound (code:=code) (N:=b.N) (M:=b.M) (k:=level false k)
    (t:=t) (Δ:=Δ) (lo:=α) (hi:=β) (u:=u)
  refine ⟨ha,hb,hc,hd,he,hf,hm.trans hg,hh.trans ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hm _))
    (Nat.sub_le_sub_left hm _)

theorem certify (code : ℕ) (hc : entry code N M m p L k H v Δ low t q u α β = true) :
    Lagoon.entry N M m p L k H v Δ low t q u α β = true := by
  simp only [entry,Lagoon.entry] at hc ⊢
  split at hc
  next ha =>
    rw [ite_eq_left ha]
    rw [Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1,weight_le hc.2⟩
  next ha =>
    rw [ite_eq_right ha]
    simp only [decide_eq_true_eq] at hc ⊢
    obtain ⟨a,b,c,d,e,f,g,h,i,j,l,z⟩ := hc
    exact ⟨a,b,c,d,e,f,g,h,i,j,l,bridge_le.trans z⟩

end ShortBound.LagoonMiniBluff
end
end Conjectures.Erdos272
