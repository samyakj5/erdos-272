module

public import Conjectures.Erdos272.PathReef
public import Conjectures.Erdos272.ReefPair
public import Conjectures.Erdos272.SealCouple

/-! Combine the two disjoint pairs of steps without changing the other costs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Surf.SealRate
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Hit (Base)
open Ledge (Lane volume)
open Sleet (roll)
def price (N M k H t Δ α β u i : ℕ) := (Sleet.SealRate.roll N M k H Δ α β u (i+1) t).1

def save (N M k H t Δ α β u d : ℕ) :=
  if 2 ≤ t ∧ 6*(k-t) ≤ N ∧ Atoll.suitable N u (t-1) (2*d) then
     price N M k H t Δ α β u (d-1)+price N M k H t Δ α β u (2*d-1) -
       Reef.offer N M k H (t-1) d α (Terrace.shade N (t*(2*d)) Δ α β u)
  else 0

theorem paired (hr : Atoll.Valid Δ α β u) (hN : 300 ≤ N)
    (hb : Pine.Band n A α β) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : 3*t ≤ k+1) (hd : Lane d) :
    volume G t d * unit + volume G t (2*d)*unit + save N M k H t Δ α β u d*n ≤
      (running (Atoll.labels n k d A a) t*unit + price N M k H t Δ α β u (d-1)*n) +
      (running (Atoll.labels n k (2*d) A a) t*unit + price N M k H t Δ α β u (2*d-1)*n) := by
  have hp : 0 < d := by rcases hd with h|h <;> omega
  have old (e : ℕ) (he : 0 < e) :
      volume G t e*unit ≤ running (Atoll.labels n k e A a) t*unit +
        price N M k H t Δ α β u (e-1)*n := by
    unfold price
    rw [Nat.sub_add_cancel he]
    exact (Sleet.SealRate.rolling hr hN hb l hH hD hn hM he hu hk).1
  have h₁ := old d hp
  have h₂ := old (2*d) (by omega)
  unfold save
  split
  case isFalse => simpa using Nat.add_le_add h₁ h₂
  next he =>
    have ht : t-1+1=t := by omega
    have hh := Reef.PathRate.paired l (by omega : 3*(t-1)+2 ≤ k) (by omega) hd hb hN hn hM hD hu hr he.2.2
    rw [ht,add_mul,add_mul] at hh
    rw [Nat.sub_mul,add_mul]
    omega

theorem sum_pairs {U V : ℕ → ℕ} {p q J : ℕ} (h : ∀ i, U i ≤ V i)
    (hp : U 0 + U 1 + p ≤ V 0 + V 1) (hq : U 2 + U 5 + q ≤ V 2 + V 5)
    (hJ : 6 ≤ J) :
    (∑ j ∈ range J, U j) + (p+q) ≤ ∑ j ∈ range J, V j := by
  induction J, hJ using Nat.le_induction with
  | base =>
    have h₁ := h 3
    have h₂ := h 4
    simp only [sum_range_succ,sum_range_zero]
    omega
  | succ i _ ih =>
    have := h i
    rw [sum_range_succ,sum_range_succ]
    omega

def discount (N M k H t Δ α β u : ℕ) :=
  save N M k H t Δ α β u 1 + save N M k H t Δ α β u 3

theorem total (hr : Atoll.Valid Δ α β u) (hN : 300 ≤ N)
    (hb : Pine.Band n A α β) (l : Data n k A G a) (hH : 0 < H) (hD : Base G H)
    (hn : N ≤ n) (hM : n ≤ M) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : 3*t ≤ k+1) (hkt : t<k) :
    (∑ j ∈ range (n/(k-t)), running (fun i => (atStep G i (j+1)).card) t*unit) +
      discount N M k H t Δ α β u*n ≤
      ∑ j ∈ range (n/(k-t)), (running (Atoll.labels n k (j+1) A a) t*unit +
        price N M k H t Δ α β u j*n) := by
  have hstep (j : ℕ) :
      running (fun i => (atStep G i (j+1)).card) t*unit ≤
        running (Atoll.labels n k (j+1) A a) t*unit + price N M k H t Δ α β u j*n :=
    (Sleet.SealRate.rolling hr hN hb l hH hD hn hM (Nat.succ_pos j) hu hk).1
  by_cases hh : 6*(k-t) ≤ N
  case neg =>
    have hd : discount N M k H t Δ α β u = 0 := by simp [discount,save,hh]
    rw [hd,zero_mul,add_zero]
    exact sum_le_sum (fun j _ => hstep j)
  rw [discount,add_mul]
  exact sum_pairs hstep (paired hr hN hb l hH hD hn hM hu hk (by unfold Lane; decide : Lane 1))
    (paired hr hN hb l hH hD hn hM hu hk (by unfold Lane; decide : Lane 3))
    ((Nat.le_div_iff_mul_le (by omega)).mpr (hh.trans hn))

end ShortBound.Surf.SealRate
end
end Conjectures.Erdos272

