module

public import Conjectures.Erdos272.GulfStripe
public import Conjectures.Erdos272.AtollCost

/-! Book the cost of an exceptional boundary strip separately from the main exposure budget. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll.GulfRate
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def extra (N M k s d Δ α β u : ℕ) :=
  if (k-s-2)*d*unit ≤ α*N ∨ secured N M k s d β u then 0 else
  let raw := AtollReach.GulfRate.chargeAt N 0 k s Δ M d α β 0 - α
  if eligible N k s d u then min raw (up ((s+1)*d*unit) N) else raw

theorem excess (h : Atlas n A a) (haveN : 300 ≤ N) (hn : N ≤ n) (hm : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A α β) (hr : Valid Δ α β u)
    (hd : (k-s-2)*d ≤ n) :
    (zone n k s d A a).card*unit ≤ (Holes.allowed n A ((k-s-2)*d)).card*unit +
      extra N M k s d Δ α β u*n := by
  unfold extra
  split
  next hc =>
    rw [zero_mul,add_zero]
    refine Nat.mul_le_mul_right _ (card_le_card ?_)
    rcases hc with ht|ht
    · exact full (Nat.le_of_mul_le_mul_right
        ((ht.trans (Nat.mul_le_mul_left _ hn)).trans hb.low) unit_pos)
    exact safe_sub (safe h haveN hn hm hu hb hr ht)
  next =>
    have hl := hb.low.trans (Nat.mul_le_mul_right unit (card_le_card (include_exterior hd)))
    have hx := AtollReach.GulfRate.exposed (d:=d) N 0 h hb (haveN.trans hn) (by omega : 0 < M)
      ((Nat.mul_le_mul_left d hm).trans_eq (mul_comm ..)) hu k s 0
    rw [show extent N M k s d β 0 0=k-2*s-3 by
      simp [extent,secured,eligible,suitable,Spur.extent]] at hx
    have he := (Nat.mul_le_mul_right unit (card_le_card (zone_sub (a:=a)))).trans hx
    let raw := AtollReach.GulfRate.chargeAt N 0 k s Δ M d α β 0 - α
    have hw : (zone n k s d A a).card*unit ≤
        (Holes.allowed n A ((k-s-2)*d)).card*unit + raw*n := by
      unfold raw
      rw [Nat.sub_mul _ α n]
      omega
    dsimp only
    split
    case isFalse => exact hw
    next hv =>
      rw [min_mul_of_nonneg _ _ (Nat.zero_le n),← min_add_add_left]
      refine le_min hw ?_
      have ht := one_end (budget h haveN hn hu hb hr hv) hd
      have hr' := (up_ge (a:=(s+1)*d*unit) (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
      exact (Nat.mul_le_mul_right unit ht).trans (by rw [add_mul]; exact Nat.add_le_add_left hr' _)

def quota (N M k Δ lo hi u s : ℕ) :=
  if s=0 then 0 else
    allowance N M (k-s-2) (k-s-1) Δ lo hi +
      up (running (fun j => extra N M k s (j+1) Δ lo hi u) (M/(k-s-1))) N

end ShortBound.Atoll.GulfRate

end
end Conjectures.Erdos272

