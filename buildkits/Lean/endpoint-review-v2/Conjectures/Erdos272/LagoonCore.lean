module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.QuayRate
public import Conjectures.Erdos272.SleetPrice

/-! Separate estimates for crooked rows meeting or avoiding the selected point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Lagoon
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

def rate (N p b L v : ℕ) :=
  up ((p*N+b-L)*unit) (v*N^2)

theorem normalize (hN : 0 < N) (hn : N ≤ n) (hv : 0 < v)
    (hh : v*R + L ≤ p*n+b) (hL : 2*L ≤ p*N) :
    R*unit ≤ rate N p b L v*n^2 := by
  let q := p*N+b-L
  have hq : q+L=p*N+b := Nat.sub_add_cancel (by omega)
  have hx : v*R ≤ q+p*(n-N) := by
    nlinarith only [hh,hq,congrArg (fun x => p*x) (Nat.sub_add_cancel hn)]
  have h₂ : p*N ≤ 2*q := by omega
  have h₃ : (v*R)*N^2 ≤ q*n^2 := by
    nlinarith only [Nat.mul_le_mul_right (N^2) hx,
      Nat.mul_le_mul_right ((n-N)*N) h₂,Nat.zero_le (q*(n-N)^2),
      congrArg (fun x => q*x^2) (Nat.sub_add_cancel hn)]
  have h₄ : q*unit ≤ rate N p b L v*(v*N^2) := up_ge (Nat.mul_pos hv (pow_pos hN 2))
  apply mul_cancel (Nat.mul_pos hv (pow_pos hN 2))
  nlinarith only [Nat.mul_le_mul_right unit h₃,Nat.mul_le_mul_right (n^2) h₄]

def center (N m t : ℕ) :=
  rate N (2*m) (m*(1+2*PairRay.Channel.channelBase t)+2*PairRay.Channel.channelExcess t) (m^2) 2

def outer (N j t : ℕ) :=
  rate N (j^2) (j*(j*PairRay.Channel.channelBase t+PairRay.Channel.channelExcess t)) (j^3) 1

theorem center_le (h : Witness F n c B) (hg : G ⊆ F)
    (hN : 0 < N) (hn : N ≤ n) (hn' : n ≤ 368)
    (hm : B.card ≤ m) (hm' : m ≤ N) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    PairRay.Hit.totalHit {c} (through G c) t*unit ≤ center N m t*n^2 := by
  have hs := (through_sub G c).trans hg
  obtain ⟨hB,hx⟩ := mem_avoids.mp h.misses
  have he := PairRay.Ridge.hit (PairRay.Channel.rates hn' ht ht') (h.good.sub hs) (h.inside.sub hs)
    (W:=board n) (fun _ hS => h.inside (hs hS)) Subset.rfl (star_through G c)
    (mem_singleton_self c) h.point hx (fun _ hS => h.good.hits hB (hs hS) (h.good.ne h.many hB))
    hm (by rw [card_board]; omega)
  rw [card_board] at he
  apply normalize hN hn (by decide : 0 < 2)
  · linarith only [he]
  nlinarith only [Nat.mul_le_mul_left m hm']

theorem outer_le (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F)
    (hN : 0 < N) (hn : N ≤ n) (hn' : n ≤ 368)
    (hh : Y.card < B.card) (hy : Y.card-1 ≤ j) (hj : 2*j ≤ N) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    PairRay.Hit.totalHit (Y.erase c) (avoids G c) t*unit ≤ outer N j t*n^2 := by
  have he := PairRay.Ridge.rest (PairRay.Channel.rates hn' ht ht') h z ((avoids_sub G c).trans hg)
    (fun _ hS => (mem_avoids.mp hS).2) hh hy (hj.trans hn)
  apply normalize hN hn (by decide : 0 < 1)
  · linarith only [he]
  nlinarith only [Nat.mul_le_mul_left (j^2) hj]

end ShortBound.Lagoon

end
end Conjectures.Erdos272
