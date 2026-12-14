module

public import Conjectures.Erdos272.DawnPoint

/-! Combine the witness cap with the exterior-conditioned degree estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Dawn
open Holes
open scoped Classical
variable {n N M k H t Δ u α β L p b r x e : ℕ} {A F G : Family} {a c : ℤ}

def mix (α β b p e : ℕ) :=
  up (unit*b+β*(p-(b+e))-α*(b+e-p)) unit

theorem mixture (hc : x+r=n) (hl : α*n ≤ x*unit) (hh : x*unit ≤ β*n) :
    r*b+x*p ≤ mix α β b p e*n + x*e := by
  have hs : unit*b+β*(p-(b+e)) ≤ mix α β b p e*unit+α*(b+e-p) :=
    Nat.sub_le_iff_le_add.mp (up_ge unit_pos)
  apply mul_cancel unit_pos
  rcases le_total p (b+e) with hp|hp
  · rw [Nat.sub_eq_zero_of_le hp,mul_zero,add_zero] at hs
    nlinarith only [Nat.mul_le_mul_right n hs,Nat.mul_le_mul_right (b+e-p) hl,
      congrArg (fun v => v*x*unit) (Nat.sub_add_cancel hp),congrArg (fun v => v*b*unit) hc]
  rw [Nat.sub_eq_zero_of_le hp,mul_zero,add_zero] at hs
  nlinarith only [Nat.mul_le_mul_right n hs,Nat.mul_le_mul_right (p-(b+e)) hh,
    congrArg (fun v => v*x*unit) (Nat.sub_add_cancel hp),congrArg (fun v => v*b*unit) hc]

def start (Δ α β e : ℕ) :=
  if 4*β ≤ unit then mix α β (Holes.Dawn.base Δ) Holes.Dawn.outsidePrice e
  else mix α β (Mill.momentPart Δ) (Mill.momentPart Δ) e

theorem adjusted (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (e : ℕ) :
    (∑ x ∈ board n, (exposed n A x).card^2)*unit^2 ≤
      (start Δ α β e*n+(exterior n A).card*e)*n^4 := by
  unfold start
  split
  next hh =>
    have hq : 4*(exterior n A).card ≤ n := by
      apply mul_cancel unit_pos
      nlinarith only [Nat.mul_le_mul_left 4 hb.high,Nat.mul_le_mul_right n hh]
    exact (Holes.Dawn.scaled h hq hu).trans
      (Nat.mul_le_mul_right _ (mixture h.cut hb.low hb.high))
  apply (Mill.base_moment h hu).trans
  have hp : (region A).card*Mill.momentPart Δ+(exterior n A).card*Mill.momentPart Δ ≤
      mix α β (Mill.momentPart Δ) (Mill.momentPart Δ) e*n+(exterior n A).card*e :=
    mixture h.cut hb.low hb.high
  rw [← add_mul,add_comm (region A).card,h.cut] at hp
  nlinarith only [Nat.mul_le_mul_right (n^4) hp]

def square (N Δ u t L α β : ℕ) :=
  let e := saving u t L
  let z := 2*t*u
  start Δ α β e + up e N + 2*z*min unit (6*Δ) + z*z

theorem shifted (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2) (L u t : ℕ) (c : ℤ) :
    (∑ x ∈ board n, ((exposed n A x).card*unit+2*t*u*n^2)^2) ≤
      square N Δ u t L α β*n^5 + ((exterior n A).erase c).card*(saving u t L*n^4) := by
  let e := saving u t L
  have hs := adjusted h hb hu e
  have ht := Nat.mul_le_mul_right (2*(2*t*u)*n^2) (total h hu)
  have he : (exterior n A).card ≤ ((exterior n A).erase c).card+1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have hp : e ≤ up e N*n := (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  have hv : (exterior n A).card*e ≤ ((exterior n A).erase c).card*e+up e N*n :=
    (Nat.mul_le_mul_right e he).trans (by rw [add_mul,one_mul]; exact Nat.add_le_add_left hp _)
  simp_rw [add_sq,sum_add_distrib,← sum_mul,← mul_sum,sum_const,smul_eq_mul,card_board,
    mul_pow (Finset.card _) unit]
  simp_rw [← sum_mul]
  unfold square
  dsimp only
  unfold e at hs hv
  nlinarith only [hs,ht,Nat.mul_le_mul_right (n^4) hv]

theorem weighted (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : PairRay.RankPrime.total n k*unit ≤ u*n^2) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ c → 2*mass G (rowWeight k t) x*unit ≤ L*n^2)
    (hf : n*square N Δ u t L α β ≤ 4*M*M) :
    (∑ S ∈ G, rowWeight k t S)*unit ≤ M*n^2 := by
  have hne (S : Block) (hs : S ∈ G) : S.Nonempty :=
    card_pos.mp (by have := l.big hs; omega)
  have hm := square_mass (l.good.sub subset_union_left) (l.inside.sub subset_union_left)
    hne (rowWeight k t)
  have hh := sum_le_sum (s:=board n) (fun x hx => point l hv ht hx (hc x hx))
  have hh' : (board n).filter (· ∈ (exterior n A).erase c) = (exterior n A).erase c := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr ((erase_subset ..).trans sdiff_subset)
  rw [sum_add_distrib,← sum_filter,hh',sum_const,smul_eq_mul] at hh
  have hw := Nat.le_of_add_le_add_right
    (hh.trans (shifted l.atlas hb hN hn hu L u t c))
  have he : (∑ x ∈ board n, (2*mass G (rowWeight k t) x*unit)^2) =
      4*unit^2*(∑ x ∈ board n, (mass G (rowWeight k t) x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he] at hw
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [hw,Nat.mul_le_mul_left (4*unit^2) hm,Nat.mul_le_mul_right (n^4) hf]

end ShortBound.Dawn
end
end Conjectures.Erdos272
