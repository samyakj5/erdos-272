module

public import Conjectures.Erdos272.CrestEnvelope

/-! Use a tangent chosen for the visible board width in the shifted moment estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Crest
open Holes
open scoped Classical
variable {n N M α β Δ z k t r m C X Y q b u L : ℕ} {F A G : Family} {a c : ℤ}

open ShortBound.Dawn (mix mixture saving)
def trial (N Δ z e α β X : ℕ) :=
  mix α β (main (4*Δ+z) (cap Δ α) X) ((unit+z)^2) e + up e N - adjust (cap Δ α) X

theorem charge (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hc : GoodArc (4*Δ+z) (cap Δ α) α β X) (e : ℕ) (c : ℤ) :
    (∑ x ∈ board n, ((exposed n A x).card*unit+z*n^2)^2) ≤
      trial N Δ z e α β X*n^5 + ((exterior n A).erase c).card*(e*n^4) := by
  have h₁ := inside h hb hu hc
  have h₂ := sum_le_sum (s:=exterior n A) (fun x _ => Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right unit (exposed_le n A x)) (z*n^2)) 2)
  rw [sum_const,smul_eq_mul] at h₂
  have ht := mixture h.cut hb.low hb.high (b:=main (4*Δ+z) (cap Δ α) X)
    (p:=(unit+z)^2) (e:=e)
  have he : (exterior n A).card ≤ ((exterior n A).erase c).card+1 := by
    rw [card_erase_eq_ite]
    split <;> omega
  have hp : e ≤ up e N*n := (up_ge hN).trans (Nat.mul_le_mul_left _ hn)
  have hv : (exterior n A).card*e ≤ ((exterior n A).erase c).card*e+up e N*n :=
    (Nat.mul_le_mul_right e he).trans (by rw [add_mul,one_mul]; exact Nat.add_le_add_left hp _)
  have hh : mix α β (main (4*Δ+z) (cap Δ α) X) ((unit+z)^2) e + up e N ≤
      trial N Δ z e α β X + adjust (cap Δ α) X := by unfold trial; omega
  rw [← sum_sdiff h.sub,show board n \ region A = exterior n A from rfl]
  nlinarith only [h₁,h₂,Nat.mul_le_mul_right (n^4) ht,Nat.mul_le_mul_right (n^4) hv,
    Nat.mul_le_mul_right (n^5) hh]

def square (N Δ u t L α β X : ℕ) :=
  let b := Dawn.square N Δ u t L α β
  let z := 2*t*u
  if GoodArc (4*Δ+z) (cap Δ α) α β X
  then min b (trial N Δ z (saving u t L) α β X) else b

theorem shifted (h : Atlas n A a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2) (L u t X : ℕ) (c : ℤ) :
    (∑ x ∈ board n, ((exposed n A x).card*unit+2*t*u*n^2)^2) ≤
      square N Δ u t L α β X*n^5 + ((exterior n A).erase c).card*(saving u t L*n^4) := by
  have prior := Dawn.shifted h hb hN hn hu L u t c
  unfold square
  dsimp only
  split
  case isFalse => exact prior
  next hc =>
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _),← min_add_add_right]
    exact le_min prior (charge h hb hN hn hu hc _ _)

theorem weighted (l : Data n k A G a) (hb : Pine.Band n A α β)
    (hN : 0 < N) (hn : N ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : PairRay.RankPrime.total n k*unit ≤ u*n^2) (ht : t < k)
    (hc : ∀ x ∈ board n, x ≠ c → 2*mass G (rowWeight k t) x*unit ≤ L*n^2)
    (hf : n*square N Δ u t L α β X ≤ 4*M*M) :
    (∑ S ∈ G, rowWeight k t S)*unit ≤ M*n^2 := by
  have hne (S : Block) (hs : S ∈ G) : S.Nonempty :=
    card_pos.mp (by have := l.big hs; omega)
  have hm := square_mass (l.good.sub subset_union_left) (l.inside.sub subset_union_left)
    hne (rowWeight k t)
  have hh := sum_le_sum (s:=board n) (fun x hx => Dawn.point l hv ht hx (hc x hx))
  have hh' : (board n).filter (· ∈ (exterior n A).erase c) = (exterior n A).erase c := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr ((erase_subset ..).trans sdiff_subset)
  rw [sum_add_distrib,← sum_filter,hh',sum_const,smul_eq_mul] at hh
  have hw := Nat.le_of_add_le_add_right
    (hh.trans (shifted l.atlas hb hN hn hu L u t X c))
  have he : (∑ x ∈ board n, (2*mass G (rowWeight k t) x*unit)^2) =
      4*unit^2*(∑ x ∈ board n, (mass G (rowWeight k t) x)^2) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he] at hw
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  nlinarith only [hw,Nat.mul_le_mul_left (4*unit^2) hm,Nat.mul_le_mul_right (n^4) hf]


end ShortBound.Crest
end
end Conjectures.Erdos272
