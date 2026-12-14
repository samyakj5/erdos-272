module

public import Conjectures.Erdos272.DescentTwinSum

/-! Both endpoint overlaps have the largest possible slot count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.DescentArm
open scoped Classical
open ShortBound WorstPoint

def twinSlots (k b : ℕ) := (k-1)^2+b

variable {k b j m r t v Q E a d C n : ℕ}

theorem twin_arithmetic (hj : 1 ≤ j) (hm : j = 1 ∨ 1 ≤ m) (hk : j+m=k)
    (hr : k ≤ r) (hb : j*r+k ≤ j*k+b) (hc : 2*k*d ≤ C) :
    2*twinSlots k b*(k-1)*d + 2*(j*r+m^2)*C ≤
      (j*r*(r+j)+2*m^2*k)*d + 2*twinSlots k b*C := by
  have hk1 : 1 ≤ k := by omega
  have h1 : k-1 ≤ j*m := by
    rcases hm with rfl|hm
    · omega
    have hh := Nat.mul_le_mul_left (j-1) hm
    have he := congrArg (fun u => u*m) (Nat.sub_add_cancel hj)
    linarith only [hh,he,hk,Nat.sub_add_cancel hj,Nat.sub_add_cancel hk1]
  have h2 : twinSlots k b + (k-1) ≥ j*r+m^2+j*m := by
    unfold twinSlots
    rw [← hk] at hb ⊢
    have he := congrArg (fun u => u^2) (Nat.sub_add_cancel (show 1 ≤ j+m by omega))
    linarith only [he,hb,Nat.sub_add_cancel (show 1 ≤ j+m by omega)]
  have h3 : k*(k-1) ≤ twinSlots k b := by
    have hb' : k ≤ b := by
      have := Nat.mul_le_mul_left j hr
      omega
    unfold twinSlots
    have hx := congrArg (fun u => u*(k-1)) (Nat.sub_add_cancel hk1)
    linarith only [hx,hb',Nat.sub_le k 1]
  have h4 : 2*k*(j*r+m^2) ≤ (j*r*(r+j)+2*m^2*k) + k*j*m := by
    have hx := Nat.mul_le_mul_right (r-k) hr
    have hy := Nat.mul_le_mul_left j hr
    have hz : 2*k*r ≤ r*(r+j)+k*m := by
      have hw := congrArg (fun u => u*k) (Nat.sub_add_cancel hr)
      have hv := congrArg (fun u => u*r) (Nat.sub_add_cancel hr)
      have hu := congrArg (fun u => u*k) hk
      linarith only [hx,hy,hw,hv,hu]
    linarith only [Nat.mul_le_mul_left j hz]
  have h5 : j*r+m^2 ≤ twinSlots k b := by omega
  have h6 : 2*twinSlots k b*(k-1) + 4*(j*r+m^2)*k ≤
      j*r*(r+j)+2*m^2*k + 4*twinSlots k b*k := by
    have ha := Nat.mul_le_mul_left k h2
    have he := congrArg (fun u => u*twinSlots k b) (Nat.sub_add_cancel hk1)
    linarith only [h4,h3,ha,he,Nat.mul_le_mul_right k h5,Nat.zero_le (twinSlots k b)]
  have h7 := Nat.mul_le_mul_left (twinSlots k b - (j*r+m^2)) hc
  have h8 := congrArg (fun u => u*k*d) (Nat.sub_add_cancel h5)
  have h9 := congrArg (fun u => u*C) (Nat.sub_add_cancel h5)
  linarith only [h7,h8,h9,Nat.mul_le_mul_right d h6]

variable {F G : Family} {B Y : Block} {c u : ℤ}

theorem Average.twin (ha : Average n t a d C E) (h : Witness F n c B) (z : Second F c u Y)
    (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hn : 2*Y.card ≤ n) (hc : 2*Y.card*d ≤ C) :
    massSum G t*a + twinSlots Y.card B.card*(Y.card-1)*d ≤
      twinSlots Y.card B.card*C + Y.card*E := by
  obtain ⟨I,X,r,ht⟩ := twin_blocks h z hk hw hn
  have he := ha.combine ht h.good h.inside hg hn
  have ht' := twin_arithmetic ht.lp ht.short ht.add ht.low ht.high hc
  linarith only [he,ht']

end PairRay.DescentArm
end
end Conjectures.Erdos272
