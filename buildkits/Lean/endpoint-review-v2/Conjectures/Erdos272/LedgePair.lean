module

public import Conjectures.Erdos272.LedgeRows

/-! Normalize the joint estimate and deduct the label budgets already counted. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


set_option maxRecDepth 8000
open Hit (Base)
open Atoll (labels zone)
def deposit (N k d α j : ℕ) :=
  if j=0 ∨ N/(k-j-1) < d then 0 else
  if (k-j-2)*d*unit ≤ α*N then unit else α

theorem deposit_le (hb : Pine.Band n A α β) (hn : N ≤ n) (hk : 3*s+2 ≤ k) :
    deposit N k d α s*n ≤ Atoll.labels n k d A a s*unit := by
  unfold deposit
  by_cases h : s=0 ∨ N/(k-s-1) < d
  · rw [ite_eq_left h,zero_mul]; exact Nat.zero_le _
  rw [ite_eq_right h]
  have he : d ≤ n/(k-s-1) := (show d ≤ N/(k-s-1) by omega).trans (Nat.div_le_div_right hn)
  have hr : (k-s-2)*d ≤ n := (Nat.mul_le_mul_right d (show k-s-2 ≤ k-s-1 by omega)).trans
    ((mul_comm ..).trans_le ((Nat.le_div_iff_mul_le (by omega)).mp he))
  rw [Atoll.labels,ite_eq_right (by omega : ¬ (s=0 ∨ n/(k-s-1) < d))]
  split
  next hw =>
    have hm : (k-s-2)*d ≤ (exterior n A).card :=
      Nat.le_of_mul_le_mul_right ((hw.trans (Nat.mul_le_mul_left _ hn)).trans hb.low) unit_pos
    have hi : board n ⊆ zone n k s d A a := by
      intro z hz
      have hx : exterior n A ⊆ away n A z :=
        fun _ hy => mem_away.mpr ⟨(mem_sdiff.mp hy).1,fun I hI _ hyI =>
          (mem_sdiff.mp hy).2 (mem_region.mpr ⟨I,hI,hyI⟩)⟩
      exact Atoll.fresh_sub (mem_allowed.mpr ⟨hz,hm.trans (card_le_card hx)⟩)
    have hv := card_le_card hi
    rw [card_board] at hv
    exact (mul_comm ..).trans_le (Nat.mul_le_mul_right _ hv)
  exact hb.low.trans (Nat.mul_le_mul_right _ (card_le_card
    ((Atoll.include_exterior hr).trans Atoll.fresh_sub)))

theorem deposits (hb : Pine.Band n A α β) (hn : N ≤ n) (hk : 3*s+2 ≤ k) :
    running (deposit N k d α) (s+1)*n ≤ running (Atoll.labels n k d A a) (s+1)*unit := by
  rw [running_eq,running_eq,sum_mul,sum_mul]
  exact sum_le_sum (fun j hj => deposit_le hb hn (by have := mem_range.mp hj; omega))

def fanLimit (M H k s d : ℕ) :=
  max (min ((M+sideLoss s d)/length k s) (base d H)) (up (2*extra s d) 11)

theorem Run.fanLimit_le (r : Run n k s d G) (hl : 3*s+2 ≤ k) (hM : n ≤ M)
    (hb : Base G H) (z : ℤ) : (fans G z).card ≤ fanLimit M H k s d := by
  unfold fanLimit
  have hp : 0 < length k s := by unfold length; omega
  exact (le_min ((Nat.le_div_iff_mul_le hp).mpr ((r.wide hl z).trans
    (Nat.add_le_add_right hM _))) (r.base_fan hl hb z)).trans (le_max_left ..)

def expense (N M k H s d α u : ℕ) :=
  let K := 2*s+7
  let g := fanLimit M H k s d
  let L := running (deposit N k d α) (s+1)+running (deposit N k (2*d) α) (s+1)
  up (K*(K*u + up (((3*s+5)*g+extra s d)*unit) N) - 8*L) 8

theorem joint_pair (l : Data n k A G a) (hl : 3*s+2 ≤ k) (hs : 0 < s) (hd : Lane d)
    (hb : Pine.Band n A α β) (hN : 300 ≤ N) (hn : N ≤ n) (hm : n ≤ M) (hD : Base G H)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hr : Atoll.Valid Δ α β u) (hw : Atoll.suitable N u s (2*d)) :
    (volume G (s+1) d + volume G (s+1) (2*d))*unit ≤
      (running (Atoll.labels n k d A a) (s+1)+running (Atoll.labels n k (2*d) A a) (s+1))*unit +
      expense N M k H s d α u*n := by
  have hf := sub G s d
  have h := build l hs hl hd
  obtain ⟨r,hrd,hr',hh⟩ := Atoll.gap l.atlas hN hn hu hb hr hw
  obtain ⟨V,hv,hz⟩ := palette l h hf hl hh hrd
  have hv' : V.card*unit ≤ u*n := by nlinarith only [hr',Nat.mul_le_mul_right unit hv]
  let g := fanLimit M H k s d
  let K := 2*s+7
  let L := running (deposit N k d α) (s+1)+running (deposit N k (2*d) α) (s+1)
  have hg₀ : 2*extra s d ≤ 11*g := (up_ge (by decide : 0 < 11)).trans
    ((mul_comm ..).trans_le (Nat.mul_le_mul_left 11 (le_max_right ..)))
  have he := full h hl hg₀ hz (h.fanLimit_le hl hm (hD.sub hf))
  rw [sum_eq G _ h.pos] at he
  have he' : K*(K*u+up (((3*s+5)*g+extra s d)*unit) N) ≤
      expense N M k H s d α u*8 + 8*L :=
    Nat.sub_le_iff_le_add.mp (up_ge (by decide : 0 < 8))
  have ht := (up_ge (a:=((3*s+5)*g+extra s d)*unit) (by omega : 0 < N)).trans
    (Nat.mul_le_mul_left _ hn)
  have hx := Nat.add_le_add (deposits (d:=d) (a:=a) hb hn hl) (deposits (d:=2*d) (a:=a) hb hn hl)
  unfold K L at he'
  nlinarith only [Nat.mul_le_mul_right n he',Nat.mul_le_mul_right unit he,
    Nat.mul_le_mul_left ((2*s+7)*(2*s+7)) hv',Nat.mul_le_mul_left (2*s+7) ht,hx]

end ShortBound.Ledge

end
end Conjectures.Erdos272
