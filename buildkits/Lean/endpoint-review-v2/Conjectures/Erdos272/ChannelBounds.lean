module

public import Conjectures.Erdos272.ChannelChain

/-! Two bounds for a marked slot, using board space and primitive positions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


variable {w : Block → Slot → Block} {i : Slot} {A : Block}
open DescentArm (paid ticket debt missing)

def present (G : Family) (x y : ℤ) (u : ℕ) : ℕ :=
  if u=1 ∨ u ∈ orders G x y then 1 else 0

def absent (G : Family) (x y : ℤ) (u : ℕ) : ℕ :=
  if u ∈ missing G x y then 1 else 0

def seats (u : ℕ) : ℕ := if u=1 then 0 else u.totient

theorem zero_empty (_hxy : x < y) (hw : ∀ S ∈ G, Row x y t S (w S))
    (hi : i ∈ slots (y-x).natAbs) (hu : i.1 ∉ orders G x y) : collect G w i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
  have hp := Nat.dvd_of_mem_primeFactors (mem_slots.mp hi).2
  have hp' := (Nat.prime_of_mem_primeFactors (mem_slots.mp hi).2).one_lt
  have hv := Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_slots.mp hi).1) hp
  exact hu (mem_filter.mpr ⟨(mem_slots.mp hi).1,by omega,S,hs,((hw S hs).step _ _ hz).joins⟩)

theorem use_ticket (hw : Row x y t S (w S)) (hs : S ∈ G) (hxy : x < y) (hb : S ⊆ board n) :
    (w S i).card ≤ ∑ b : Bool, DescentArm.ticket G S x y n t i.1 i.2 b := by
  let R : Bool → Block := fun b => side (w S i) x y b
  have hc : (w S i).card ≤ ∑ b : Bool, (R b).card := by
    apply count_cover
    intro z hz
    obtain ⟨b,_,hb⟩ := (hw.step _ _ hz).side
    exact ⟨b,mem_univ _,mem_filter.mpr ⟨hz,hb⟩⟩
  apply hc.trans
  apply sum_le_sum
  intro b _
  by_cases hu : (R b).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨z,hz⟩ := hu
  obtain ⟨hz,hb'⟩ := mem_filter.mp hz
  let r := (y-x).natAbs/i.1*i.2
  have ho : Outer S x y r i.2 b := by
    obtain ⟨b',ho,hz⟩ := (hw.step _ _ hz).side
    have he : b=b' := by cases b <;> cases b' <;> simp at hb' hz ⊢ <;> omega
    exact he.symm ▸ ho
  have hh (z) (hz : z ∈ R b) : z ∈ arm n x y r b ∧ Touch S x y z r := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hm := hw.step _ _ hz
    exact ⟨hm.carry.arm_mem (hb hm.mem.2.2) hz',hm.carry⟩
  have ht := (card_le_card (show R b ⊆ w S i from filter_subset ..)).trans (hw.cap i)
  unfold DescentArm.ticket
  rw [ite_eq_left ho]
  exact le_min (le_min ht ((card_le_card (fun _ h => (hh _ h).1)).trans (arm_card ..)))
    (DescentArm.charge_arm hs hxy (Nat.pos_of_dvd_of_pos ho.dv (by omega)) ho.dv ht hh)

theorem class_size (A : Block) (hxy : x < y) (q : ℕ) :
    (classAt A x y q).card =
      (paid A x y ((y-x).natAbs/q) false).card + (paid A x y ((y-x).natAbs/q) true).card := by
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro z hz hz'
  have left : z < x := (mem_filter.mp (mem_filter.mp hz).1).2
  have right : y < z := (mem_filter.mp (mem_filter.mp hz').1).2
  omega

def room (M t g : ℕ) (i : Slot) := SharpClip.limit t i.2 (M-g) (g/i.1)
def bump (t : ℕ) (i : Slot) := 2*debt t (i.1/i.2)

theorem individual (hf : Good G) (hxy : x < y) (hb : Inside n G)
    (hx : x ∈ board n) (hy : y ∈ board n) (hw : ∀ S ∈ G, Row x y t S (w S))
    (hi : i ∈ slots (y-x).natAbs) (hn : n ≤ m) :
    (collect G w i).card ≤ room m t (y-x).natAbs i * present G x y i.1 ∧
    (collect G w i).card ≤ bump t i * present G x y i.1 +
      (classAt (occupied G x y) x y (i.1/i.2)).card := by
  by_cases hu : i.1 ∈ orders G x y
  case neg => simp [zero_empty hxy hw hi hu]
  have hw' : (collect G w i).card ≤
      ∑ b : Bool, ∑ S ∈ G, DescentArm.ticket G S x y n t i.1 i.2 b := by
    rw [collect_card hf hxy hw hi,sum_comm]
    exact sum_le_sum (fun S hs => use_ticket (hw S hs) hs hxy (hb hs))
  simp only [present,hu,or_true,↓reduceIte,mul_one]
  have hp := (mem_slots.mp hi).2
  constructor
  · refine hw'.trans (le_trans ?_ ((SharpClip.ticket_both hf hxy hx hy t i.1 hp).trans ?_))
    · apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro S _
      simp only [DescentArm.ticket,PairRay.ticket]
      split
      · exact min_le_left ..
      exact le_rfl
    unfold room SharpClip.limit
    exact min_le_min (le_refl _) (Nat.div_le_div_right (by omega))
  have hl := DescentArm.ticket_one hf hxy n t i.1 i.2 false
  have hr := DescentArm.ticket_one hf hxy n t i.1 i.2 true
  have hv := Nat.dvd_of_mem_primeFactors hp
  have hg : (y-x).natAbs ≠ 0 := by omega
  have hs := scale hg (order_dvd hu) hv
  rw [← hs,Nat.div_div_self (dvd_trans (Nat.div_dvd_of_dvd hv) (order_dvd hu)) hg] at hl hr
  rw [Fintype.sum_bool] at hw'
  rw [class_size _ hxy]
  unfold bump
  omega

end PairRay.Channel

end
end Conjectures.Erdos272
