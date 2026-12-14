module

public import Conjectures.Erdos272.MillDominantClipOrders
public import Conjectures.Erdos272.FringeColumns

/-! A missing order and a genuine extension cannot both use the same slot. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open scoped Classical
open CloseRows

variable {n r p d : ℕ} {F : Family} {S : Block} {x y : ℤ} {b : Bool}

/-- One slot suffices unless there is room for an extension at either end.
There is no slot unless a third grid position is available. -/
def amount (n r : ℕ) (x y : ℤ) : ℕ :=
  if 1+r ≤ min x y ∧ max x y + r ≤ n then 2
  else if 1+r ≤ min x y ∨ max x y + r ≤ n ∨ r < (y-x).natAbs then 1 else 0

theorem amount_comm (n r : ℕ) (x y : ℤ) : amount n r x y = amount n r y x := by
  rw [amount,amount,min_comm x,max_comm x,show (y-x).natAbs=(x-y).natAbs by omega]

def outside (F : Family) (x y : ℤ) (r p : ℕ) (b : Bool) :=
  F.filter fun S => Outer S x y r p b

def claims (F : Family) (x y : ℤ) (r p : ℕ) :=
  holes F x y (r/p) ∪ (outside F x y r p false ∪ outside F x y r p true)

theorem outside_bound (hf : Good F) (hb : Inside n F) (hxy : x < y)
    (r p : ℕ) (b : Bool) :
    (outside F x y r p b).card ≤
      if (if b then y+r ≤ n else 1+r ≤ x) then 1 else 0 := by
  by_cases hn : (if b then y+r ≤ n else 1+r ≤ x)
  · rw [ite_eq_left hn]
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    exact Outer.unique hf hs ht hxy hS hT
  · rw [ite_eq_right hn]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hs⟩
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    have hm := hS.mark_mem hxy hs (show OffBoard F (board n) x y from
      fun _ h _ hz _ _ => hb h hz)
    have := mem_board.mp (mem_filter.mp hm).1
    cases b <;> simp only [mark,Bool.false_eq_true,↓reduceIte] at hn this <;> omega

theorem claims_bound (hf : Good F) (hb : Inside n F) (hxy : x < y)
    (hr : r ∣ (y-x).natAbs) (hp : p ∈ r.primeFactors) :
    (claims F x y r p).card ≤ amount n r x y := by
  by_cases ht : (holes F x y (r/p)).Nonempty
  · obtain ⟨T,ht'⟩ := ht
    obtain ⟨ht',hT⟩ := mem_filter.mp ht'
    have ho (b : Bool) : outside F x y r p b = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨S,hs⟩
      obtain ⟨hs,hS⟩ := mem_filter.mp hs
      exact SharpClip.no_join hf ht' hs hxy hT hS.inner
    have hlt : r < (y-x).natAbs := by
      have hle := Nat.le_of_dvd (show 0 < (y-x).natAbs by omega) hr
      by_contra! hn
      have hm := hT.many
      rw [← le_antisymm hle hn,Nat.div_div_self (Nat.dvd_of_mem_primeFactors hp)
        (by omega : r ≠ 0),(Nat.prime_of_mem_primeFactors hp).primeFactors,card_singleton] at hm
      omega
    rw [claims,ho,ho,union_empty,union_empty]
    have hi := holes_bound hf hxy (r/p)
    unfold amount
    split_ifs at * <;> omega
  rw [claims,not_nonempty_iff_eq_empty.mp ht,empty_union]
  refine (card_union_le ..).trans ((Nat.add_le_add (outside_bound hf hb hxy r p false)
    (outside_bound hf hb hxy r p true)).trans ?_)
  simp only [amount,min_eq_left hxy.le,max_eq_right hxy.le,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> omega

theorem assigned {S : Block} (hxy : x < y) (hs : S ∈ F) (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ AP (reach S x y)) :
    ∃ r ∈ (y-x).natAbs.divisors, ∃ p ∈ r.primeFactors, S ∈ claims F x y r p := by
  have hg : (y-x).natAbs ≠ 0 := by omega
  rcases certificates hxy hx hy h with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((y-x).natAbs/r).primeFactors.card from
      lt_of_lt_of_le (by decide) hr.many)
    have hd := (hr.present p hp).dvd
    refine ⟨r*p,Nat.mem_divisors.mpr ⟨hd,hg⟩,p,Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,dvd_mul_left ..,
        (Nat.pos_of_dvd_of_pos hd (by omega)).ne'⟩,mem_union_left _ ?_⟩
    rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos]
    exact mem_filter.mpr ⟨hs,hr⟩
  refine ⟨r,Nat.mem_divisors.mpr ⟨hp.dv,hg⟩,p,hp.prime,mem_union_right _ ?_⟩
  cases b
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hs,hp⟩)

def lineCost (n : ℕ) (x y : ℤ) : ℕ :=
  ∑ r ∈ (y-x).natAbs.divisors, r.primeFactors.card * amount n r x y

theorem exceptional_lt (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x < y) :
    (F.filter fun S => ¬ AP (reach S x y)).card ≤ lineCost n x y := by
  let U := ((y-x).natAbs.divisors).sigma Nat.primeFactors
  have h₁ : (F.filter fun S => ¬ AP (reach S x y)).card ≤
      ∑ i ∈ U, (claims F x y i.1 i.2).card := by
    apply count_cover
    intro S hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨r,hr,p,hp,ha⟩ := assigned hxy hs (hx hs) (hy hs) h
    exact ⟨⟨r,p⟩,mem_sigma.mpr ⟨hr,hp⟩,ha⟩
  apply h₁.trans
  unfold U
  rw [lineCost,sum_sigma]
  apply sum_le_sum
  intro r hr
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=r.primeFactors)
    (fun _ hp => claims_bound hf hb hxy (Nat.dvd_of_mem_divisors hr) hp)

theorem exceptional (hf : Good F) (hb : Inside n F) (hx : Star F x) (hy : Star F y)
    (hxy : x ≠ y) :
    (F.filter fun S => ¬ AP (neighbours S x y)).card ≤ lineCost n x y := by
  change (F.filter fun S => ¬ AP (reach S x y)).card ≤ _
  rcases lt_or_gt_of_ne hxy with h|h
  · exact exceptional_lt hf hb hx hy h
  simp_rw [reach_comm _ x y]
  have he : lineCost n x y = lineCost n y x := by
    simp_rw [lineCost,amount_comm n _ x y,show (y-x).natAbs=(x-y).natAbs by omega]
  rw [he]
  exact exceptional_lt hf hb hy hx h

end PairRay.Descent
end
end Conjectures.Erdos272
