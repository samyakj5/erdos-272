module

public import Conjectures.Erdos272.CliffOrder

/-! An omitted point lies on an extension beyond one endpoint. The fee is capped by the number of available positions. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Cliff
open scoped Classical
open Rank (early rank)
variable {n m N M k t p q i j v d e g r s a b : ℕ}
variable {F G : Family} {S T U V B C : Block} {x y z w : ℤ}

def left (r : ℕ) (x : ℤ) := (x-1).toNat/r
def right (n r : ℕ) (x : ℤ) := ((n:ℤ)-x).toNat/r

def tails (n : ℕ) (S : Block) (x y : ℤ) (r p : ℕ) :=
  (if Outer S x y r p false then left r x else 0) +
  (if Outer S x y r p true then right n r y else 0)

def trail (n : ℕ) (S : Block) (x y : ℤ) (r p : ℕ) :=
  (board n).filter fun z =>
    (z < x ∧ Outer S x y r p false ∧ (r:ℤ) ∣ x-z) ∨
    (y < z ∧ Outer S x y r p true ∧ (r:ℤ) ∣ z-y)

theorem trail_card (n : ℕ) (S : Block) (x y : ℤ) (hr : 0 < r) (p : ℕ) :
    (trail n S x y r p).card ≤ tails n S x y r p := by
  let A := Icc 1 (if Outer S x y r p false then left r x else 0)
  let B := Icc 1 (if Outer S x y r p true then right n r y else 0)
  let L := A.image fun i => x-(↑(r*i):ℤ)
  let R := B.image fun i => y+(↑(r*i):ℤ)
  have hsub : trail n S x y r p ⊆ L ∪ R := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hm := mem_board.mp hz
    rcases he with ⟨h,h₁,h₂⟩|⟨h,h₁,h₂⟩
    · have hd := Int.natCast_dvd.mp h₂
      obtain ⟨i,hi⟩ := hd
      have hlo : 1 ≤ i := Nat.pos_of_mul_pos_left (by omega : 0 < r*i)
      have hhi : i ≤ left r x := by
        rw [left,Nat.le_div_iff_mul_le hr,mul_comm]
        omega
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_Icc.mpr
        ⟨hlo,by rw [ite_eq_left h₁];exact hhi⟩,by omega⟩)
    · have hd := Int.natCast_dvd.mp h₂
      obtain ⟨i,hi⟩ := hd
      have hlo : 1 ≤ i := Nat.pos_of_mul_pos_left (by omega : 0 < r*i)
      have hhi : i ≤ right n r y := by
        rw [right,Nat.le_div_iff_mul_le hr,mul_comm]
        omega
      exact mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr
        ⟨hlo,by rw [ite_eq_left h₁];exact hhi⟩,by omega⟩)
  have h := ((card_le_card hsub).trans (card_union_le ..)).trans (Nat.add_le_add
    (show L.card ≤ A.card from card_image_le) (show R.card ≤ B.card from card_image_le))
  simpa [A,B,tails] using h

theorem outer_point (hxy : x < y) (hx : x ∈ S) (hy : y ∈ S) (hb : S ⊆ board n)
    (hpure : ∀ e, joins S x y e → base S x y ∣ e) (hk : rank S x y < k)
    (hz : z ∈ extra S x y) :
    ∃ r ∈ Rank.orders k x y, ∃ p ∈ r.primeFactors, z ∈ trail n S x y r p := by
  obtain ⟨hz,hsp,hm⟩ := mem_filter.mp hz
  have ht : ∃ r, Touch S x y z r := by
    obtain ⟨P,hP,⟨e,hl⟩,hp,hq,hw⟩ := hsp
    exact ⟨e,P,hP,hl,hp,hq,hw⟩
  let r := Nat.find ht
  have ht' : Touch S x y z r := Nat.find_spec ht
  have hmin : ∀ e, Touch S x y z e → r ≤ e := fun _ => Nat.find_min' ht
  let d := base S x y
  have hs := (joined hx hy).1
  have hrd := hpure r ht'.join
  have hr0 := join_pos ht'.join
  have hr1 : r/d ≠ 1 := by
    intro h
    have eq : r = d := by rw [← Nat.mul_div_cancel' hrd,h,mul_one]
    rw [eq] at ht'
    exact hm ht'
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hr1
  have hp' : p ∈ r.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hpd (Nat.div_dvd_of_dvd hrd),hr0.ne'⟩
  have hpr := Nat.dvd_of_mem_primeFactors hp'
  have hdv : d ∣ r/p := by
    apply Nat.dvd_div_of_mul_dvd
    rw [mul_comm]
    exact Nat.mul_dvd_of_dvd_div hrd hpd
  have hpos : 0 < r/p := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hpr) hr0
  have hj := subray hs hdv (dvd_trans (Nat.div_dvd_of_dvd hpr) ht'.join.dvd) hpos
  have ho := (Rank.rank_bound hxy (subray hj (Nat.div_dvd_of_dvd hpr) ht'.join.dvd hr0)
    hj (Nat.div_lt_self hr0 hp.one_lt)).trans_lt hk
  have hzout : z < x ∨ y < z := by
    by_contra! h
    obtain ⟨P,hP,hl,h₁,h₂⟩ := hs
    have he := hl.fills h₁ h₂ h.1 h.2 (dvd_trans (Int.natCast_dvd_natCast.mpr hrd) ht'.dvd)
    exact hm ⟨P,hP,hl,h₁,h₂,he⟩
  refine ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ht'.join.dvd,by omega⟩,ho⟩,
    p,hp',mem_filter.mpr ⟨hb hz,?_⟩⟩
  rcases hzout with h|h
  · exact .inl ⟨h,⟨ht'.join.dvd,hp',hj,z,h,ht',hmin⟩,by simpa using dvd_neg.mpr ht'.dvd⟩
  obtain ⟨P,hP,hl,h₁,h₂,h₃⟩ := ht'
  exact .inr ⟨h,⟨Int.natCast_dvd.mp (hl.divides h₁ h₂),hp',hj,z,h,⟨P,hP,hl,h₁,h₂,h₃⟩,hmin⟩,hl.divides h₂ h₃⟩

end PairRay.Cliff

end
end Conjectures.Erdos272
