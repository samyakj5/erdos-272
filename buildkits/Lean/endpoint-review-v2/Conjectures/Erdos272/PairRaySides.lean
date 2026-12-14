module

public import Conjectures.Erdos272.PairRayOrders

/-! Counting extensions on each side of the segment using exterior points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q u v : ℕ} {S T U P Q : Block} {F G : Family}

variable {B : Block} {b : Bool}

/-- The board B need only contain the points outside the specified pair. -/
def OffBoard (F : Family) (B : Block) (x y : ℤ) : Prop :=
  ∀ S ∈ F, ∀ z ∈ S, z ≠ x → z ≠ y → z ∈ B

def side (B : Block) (x y : ℤ) (b : Bool) :=
  B.filter fun z => if b then y < z else z < x

def mark (x y : ℤ) (r : ℕ) (b : Bool) := if b then y + (r : ℤ) else x - (r : ℤ)

/-- Every occupied group of exterior extensions supplies an exterior point. -/
theorem Outer.mark_mem (h : Outer S x y r p b) (hxy : x < y) (hs : S ∈ F)
    (hb : OffBoard F B x y) : mark x y r b ∈ side B x y b := by
  obtain ⟨z,hz,⟨P,hP,hl,hx,hy,hz'⟩,_⟩ := h.ext_pt
  have hr := hl.pos
  cases b
  · have h' : z < x := hz
    have hm := hP (hl.prev hz' hx h')
    exact mem_filter.mpr ⟨hb S hs (x-r) hm (by omega) (by omega), show x - (r:ℤ) < x by omega⟩
  · have h' : y < z := hz
    have hm := hP (hl.next hy hz' h')
    exact mem_filter.mpr ⟨hb S hs (y+r) hm (by omega) (by omega), show y < y + (r:ℤ) by omega⟩

theorem mark_inj (x y : ℤ) (b : Bool) : Function.Injective (fun r => mark x y r b) := by
  intro r s he
  cases b <;> simp [mark] at he <;> omega

def outsiders (F : Family) (x y : ℤ) (b : Bool) :=
  F.filter fun S => ∃ r p, Outer S x y r p b

theorem side_bound (hf : Good F) (hxy : x < y) (hb : OffBoard F B x y) (b : Bool) :
    (outsiders F x y b).card + (levels (orders F x y) (y-x).natAbs).card ≤
      (∑ u ∈ orders F x y, u.primeFactors.card) + (side B x y b).card := by
  let D := orders F x y
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  let H := levels D g
  let C := fun h => exts F x y (g/h) b
  let A := H.filter fun h => (C h).Nonempty
  have hc : (outsiders F x y b).card ≤ ∑ h ∈ H, (C h).card := by
    apply count_cover C
    intro S hs
    obtain ⟨hS,r,p,ha⟩ := mem_filter.mp hs
    have hh : g/r ∈ H := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd ha.dv,hg⟩,⟨p,ha.index hS hxy⟩⟩
    refine ⟨g/r,hh,mem_filter.mpr ⟨hS,p,?_⟩⟩
    rw [Nat.div_div_self ha.dv hg]
    exact ha
  have ha : A.card ≤ (side B x y b).card := by
    apply count_inj (fun h => mark x y (g/h) b)
    · intro h hh
      obtain ⟨_,S,hS⟩ := mem_filter.mp hh
      obtain ⟨hs,p,hp⟩ := mem_filter.mp hS
      exact hp.mark_mem hxy hs hb
    · intro h hh k hk he
      have hin : h ∣ g := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hh).1).1
      have kin : k ∣ g := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hk).1).1
      calc
        h = g / (g/h) := (Nat.div_div_self hin hg).symm
        _ = g / (g/k) := congrArg (fun a => g/a) (mark_inj x y b he)
        _ = k := Nat.div_div_self kin hg
  have hsum : (∑ h ∈ H, (C h).card) + H.card ≤
      (∑ h ∈ H, (extensions D g h).card) + A.card := by
    have kw : ∀ h ∈ H, (C h).card + 1 ≤
        (extensions D g h).card + (if (C h).Nonempty then 1 else 0) := by
      intro h hh
      obtain ⟨hd,he⟩ := mem_filter.mp hh
      have hle : (C h).card ≤ (extensions D g h).card := extension_bound hf hxy hd b
      have hn := card_pos.mpr he
      split
      · exact Nat.add_le_add_right hle _
      · rename_i hn'
        rw [not_nonempty_iff_eq_empty.mp hn', card_empty]
        exact Nat.le_trans hn (Nat.le_add_right _ _)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id,A]
      using sum_le_sum kw
  exact (Nat.add_le_add_right hc H.card).trans (hsum.trans
    (Nat.add_le_add (extension_sum D g) ha))

theorem row_cost (hf : Good F) (hx : Star F x) (hy : Star F y) (hxy : x < y)
    (hb : OffBoard F B x y) (hbad : ∀ S ∈ F, ¬ AP (reach S x y)) :
    F.card + 2 * (levels (orders F x y) (y-x).natAbs).card ≤
      (∑ u ∈ orders F x y, ((charges u).card + 2*u.primeFactors.card)) +
      (side B x y false).card + (side B x y true).card := by
  let L := F.filter (fun S => ∃ r, Hole S x y r)
  have hcover : F.card ≤ L.card + (outsiders F x y false ∪ outsiders F x y true).card := by
    apply count_union
    intro S hs
    rcases certificates hxy (hx hs) (hy hs) (hbad S hs) with h | ⟨r,p,b,h⟩
    · exact Or.inl (mem_filter.mpr ⟨hs,h⟩)
    right
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,r,p,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,r,p,h⟩)
  have hcu := card_union_le (outsiders F x y false) (outsiders F x y true)
  have hh : L.card ≤ ∑ u ∈ orders F x y, (charges u).card := hole_count hf hxy
  have hl := side_bound hf hxy hb false
  have hr := side_bound hf hxy hb true
  rw [sum_add_distrib, ← mul_sum]
  omega

end PairRay

end
end Conjectures.Erdos272
