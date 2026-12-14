module

public import LeanNext.PriceLink

/-! The one-unit price in pairs.tex, Lemmas lem:pairs-clipped and
lem:pairs-size, at minimum size five. We rule out equality in the
two-anchor estimate by counting occupied positions outside the anchors.
No bound on the ambient interval is needed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CoreDivisors
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {G : Family} {S B Y : Block} {n k p r : ℕ} {x y c u : ℤ} {b : Bool}

/-- If the fixed-pair accounting has no slack, the only extension
level is one. Orders two and three must both be present. -/
structure Tight (D : Finset ℕ) (g : ℕ) : Prop where
  two : 2 ∈ D
  three : 3 ∈ D
  unique : ∀ h ∈ levels D g, h = 1
  budget : (∑ v ∈ D, (charges v).card) + 2*D.card ≤
    (∑ v ∈ D, v.totient) + 2

/-- The rebates at 6, 10 and 12 in the general argument are strict. -/
theorem special_slack {v : ℕ} (h : v = 6 ∨ v = 10 ∨ v = 12) :
    (charges v).card + 2*v.primeFactors.card < v.totient + rebate v := by
  have hv : 1 < v := by omega
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have even : 2 ∣ v := by rcases h with rfl | rfl | rfl <;> decide
  have small := Nat.minFac_le_of_dvd h2.two_le even
  have bound : v.primeFactors.card ≤ 2 := by
    rcases h with rfl | rfl | rfl
    · change (2 * 3 : ℕ).primeFactors.card ≤ 2
      rw [Nat.primeFactors_mul h2.ne_zero h3.ne_zero,h2.primeFactors,h3.primeFactors]
      decide
    · change (2 * 5 : ℕ).primeFactors.card ≤ 2
      rw [Nat.primeFactors_mul h2.ne_zero h5.ne_zero,h2.primeFactors,h5.primeFactors]
      decide
    · change (2 * (2 * 3) : ℕ).primeFactors.card ≤ 2
      rw [Nat.primeFactors_mul h2.ne_zero (Nat.mul_pos h2.pos h3.pos).ne',
        Nat.primeFactors_mul h2.ne_zero h3.ne_zero,h2.primeFactors,h3.primeFactors]
      decide
  have rhs : 6 ≤ v.totient + rebate v := by
    rcases h with rfl | rfl | rfl <;> decide
  have := charges_le hv
  omega

theorem classify {D : Finset ℕ} {g : ℕ} (pos : 0 < g)
    (hd : ∀ v ∈ D, v ∣ g) (lo : ∀ v ∈ D, 1 < v) (ne : D.Nonempty)
    (tight : 2 * (levels D g).card + (∑ v ∈ D, v.totient) ≤
      ∑ v ∈ D, ((charges v).card + 2*v.primeFactors.card)) : Tight D g := by
  have paid := rebate_bound hd pos.ne'
  have per (v : ℕ) (hv : v ∈ D) := charge_le_totient (lo v hv)
  have exclude (v : ℕ) (hv : v = 6 ∨ v = 10 ∨ v = 12) : v ∉ D := by
    intro mem
    have h := sum_lt_sum per ⟨v,mem,special_slack hv⟩
    rw [sum_add_distrib (f := Nat.totient) (g := rebate)] at h
    omega
  have six := exclude 6 (by decide)
  have ten := exclude 10 (by decide)
  have twelve := exclude 12 (by decide)
  have total := sum_le_sum per
  rw [sum_add_distrib (f := Nat.totient) (g := rebate)] at total
  have hr : (∑ v ∈ D, rebate v) =
      (if 2 ∈ D then 1 else 0) + (if 3 ∈ D then 1 else 0) := by
    simp only [rebate,sum_add_distrib,sum_ite_eq']
    simp [six,ten,twelve]
  rw [hr] at total
  have nz : 0 < (levels D g).card := by
    obtain ⟨v,hv⟩ := ne
    obtain ⟨q,hq,hqv⟩ := Nat.exists_prime_and_dvd (lo v hv).ne'
    have hmem : v / q * q ∈ D := by rw [Nat.div_mul_cancel hqv]; exact hv
    exact card_pos.mpr ⟨v/q,level_present hd pos.ne' hq hmem⟩
  have both : 2 ∈ D ∧ 3 ∈ D ∧ (levels D g).card = 1 := by
    by_cases h2 : 2 ∈ D
    · rw [ite_eq_left h2] at total
      by_cases h3 : 3 ∈ D
      · rw [ite_eq_left h3] at total
        exact ⟨h2,h3,by omega⟩
      rw [ite_eq_right h3] at total
      omega
    rw [ite_eq_right h2] at total
    split at total <;> omega
  obtain ⟨h2,h3,h1⟩ := both
  have level1 : 1 ∈ levels D g := level_present hd pos.ne' (p := 2) (by decide) h2
  refine ⟨h2,h3,fun v hv => card_le_one.mp h1.le v hv 1 level1,?_⟩
  have hc : D.card ≤ ∑ v ∈ D, v.primeFactors.card := by
    calc
      D.card = ∑ _v ∈ D, 1 := by simp
      _ ≤ _ := sum_le_sum (fun v hv => card_pos.mpr (Nat.nonempty_primeFactors.mpr (lo v hv)))
  rw [sum_add_distrib,← mul_sum,ite_eq_left h2,ite_eq_left h3] at total
  omega

theorem order_mem (hs : S ∈ G) (lt : x < y) (j : joins S x y r)
    (ne : r ≠ (y-x).natAbs) : (y-x).natAbs / r ∈ orders G x y := by
  have pos : 0 < (y-x).natAbs := by omega
  have eq := Nat.div_mul_cancel j.dvd
  have hgt : 1 < (y-x).natAbs / r := by
    by_contra! h
    have hp := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd j.dvd) pos
    have h1 : (y-x).natAbs / r = 1 := le_antisymm h hp
    rw [h1,one_mul] at eq
    exact ne eq
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd j.dvd,pos.ne'⟩,hgt,S,hs,?_⟩
  rw [Nat.div_div_self j.dvd pos.ne']
  exact j

theorem tight_orders (lt : x < y) (inc : Incomparable G x y)
    (tight : credit G x y ≤ debit G x y) : Tight (orders G x y) (y-x).natAbs := by
  obtain ⟨S,hs,_,_,d,_,hd,he,_,nd⟩ := inc
  have ne : d ≠ (y-x).natAbs := fun eq => nd (eq.symm ▸ he.1.dvd)
  exact classify (by omega) (fun _ h => order_dvd h) (fun _ h => order_lt h)
    ⟨_,order_mem hs lt hd.1 ne⟩ tight

/-- A non-hole row assigned an exterior certificate can only use
the full anchor gap as its exterior step. -/
theorem exterior_step (lt : x < y) (t : Tight (orders G x y) (y-x).natAbs)
    (hs : S ∈ G) (a : Outer S x y r p b) :
    r = (y-x).natAbs ∧ p ∈ orders G x y := by
  have hi := a.index hs lt
  have h1 := t.unique ((y-x).natAbs/r) (mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd a.dv,by omega⟩,⟨p,hi⟩⟩)
  have hm := (mem_filter.mp hi).2
  rw [h1,one_mul] at hm
  have eq := Nat.div_mul_cancel a.dv
  rw [h1,one_mul] at eq
  exact ⟨eq,hm⟩

/-- Occupied positions strictly outside the anchors. -/
def exterior (G : Family) (x y : ℤ) := (occupied G).filter fun z => z < x ∨ y < z

/-- Non-hole rows billed to a prime, on either side. -/
def slot (G : Family) (x y : ℤ) (p : ℕ) : Family :=
  G.filter fun S => (¬ ∃ r, Hole S x y r) ∧ ∃ b, Outer S x y (y-x).natAbs p b

theorem slot_two (good : Good G) (lt : x < y) (p : ℕ) : (slot G x y p).card ≤ 2 := by
  have h : (slot G x y p).card ≤ (univ : Finset Bool).card := by
    apply count_cert (fun S b => Outer S x y (y-x).natAbs p b)
    · intro S hs
      obtain ⟨_,_,b,hb⟩ := mem_filter.mp hs
      exact ⟨b,mem_univ _,hb⟩
    intro S hs T ht b _ ha hb
    exact Outer.unique good (mem_filter.mp hs).1 (mem_filter.mp ht).1 lt ha hb
  exact h.trans_eq (by decide)

theorem slot_exterior (hs : S ∈ slot G x y p) : (exterior G x y).Nonempty := by
  obtain ⟨hg,_,b,hb⟩ := mem_filter.mp hs
  obtain ⟨z,hz,⟨P,sub,_,_,_,hp⟩,_⟩ := hb.ext_pt
  refine ⟨z,mem_filter.mpr ⟨row_sub hg (sub hp),?_⟩⟩
  cases b
  · exact Or.inl hz
  · exact Or.inr hz

/-- In a non-hole row billed at prime two, the least joining
step must be half the anchor gap. Thus the only possible interior
position is the midpoint. -/
theorem slot_midpoint (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) (hs : S ∈ slot G x y 2) :
    S ⊆ insert x (insert y (insert (x + (((y-x).natAbs/2 : ℕ) : ℤ)) (exterior G x y))) := by
  obtain ⟨hg,nohole,b,hb⟩ := mem_filter.mp hs
  obtain ⟨d,hd⟩ := leastJoin.exists_of_mem (data.left hg) (data.right hg)
  have pure (e : ℕ) (he : joins S x y e) : d ∣ e := by
    by_contra ne
    exact nohole (hole_exists lt hd he ne)
  have h2 := order_dvd t.two
  have dvd := pure _ hb.inner
  have dvd2 : d*2 ∣ (y-x).natAbs := by
    obtain ⟨m,hm⟩ := dvd
    refine ⟨m,?_⟩
    calc
      (y-x).natAbs = (y-x).natAbs / 2 * 2 := (Nat.div_mul_cancel h2).symm
      _ = d * 2 * m := by rw [hm]; ring
  have ne : d ≠ (y-x).natAbs := by
    have := Nat.le_of_dvd (by omega : 0 < (y-x).natAbs) dvd2
    omega
  have hv := order_mem hg lt hd.1 ne
  have hv2 : 2 ∣ (y-x).natAbs / d := Nat.dvd_div_of_mul_dvd dvd2
  obtain ⟨v,eq⟩ := hv2
  have hm : v*2 ∈ orders G x y := by rw [mul_comm,← eq]; exact hv
  have hv1 := t.unique v (level_present (fun _ h => order_dvd h)
    (by omega) (p := 2) (by decide) hm)
  rw [hv1,mul_one] at eq
  have half := Nat.div_mul_cancel hd.1.dvd
  rw [eq] at half
  intro z hz
  by_cases zx : z = x
  · exact mem_insert.mpr (Or.inl zx)
  apply mem_insert_of_mem
  by_cases zy : z = y
  · exact mem_insert.mpr (Or.inl zy)
  apply mem_insert_of_mem
  by_cases outside : z < x ∨ y < z
  · exact mem_insert_of_mem (mem_filter.mpr ⟨row_sub hg hz,outside⟩)
  obtain ⟨T,ht,st,zt⟩ := sh S hg z hz
  obtain ⟨e,he⟩ := data.good hg ht st
  have hx : x ∈ S ∩ T := mem_inter.mpr ⟨data.left hg,data.left ht⟩
  have hy : y ∈ S ∩ T := mem_inter.mpr ⟨data.right hg,data.right ht⟩
  have hz' : z ∈ S ∩ T := mem_inter.mpr ⟨hz,zt⟩
  have de := hd.2 e ⟨S ∩ T,inter_subset_left,he,hx,hy⟩
  have left := he.sep hx hz' (by omega)
  have right := he.sep hz' hy (by omega)
  exact mem_insert.mpr (Or.inl (by omega))

/-- If there are exactly two exterior positions, two five-element
rows billed at two would coincide. With fewer exterior positions
there is no such row. -/
theorem midpoint_charge (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) (size : 5 ≤ k)
    (ne : (exterior G x y).Nonempty) :
    (slot G x y 2).card + 1 ≤ (exterior G x y).card := by
  have two := slot_two data.good lt 2
  by_cases big : 3 ≤ (exterior G x y).card
  · omega
  by_cases used : (slot G x y 2).Nonempty
  · let E := exterior G x y
    let D := insert (x + (((y-x).natAbs/2 : ℕ) : ℤ)) E
    let C := insert x (insert y D)
    have cap : C.card ≤ (exterior G x y).card + 3 := by
      have h1 : C.card ≤ (insert y D).card + 1 := card_insert_le ..
      have h2 := card_insert_le y D
      have h3 : D.card ≤ (exterior G x y).card + 1 := card_insert_le ..
      omega
    have lower (T : Block) (ht : T ∈ slot G x y 2) : 5 ≤ T.card :=
      size.trans (data.size T (mem_filter.mp ht).1)
    have eq (T : Block) (ht : T ∈ slot G x y 2) : T = C := by
      have := lower T ht
      exact eq_of_subset_of_card_le (slot_midpoint data sh lt t ht) (by omega)
    have one : (slot G x y 2).card ≤ 1 :=
      card_le_one.mpr (fun S hs T ht => (eq S hs).trans (eq T ht).symm)
    obtain ⟨T,ht⟩ := used
    have h5 := lower T ht
    rw [eq T ht] at h5
    omega
  have hp := card_pos.mpr ne
  rw [not_nonempty_iff_eq_empty.mp used,card_empty]
  omega

/-- Total exterior certificates after using the missing unit at
the midpoint. If there is no exterior position, every slot is empty. -/
theorem slot_sum (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) (size : 5 ≤ k) :
    (∑ p ∈ orders G x y, (slot G x y p).card) + 3 ≤
      2*(orders G x y).card + (exterior G x y).card := by
  let D := orders G x y
  have d2 : 2 ≤ D.card :=
    one_lt_card.mpr ⟨2,t.two,3,t.three,by decide⟩
  by_cases outside : (exterior G x y).Nonempty
  · have mid := midpoint_charge data sh lt t size outside
    have rest := sum_le_sum (s := D.erase 2) fun p _ => slot_two data.good lt p
    have h2 : 2 ∈ D := t.two
    rw [sum_const,smul_eq_mul,card_erase_of_mem h2] at rest
    rw [← add_sum_erase _ _ t.two]
    change (slot G x y 2).card + (∑ p ∈ D.erase 2, (slot G x y p).card) + 3 ≤
      2*D.card + (exterior G x y).card
    omega
  have empty (p : ℕ) (_ : p ∈ D) : (slot G x y p).card = 0 :=
    card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun ⟨_,hs⟩ => outside (slot_exterior hs)))
  have eq := sum_eq_zero empty
  change (∑ p ∈ D, (slot G x y p).card) + 3 ≤ 2*D.card + (exterior G x y).card
  omega

/-- Bill a row with a missing divisor to the hole count. Each
remaining row has an exterior certificate in one of the slots. -/
theorem class_count (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) :
    G.card ≤ (∑ v ∈ orders G x y, (charges v).card) +
      ∑ p ∈ orders G x y, (slot G x y p).card := by
  let H := G.filter (fun S => ∃ r, Hole S x y r)
  let A := G.filter (fun S => ¬ ∃ r, Hole S x y r)
  have total : G.card ≤ H.card + A.card := by
    apply count_union
    intro S hs
    by_cases h : ∃ r, Hole S x y r
    · exact Or.inl (mem_filter.mpr ⟨hs,h⟩)
    exact Or.inr (mem_filter.mpr ⟨hs,h⟩)
  have ha : A.card ≤ ∑ p ∈ orders G x y, (slot G x y p).card := by
    apply count_cover (slot G x y)
    intro S hs
    obtain ⟨hg,hn⟩ := mem_filter.mp hs
    have bad : ¬ AP (reach S x y) := by
      have eq : reach S x y = S := by
        unfold reach
        apply filter_true_of_mem
        intro z hz
        obtain ⟨T,ht,st,hzt⟩ := sh S hg z hz
        exact ⟨S ∩ T,inter_subset_left,data.good hg ht st,
          mem_inter.mpr ⟨data.left hg,data.left ht⟩,
          mem_inter.mpr ⟨data.right hg,data.right ht⟩,mem_inter.mpr ⟨hz,hzt⟩⟩
      rw [eq]
      exact data.bad S hg
    obtain ⟨r,p,b,hb⟩ := (certificates lt (data.left hg) (data.right hg) bad).resolve_left hn
    obtain ⟨eq,hp⟩ := exterior_step lt t hg hb
    subst r
    exact ⟨p,hp,mem_filter.mpr ⟨hg,hn,b,hb⟩⟩
  exact total.trans (Nat.add_le_add (hole_count data.good lt) ha)

/-- Interior positions of reduced denominator v are disjoint
from the two anchors and the occupied exterior. -/
theorem occupied_lower (data : ClassData G x y k) (lt : x < y) (ne : G.Nonempty) :
    (∑ v ∈ orders G x y, v.totient) + 2 + (exterior G x y).card ≤
      (occupied G).card := by
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ v ∈ orders G x y, v.totient ≤ (interior W x y).card :=
    interior_count lt hw
  have region := count_regions W lt
  have sub : exterior G x y ⊆ side W x y false ∪ side W x y true := by
    intro z hz
    obtain ⟨hg,he⟩ := mem_filter.mp hz
    have hm : z ∈ W := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hg⟩⟩
    rcases he with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,left⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,right⟩)
  have outside := (card_le_card sub).trans (card_union_le _ _)
  obtain ⟨S,hs⟩ := ne
  have hx := row_sub hs (data.left hs)
  have hy : y ∈ (occupied G).erase x :=
    mem_erase.mpr ⟨lt.ne.symm,row_sub hs (data.right hs)⟩
  have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,hy⟩)
  have hwc : W.card + 2 = (occupied G).card := by
    unfold W
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hn
    omega
  omega

/-- The two-anchor estimate saves at least one additional position
for a shared core whose rows have size at least five. -/
theorem strict_fixed (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (size : 5 ≤ k) (ne : G.Nonempty) :
    G.card + 3 ≤ (occupied G).card := by
  by_cases tight : credit G x y ≤ debit G x y
  · have t := tight_orders lt (data.incomparable sh ne) tight
    have h₁ := t.budget
    have h₂ := slot_sum data sh lt t size
    have h₃ := class_count data sh lt t
    have h₄ := occupied_lower data lt ne
    omega
  have := data.balance lt sh ne
  omega

/-- No board cutoff and no external finite input are needed at five. -/
theorem core_five (n : ℕ) : CoreCheck n 5 1 := by
  intro G x y lt _ data sh h3 _ _ _ _
  have := strict_fixed data sh lt le_rfl (card_pos.mp (by omega))
  omega

/-- The actual graph price in eq:pairs-M at height five. -/
theorem price_five (w : Witness G n c B) (height : B.card = 5) :
    Price ((board n).erase c) (avoidRows G c) (price n B.card) := by
  have h := price_of_check w height.ge le_rfl (core_five n)
  unfold price
  have test : B.card ≤ (if n ≤ 60 then 6 else 28) := by split <;> omega
  rw [ite_eq_left test,height]
  exact h

/-- Uniform improvement over n−3 whenever the first minimum is at
least five, including when the exact price at that height is lower. -/
theorem price_lt (w : Witness G n c B) (high : 5 ≤ B.card) :
    Price ((board n).erase c) (avoidRows G c) (n - 4) := by
  have h := price_of_check w high le_rfl (core_five n)
  have hn := high.trans (card_le_card (w.inside (mem_avoids.mp w.misses).1))
  rw [card_board] at hn
  rw [show n-4 = n-5+1 by omega]
  exact h

end
end Conjectures.Erdos272.Middle.CoreDivisors
