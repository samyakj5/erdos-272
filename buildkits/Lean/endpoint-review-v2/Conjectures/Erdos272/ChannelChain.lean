module

public import Conjectures.Erdos272.ChannelMarks

/-! Comparable orders cannot charge the same exterior position. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


variable {i j : Slot}
open DescentArm (paid foot)

theorem scale (hg : g ≠ 0) (hu : u ∣ g) (hp : p ∣ u) : g/(u/p) = g/u*p := by
  have hv := dvd_trans (Nat.div_dvd_of_dvd hp) hu
  apply Nat.mul_right_cancel (Nat.pos_of_dvd_of_pos hv (Nat.pos_of_ne_zero hg))
  rw [Nat.div_mul_cancel hv,mul_assoc,Nat.mul_div_cancel' hp,Nat.div_mul_cancel hu]

theorem Mark.joins (h : Mark S x y z i) : Conjectures.Erdos272.joins S x y ((y-x).natAbs/i.1) := by
  obtain ⟨b,hb,_⟩ := h.side
  have hi := hb.inner
  rw [Nat.mul_div_cancel _ (Nat.pos_of_mem_primeFactors hb.prime)] at hi
  exact hi

theorem Mark.mem (h : Mark S x y z i) : x ∈ S ∧ y ∈ S ∧ z ∈ S := by
  obtain ⟨P,hP,_,hx,hy,hz⟩ := h.carry
  exact ⟨hP hx,hP hy,hP hz⟩

theorem collision (hf : Good G) (hxy : x < y)
    (hs : S ∈ G) (ht : T ∈ G) (hj : j ∈ slots (y-x).natAbs)
    (hd : i.1 ∣ j.1) (ha : Mark S x y z i) (hb : Mark T x y z j) : S=T := by
  by_contra hne
  obtain ⟨e,he⟩ := hf hs ht hne
  have hv := Nat.dvd_of_mem_divisors (mem_slots.mp hj).1
  have hd' := Nat.div_dvd_div_left hv hd
  have hi := subray hb.joins hd' ha.joins.dvd (join_pos ha.joins)
  have hle : e ≤ (y-x).natAbs/i.1 :=
    Nat.le_of_dvd (join_pos ha.joins) (common_dvd hxy ha.joins hi he)
  have hm : (y-x).natAbs/i.1*i.2 ≤ e := ha.minimal _
    ⟨_,inter_subset_left,he,mem_inter.mpr ⟨ha.mem.1,hb.mem.1⟩,
      mem_inter.mpr ⟨ha.mem.2.1,hb.mem.2.1⟩,mem_inter.mpr ⟨ha.mem.2.2,hb.mem.2.2⟩⟩
  obtain ⟨b,hb,_⟩ := ha.side
  have hp := (Nat.prime_of_mem_primeFactors hb.prime).one_lt
  exact (not_lt_of_ge (hm.trans hle)) (by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp (join_pos ha.joins))

def collect (G : Family) (w : Block → Slot → Block) (i : Slot) :=
  G.biUnion fun S => w S i

def classAt (B : Block) (x y : ℤ) (q : ℕ) :=
  paid B x y ((y-x).natAbs/q) false ∪ paid B x y ((y-x).natAbs/q) true

variable {w : Block → Slot → Block} {B : Block}

theorem collect_card (hf : Good G) (hxy : x < y)
    (hw : ∀ S ∈ G, Row x y t S (w S)) (hi : i ∈ slots (y-x).natAbs) :
    (collect G w i).card = ∑ S ∈ G, (w S i).card := by
  apply card_biUnion
  intro S hs T ht hne
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne (collision hf hxy hs ht hi dvd_rfl ((hw S hs).step _ _ hz) ((hw T ht).step _ _ hz'))

theorem Mark.location (ha : Mark S x y z i) (hs : S ∈ G) (hxy : x < y)
    (hi : i ∈ slots (y-x).natAbs) :
    ∃ q ∈ (i.1/i.2).divisors, z ∈ classAt (occupied G x y) x y q := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have hi' := Nat.dvd_of_mem_divisors (mem_slots.mp hi).1
  have hp := Nat.dvd_of_mem_primeFactors (mem_slots.mp hi).2
  have hd := dvd_trans (Nat.div_dvd_of_dvd hp) hi'
  have he := scale hg hi' hp
  obtain ⟨P,hP,hL,hx,hy,hz⟩ := ha.carry
  obtain ⟨b,hb,ho⟩ := ha.side
  have hz' : z ∈ PairRay.side (occupied G x y) x y b := by
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hs,mem_filter.mpr ⟨hP hz,?_⟩⟩,ho⟩
    exact ⟨P,hP,hL.ap,hx,hy,hz⟩
  let m := Nat.gcd g (z-foot x y b).natAbs
  have hm : m ∣ g := Nat.gcd_dvd_left ..
  have hr : g/(i.1/i.2) ∣ m := by
    apply Nat.dvd_gcd (Nat.div_dvd_of_dvd hd)
    rw [he]
    exact Int.natCast_dvd.mp (hL.divides (show foot x y b ∈ P by cases b <;> simp [foot,hx,hy]) hz)
  have hq := Nat.div_dvd_div_left hm hr
  rw [Nat.div_div_self hd hg] at hq
  have hz'' : z ∈ paid (occupied G x y) x y (g/(g/m)) b := by
    rw [Nat.div_div_self hm hg]
    exact mem_filter.mpr ⟨hz',rfl⟩
  refine ⟨g/m,Nat.mem_divisors.mpr ⟨hq,(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hg)).ne'⟩,?_⟩
  cases b
  · exact mem_union_left _ hz''
  exact mem_union_right _ hz''


def Chain (g : ℕ) (C : Finset Slot) (R : Finset ℕ) : Prop :=
  C ⊆ slots g ∧ R ⊆ g.divisors ∧
    (∀ i ∈ C, ∀ j ∈ C, i.1 ∣ j.1 ∨ j.1 ∣ i.1) ∧
    (∀ i ∈ C, (i.1/i.2).divisors ⊆ R)

instance (g : ℕ) (C : Finset Slot) (R : Finset ℕ) : Decidable (Chain g C R) := by
  unfold Chain; infer_instance

theorem chain_bound (hf : Good G) (hxy : x < y)
    (hw : ∀ S ∈ G, Row x y t S (w S)) {C : Finset Slot} {R : Finset ℕ}
    (hc : Chain (y-x).natAbs C R) :
    ∑ i ∈ C, (collect G w i).card ≤ ∑ q ∈ R, (classAt (occupied G x y) x y q).card := by
  have h₁ : ∑ i ∈ C, (collect G w i).card ≤
      (R.biUnion (classAt (occupied G x y) x y)).card := by
    apply count_disjoint (collect G w)
    · intro i hi z hz
      obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
      obtain ⟨q,hq,hz⟩ := ((hw S hs).step i z hz).location hs hxy (hc.1 hi)
      exact mem_biUnion.mpr ⟨q,hc.2.2.2 i hi hq,hz⟩
    intro i hi j hj z hz hz'
    obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
    obtain ⟨T,ht,hz'⟩ := mem_biUnion.mp hz'
    have ha := (hw S hs).step _ _ hz
    have hb := (hw T ht).step _ _ hz'
    have he : S=T := by
      rcases hc.2.2.1 i hi j hj with h|h
      · exact collision hf hxy hs ht (hc.1 hj) h ha hb
      exact (collision hf hxy ht hs (hc.1 hi) h hb ha).symm
    subst T
    exact (hw S hs).distinct i j z hz hz'
  exact h₁.trans card_biUnion_le

end PairRay.Channel

end
end Conjectures.Erdos272
