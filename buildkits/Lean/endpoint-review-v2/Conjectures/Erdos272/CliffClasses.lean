module

public import Conjectures.Erdos272.DescentPrimeMoment

/-! Partition the partners of each root by their least joining step. -/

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

def base (S : Block) (x y : ℤ) :=
  if h : ∃ d, leastJoin S x y d then h.choose else 0

theorem joined (hx : x ∈ S) (hy : y ∈ S) :
    leastJoin S x y (base S x y) := by
  have h := leastJoin.exists_of_mem hx hy
  rw [base,dite_eq_left h]
  exact h.choose_spec

theorem base_comm (hx : x ∈ S) (hy : y ∈ S) : base S x y = base S y x := by
  have a := joined hx hy
  have b := joined hy hx
  obtain ⟨P,hP,hp,u,v⟩ := a.1
  obtain ⟨Q,hQ,hq,w,z⟩ := b.1
  exact Nat.le_antisymm (a.2 _ ⟨Q,hQ,hq,z,w⟩) (b.2 _ ⟨P,hP,hp,v,u⟩)

def extra (S : Block) (x y : ℤ) :=
  S.filter fun z => Spans S x y z ∧ ¬ Touch S x y z (base S x y)

theorem extra_comm (hx : x ∈ S) (hy : y ∈ S) : extra S x y = extra S y x := by
  have sw (u v w : ℤ) (d : ℕ) (ht : Touch S u v w d) : Touch S v u w d := by
    obtain ⟨P,hP,hp,hu,hv,hw⟩ := ht
    exact ⟨P,hP,hp,hv,hu,hw⟩
  ext z
  rw [extra,extra,mem_filter,mem_filter,base_comm hx hy]
  exact and_congr_right fun _ => and_congr ⟨Spans.swap,Spans.swap⟩ (not_congr ⟨sw _ _ _ _,sw _ _ _ _⟩)

def loss (S : Block) (x y : ℤ) (t : ℕ) :=
  min t (extra S x y).card

def edges (S U : Block) (x : ℤ) : Pool :=
  U.biUnion fun y => (extra S x y).image (Prod.mk y)

def paid (S U : Block) (x : ℤ) : Pool :=
  rowTriples S x ∪ (edges S U x ∪ (edges S U x).image Prod.swap)

theorem paid_size (S U : Block) (x : ℤ) :
    (paid S U x).card ≤ (rowTriples S x).card+2*(∑ y ∈ U, (extra S x y).card) := by
  have he : (edges S U x).card ≤ ∑ y ∈ U, (extra S x y).card :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  unfold paid
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add he (card_image_le.trans he))

def same (S U : Block) (x : ℤ) (d : ℕ) : Block :=
  U.filter fun y => base S x y = d

def domain (S U : Block) (x : ℤ) (d : ℕ) :=
  (reachable S x d).filter fun y => y ∈ U → base S x y = d

theorem class_sub (hx : x ∈ S) (hu : U ⊆ S) : same S U x d ⊆ domain S U x d := by
  intro y hy
  obtain ⟨hm,rfl⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu hm,(joined hx (hu hm)).1⟩,fun _ => rfl⟩

theorem rest (S U : Block) (x : ℤ) (d : ℕ) (hu : U ⊆ S) :
    U.card ≤ (same S U x d).card + (S \ domain S U x d).card := by
  apply count_union
  intro y hy
  by_cases h : y ∈ domain S U x d
  · exact .inl (mem_filter.mpr ⟨hy,(mem_filter.mp h).2 hy⟩)
  exact .inr (mem_sdiff.mpr ⟨hu hy,h⟩)

theorem border (hx : x ∈ S) (hu : U ⊆ S) (hy : y ∈ U)
    (hz : z ∈ S \ domain S U x (base S x y)) :
    (y,z) ∈ paid S U x ∧ (z,y) ∈ paid S U x := by
  obtain ⟨hz,hno⟩ := mem_sdiff.mp hz
  by_cases h : Spans S x y z
  case neg =>
    exact ⟨mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hu hy,hz⟩,h⟩),
      mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hu hy⟩,fun e => h e.flip⟩)⟩
  have pay {u v : ℤ} (h : (u,v) ∈ edges S U x) : (u,v) ∈ paid S U x ∧ (v,u) ∈ paid S U x :=
    ⟨mem_union_right _ (mem_union_left _ h),mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨_,h,rfl⟩))⟩
  by_cases he : Touch S x y z (base S x y)
  case neg =>
    exact pay (mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,h,he⟩,rfl⟩⟩)
  have hn : ¬(z ∈ U → base S x z = base S x y) :=
    fun a => hno (mem_filter.mpr ⟨mem_filter.mpr ⟨hz,he.last⟩,a⟩)
  push Not at hn
  have hs : ¬ Touch S x z y (base S x z) := fun h' => hn.2 (Nat.le_antisymm
    ((joined hx hz).2 _ he.last) ((joined hx (hu hy)).2 _ h'.last))
  exact (pay (mem_biUnion.mpr ⟨z,hn.1,mem_image.mpr ⟨y,mem_filter.mpr ⟨hu hy,h.flip,hs⟩,rfl⟩⟩)).symm

end PairRay.Cliff

end
end Conjectures.Erdos272
