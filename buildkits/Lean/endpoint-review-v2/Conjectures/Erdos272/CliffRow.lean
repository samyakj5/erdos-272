module

public import Conjectures.Erdos272.CliffClasses

/-! Each partner pays only the number of omitted points, up to the rank threshold. -/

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

theorem paid_count (hx : x ∈ S) (hu : U ⊆ S)
    (hd : ∀ y ∈ U, b ≤ (S \ domain S U x (base S x y)).card) :
    U.card * b ≤ (paid S U x).card := by
  apply count_pack (fun y => (S \ domain S U x (base S x y)).image (Prod.mk y))
  · intro y hy p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (border hx hu hy hz).1
  · intro a _ b _ p h h'
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    obtain ⟨w,_,hw⟩ := mem_image.mp h'
    exact (congrArg Prod.fst hw).symm
  · intro y hy
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact hd y hy

theorem paid_cross (hx : x ∈ S) (hu : U ⊆ S) :
    2 * (same S U x d).card * (S \ domain S U x d).card ≤ (paid S U x).card := by
  let B := same S U x d
  let C := S \ domain S U x d
  have hbc : Disjoint B C :=
    disjoint_left.mpr (fun _ hy hz => (mem_sdiff.mp hz).2 (class_sub hx hu hy))
  have du : Disjoint (B ×ˢ C) (C ×ˢ B) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp hbc (mem_product.mp hp).1 (mem_product.mp hq).1
  have edge {u v : ℤ} (hy : u ∈ B) (hz : v ∈ C) :
      (u,v) ∈ paid S U x ∧ (v,u) ∈ paid S U x := by
    refine border hx hu (mem_filter.mp hy).1 ?_
    rw [(mem_filter.mp hy).2]
    exact hz
  have h : (B ×ˢ C) ∪ (C ×ˢ B) ⊆ paid S U x := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨a,b⟩ := mem_product.mp hp
      exact (edge a b).1
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact (edge b a).2
  apply le_trans _ (card_le_card h)
  rw [card_union_of_disjoint du,card_product,card_product]
  change 2*B.card*C.card ≤ B.card*C.card+C.card*B.card
  exact le_of_eq (by ring)

theorem outside (hx : x ∈ S) (hy : y ∈ S) :
    (fringe S).card ≤ (S \ domain S U x (base S x y)).card := by
  have hn : domain S U x (base S x y) ⊆ S := (filter_subset ..).trans (filter_subset ..)
  have hm := (card_le_card (show domain S U x (base S x y) ⊆ reachable S x (base S x y)
    from filter_subset ..)).trans (reachable_max (core_longest ⟨_,hx⟩) (join_pos (joined hx hy).1) hx)
  have := core_card S
  rw [card_sdiff_of_subset hn]
  omega

theorem classes (hx : x ∈ S) (hu : U ⊆ S) (hb : b ≤ (fringe S).card) :
    2 * b * U.card ≤ (paid S U x).card + 2 * b^2 := by
  by_cases hg : U.card ≤ 2*b
  · have he := paid_count (b:=b) hx hu (fun _ hy => hb.trans (outside hx (hu hy)))
    nlinarith only [he,Nat.mul_le_mul_left b hg]
  by_cases hl : ∃ y ∈ U, b ≤ (same S U x (base S x y)).card
  · obtain ⟨y,hy,hl⟩ := hl
    let d := base S x y
    have hv := hb.trans (outside (U:=U) hx (hu hy))
    have hc := paid_cross (d:=d) hx hu
    have h := rest S U x d hu
    have hp : (b:ℤ) ≤ (same S U x d).card := by exact_mod_cast hl
    have hq : (b:ℤ) ≤ (S \ domain S U x d).card := by exact_mod_cast hv
    zify at h hc ⊢
    nlinarith only [hc,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg b),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  push Not at hl
  have he := paid_count (b:=U.card-b) hx hu (fun y hy => by
    have h := rest S U x (base S x y) hu
    have := hl y hy
    omega)
  have hm := Nat.mul_le_mul_right (U.card-b) (le_of_not_ge hg)
  have hs : U.card-b+b=U.card := by omega
  nlinarith only [he,hm,congrArg (fun x : ℕ => x * b) hs]

def bill (S : Block) (x : ℤ) (k t : ℕ) :=
  ∑ y ∈ early S x k, loss S x y t

theorem row (hx : x ∈ S) (hk : k ≤ S.card) (ht : t < k) :
    2 * rowWeight k t S ≤ (rowTriples S x).card + 2 * bill S x k t := by
  let V := early S x k
  let U := V.filter fun y => (extra S x y).card < t
  have hu : U ⊆ V := filter_subset ..
  have hs : U ⊆ S := hu.trans ((filter_subset ..).trans (erase_subset ..))
  have hw : bill S x k t = (V \ U).card*t+(∑ y ∈ U, (extra S x y).card) := by
    unfold bill
    rw [← sum_sdiff hu]
    congr 1
    · rw [← smul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro y hy
      exact min_eq_left (le_of_not_gt fun hh => (mem_sdiff.mp hy).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩))
    exact sum_congr rfl (fun _ hy => min_eq_right (mem_filter.mp hy).2.le)
  have hv := Rank.early_size hx hk
  change k ≤ V.card + 1 at hv
  have hr : (V \ U).card+U.card=V.card := card_sdiff_add_card_eq_card hu
  have ht' : clipped t S ≤ t := min_le_left ..
  have he := classes hx hs (show clipped t S ≤ (fringe S).card from min_le_right ..)
  have hh : k - (clipped t S+1) + (clipped t S+1) = k := by omega
  unfold rowWeight
  rw [hw]
  nlinarith only [he,paid_size S U x,Nat.mul_le_mul_left (clipped t S) hv,
    Nat.mul_le_mul_right (V \ U).card ht',
    congrArg (fun a => clipped t S * a) hh,congrArg (fun a => clipped t S * a) hr]

end PairRay.Cliff

end
end Conjectures.Erdos272
