module

public import Conjectures.Erdos272.DescentToll

/-! A row of threshold k needs only k − 1 partners counted near its root. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Rank
open scoped Classical
variable {S : Block} {x y z : ℤ} {n k t : ℕ}

def between (S : Block) (x y : ℤ) := S ∩ Ioo (min x y) (max x y)
def rank (S : Block) (x y : ℤ) := (between S x y).card+1
def early (S : Block) (x : ℤ) (k : ℕ) := (S.erase x).filter fun y => rank S x y < k
def bad (S : Block) (x : ℤ) (k : ℕ) := (early S x k).filter fun y => ¬AP (neighbours S x y)

theorem rank_comm (S : Block) (x y : ℤ) : rank S x y = rank S y x := by
  rw [rank,rank,between,between,min_comm,max_comm]

theorem early_size (hx : x ∈ S) (hk : k ≤ S.card) :
    k ≤ (early S x k).card + 1 := by
  let D := S.erase x \ early S x k
  by_cases he : D.Nonempty
  · obtain ⟨y,hy,hm⟩ := exists_min_image D (fun y => (y-x).natAbs) he
    have hl : k ≤ rank S x y := le_of_not_gt (fun hh =>
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hh⟩))
    apply hl.trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    rw [mem_Ioo] at hz'
    by_contra hn
    have hD : z ∈ D := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,hz⟩,hn⟩
    have := hm z hD
    omega
  have hs : S.erase x ⊆ early S x k := by
    intro z hz
    by_contra hh
    exact he ⟨z,mem_sdiff.mpr ⟨hz,hh⟩⟩
  have := card_le_card hs
  have := card_erase_add_one hx
  omega

theorem bad_size (hx : x ∈ S) (hk : k ≤ S.card) :
    k ≤ (regularAt S x).card+(bad S x k).card+1 := by
  refine (early_size hx hk).trans (Nat.add_le_add_right ?_ _)
  apply count_union
  intro y hy
  by_cases ha : AP (neighbours S x y)
  · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hy).1,ha⟩)
  exact .inr (mem_filter.mpr ⟨hy,ha⟩)

theorem row (hx : x ∈ S) (hk : k ≤ S.card) (ht : t < k) :
    2 * rowWeight k t S ≤ (rowTriples S x).card + 2 * t * (bad S x k).card := by
  have ht' : clipped t S ≤ t := min_le_left ..
  have he := classes_bound hx (show clipped t S ≤ (fringe S).card from min_le_right ..)
  have hr := Nat.mul_le_mul_left (clipped t S) (bad_size hx hk)
  have hh : k - (clipped t S+1) + (clipped t S+1) = k := by omega
  unfold rowWeight
  linarith only [he,hr,Nat.mul_le_mul_right (bad S x k).card ht',
    congrArg (fun a => clipped t S * a) hh]

end PairRay.Rank
end
end Conjectures.Erdos272
