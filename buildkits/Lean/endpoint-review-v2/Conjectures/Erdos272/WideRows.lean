module

public import Conjectures.Erdos272.WorstPoint
public import Conjectures.Erdos272.PairRayRooted

/-! Using every point of a large member gives a further factor in the private-pair count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes

namespace WorstPoint
variable {a c : ℤ}

/-- Sum the private pairs at every root, charging each row once per point. -/
theorem counted (l : Limits n h A G a) (hn : 5000 ≤ n) (hh : 2 ≤ h) :
    2*G.card*h*(h-2) ≤ (∑ x ∈ board n, (exposed n A x).card) + 2*n*(65*n^2/10000) := by
  have hG : Inside n G := l.inside.sub subset_union_left
  have ht (x : ℤ) (hx : x ∈ board n) := (PairRay.budget5000 hn).admit l.good l.inside subset_union_right
    (fun _ hi => (l.atlas.line hi).ap) subset_union_left (fun _ hs => l.big hs)
    (show 1 < h from hh) hx
  have hb := sum_le_sum (s:=board n) ht
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_board,mul_one] at hb
  have hw (x : ℤ) (_ : x ∈ board n) :
      (through G x).card*(h-2) ≤ mass G (rowWeight h 1) x := by
    have hu (S : Block) (hs : S ∈ through G x) : h-2 ≤ rowWeight h 1 S := by
      have hi := l.fringe (by omega) (through_sub _ _ hs)
      have he : clipped 1 S = 1 := min_eq_left hi
      rw [rowWeight,he,one_mul]
    simpa only [sum_const,smul_eq_mul,mass] using sum_le_sum hu
  have hi := sum_le_sum hw
  rw [← sum_mul] at hi
  have hu : G.card*h ≤ ∑ x ∈ board n, (through G x).card := by
    have he := incidence_eq G (board n) id (fun _ hs => hG hs)
    rw [← show ∑ S ∈ G, S.card = ∑ x ∈ board n, (through G x).card from he]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=G) (fun _ hs => l.big hs)
  nlinarith only [hb,hi,Nat.mul_le_mul_right (h-2) hu]

theorem estimates (l : Limits n h A G a) (hn : 5000 ≤ n) (hh : 2 ≤ h) :
    4*G.card*h*(h-2) ≤ 3*n*deficit n A + 4*n*(65*n^2/10000) ∧
    2*G.card*h*(h-2) ≤ n^3 + 2*n*(65*n^2/10000) := by
  have ht := counted l hn hh
  have hd := l.atlas.total
  have hu := sum_le_sum (s:=board n) (fun x _ => exposed_le n A x)
  rw [sum_const,smul_eq_mul,card_board] at hu
  constructor <;> nlinarith only [ht,hd,hu]

theorem Witness.rooted_bound (h : Witness F n c B) :
    (crooked (through F c)).card ≤ B.card*n := by
  refine count_cover_le (fun x => through (crooked (through F c)) x) ?_ n ?_
  · intro S hs
    have ht := (mem_crooked.mp hs).1
    have hu := (mem_through.mp ht).1
    have hv := (mem_avoids.mp h.misses).1
    obtain ⟨x,hx,hy⟩ := h.good.hits hv hu (h.good.ne h.many hv)
    exact ⟨x,hx,mem_through.mpr ⟨hs,hy⟩⟩
  intro x hx
  let J := through (crooked (through F c)) x
  have hs : J ⊆ crooked (through F c) := through_sub .. 
  have hg : J ⊆ through F c := hs.trans (filter_subset ..)
  have ht := hg.trans (through_sub F c)
  have hne : c ≠ x := by rintro rfl; exact (mem_avoids.mp h.misses).2 hx
  by_cases he : J.Nonempty
  · have hq := PairRay.fixed_pair (h.good.sub ht) (h.inside.sub ht)
      ((star_through F c).sub hg) (star_through _ x) hne
      (fun _ hi => (mem_crooked.mp (hs hi)).2) he
    change J.card ≤ n
    omega
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)).le.trans (Nat.zero_le _)

end WorstPoint

end
end Conjectures.Erdos272
