module

public import Conjectures.Erdos272.DescentTangent
public import Conjectures.Erdos272.DescentMoment
public import Conjectures.Erdos272.DescentPrimeToll

/-! Sum the exposed-pair estimate over all roots with the shorter-board error term. -/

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
theorem counted_prime_root (l : Data n h A G a) (hh : 2 ≤ h) :
    2*G.card*h*(h-2) ≤ (∑ x ∈ board n, (exposed n A x).card) + 2*n*(PairRay.RankPrime.total n h) := by
  have hG : Inside n G := l.inside.sub subset_union_left
  have ht (x : ℤ) (hx : x ∈ board n) := PairRay.RankPrime.admit l.good l.inside subset_union_right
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

theorem estimates_prime_root (l : Data n h A G a) (hh : 2 ≤ h) :
    4*G.card*h*(h-2) ≤ 3*n*deficit n A + 4*n*(PairRay.RankPrime.total n h) ∧
    2*G.card*h*(h-2) ≤ n^3 + 2*n*(PairRay.RankPrime.total n h) := by
  have ht := counted_prime_root l hh
  have hd := l.atlas.total
  have hu := sum_le_sum (s:=board n) (fun x _ => exposed_le n A x)
  rw [sum_const,smul_eq_mul,card_board] at hu
  constructor <;> nlinarith only [ht,hd,hu]


theorem tangent_prime_root (l : Data n h A G a) (hn : 0 < n) (hh : 2 ≤ h) (hk : k ≤ 1500)
    (hu : PairRay.RankPrime.total n h * 1000000 ≤ s*n^2) (hb : b*n ≤ 1000*h*(h-2)) :
    2000*b*G.card + 1000*k*deficit n A ≤ 1500000*deficit n A + (k^2+2*s)*n^2 := by
  have hc := counted_prime_root l hh
  have he := l.atlas.tangent_total hn hk
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [hc,he,Nat.mul_le_mul_right G.card hb,Nat.mul_le_mul_left n hu]

theorem absolute_prime_root (l : Data n h A G a) (hn : 0 < n) (hh : 2 ≤ h)
    (hu : PairRay.RankPrime.total n h * 1000000 ≤ s*n^2) (hb : b*n ≤ 1000*h*(h-2)) :
    2000*b*G.card ≤ (1000000+2*s)*n^2 := by
  have hc := (estimates_prime_root l hh).2
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [hc,Nat.mul_le_mul_right G.card hb,Nat.mul_le_mul_left n hu]

end WorstPoint


end
end Conjectures.Erdos272

