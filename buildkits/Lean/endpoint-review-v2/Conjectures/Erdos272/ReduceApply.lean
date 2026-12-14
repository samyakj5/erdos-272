module

public import Conjectures.Erdos272.ReducePairs
public import Conjectures.Erdos272.ReduceTableSingle

/-! Apply the separate cover and the total exposed-triple estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid
variable {a c u : ℤ} {Y : Block} {b₀ : Policy}

theorem weak_pair (hM : n ≤ 5000) {v : ℕ} (he : 345*unit ≤ v*n) :
    PairCharge n t (unit+t*v) := by
  intro G x y hf hb hx hy hne
  by_cases hg : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hg]
  have h : PairRay.exceptionCost (y-x).natAbs ≤ 345 := by
    · obtain ⟨S,hs⟩ := hg
      obtain ⟨hl,hr⟩ := mem_board.mp (hb hs (hx hs))
      obtain ⟨hl',hr'⟩ := mem_board.mp (hb hs (hy hs))
      have hw := PairRay.exceptionCost_bound (g:=(y-x).natAbs)
      have hp : max 5000 (y-x).natAbs = 5000 := by omega
      rw [hp] at hw
      omega
  have ht : (∑ S ∈ G, clipped t S) ≤ n + t * PairRay.exceptionCost (y-x).natAbs := by
    let cost := PairRay.exceptionCost
    have hc : ErrorBudget n cost (∑ d ∈ Icc 1 n, PairRay.RayErrors.charge d * (n/d)) :=
      ⟨fun hf hx hy hn => PairRay.exceptional hf hx hy hn, fun _ hx => PairRay.line_cost hx⟩
    exact hc.clipped_pair hf hb hx hy hne
  have hh := ((Nat.mul_le_mul_right unit h).trans he)
  nlinarith only [Nat.mul_le_mul_left t hh,Nat.mul_le_mul_right unit ht]

theorem Witness.middle (w : Witness F n c B) (hn : 2200 ≤ n)
    (hs : n < 25*B.card) (hh : 25*B.card ≤ 2*n) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := w.data
  have hc := (estimates2200 l hn w.two).1
  have h₁ : 3*n ≤ B.card*(B.card-2) := by
    have hh : 75 ≤ B.card-2 := by omega
    have hw := Nat.mul_le_mul_left B.card hh
    omega
  have hu := Dominant.deficit2200 (by omega : 0 < n) h₁ hc
  have hd := w.divide
  have hr : 4000*(regular F).card + 1000*deficit n (ordinary F) ≤ 1656*n^2 :=
    regular2200 w.good w.inside hn
  have ht := w.tiny_large (by omega)
  have hw := w.rooted_bound
  have he := sq_base n
  have h₂ := Nat.mul_le_mul_right n hh
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  rw [mul_assoc 25,mul_assoc 2,← sq] at h₂
  unfold szabo
  omega

theorem Second.separate (h : Witness F n c B) (r : Second F c u Y) (hn : 2200 ≤ n)
    (hM : n ≤ 4999) (hs : 25*B.card ≤ n) (hk : 2*Y.card < B.card) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.data
  have g : Inputs policySingle n B.card (ordinary F) (gaps F c) a := by
    refine ⟨l,by decide,hn,hM,?_,?_⟩
    · intro t
      have hw := weak_pair (n:=n) (t:=t) (v:=157000) (by omega) (by unfold unit; omega)
      have hc : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      have he := hw.rest h r hc
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) (by omega)
      have hb : Y.card-1 ≤ B.card/2 := by omega
      have ht := Nat.mul_le_mul_right ((unit+t*157000)*n) (Nat.pow_le_pow_left hb 2)
      apply he.trans
      simpa [slots,fee,policySingle,mul_assoc] using ht
    refine ⟨_,_,PairRay.budget2200 hn,?_⟩
    have hi := Nat.div_mul_le_self (130*n^2) 10000
    change _ * unit ≤ 13000*n^2
    unfold unit
    nlinarith only [hi]
  have hw := g.finish tableSingle hs h.two (by decide)
  change 4*(gaps F c).card*unit+4*(B.card*n)*unit ≤
    4*84500*n^2 + deficit n (ordinary F)*unit at hw
  have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1656*n^2 :=
    regular2200 h.good h.inside hn
  have hd := h.divide
  have ht := h.tiny_small
  have hr := h.rooted_bound
  have he := sq_base n
  unfold unit at hw
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

end WorstPoint

end
end Conjectures.Erdos272
