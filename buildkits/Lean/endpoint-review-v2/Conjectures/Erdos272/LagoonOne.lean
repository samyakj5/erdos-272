module

public import Conjectures.Erdos272.LagoonChain
public import Conjectures.Erdos272.LagoonSmall

/-! Close large deficits with the unweighted slot count. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open ShortBound WorstPoint
open scoped Classical
namespace PairRay.Ridge
def single (n : ℕ) : Price n 1 0 0 where
  fee := fun _ _ => 0
  sum := by simp
  pair := by
    intro F W D x y hf hb hs hx hy he hd
    have hw (S : Block) (hS : S ∈ F) : Hit.raised D 1 S ≤ if ¬ AP S then 1 else 0 := by
      unfold Hit.raised
      split
      · unfold clipped
        split
        · omega
        next h =>
          have hl : AP S := by tauto
          have := (core_longest (show S.Nonempty from ⟨x,hx hS⟩)).longest Subset.rfl hl
          have := core_card S
          omega
      next h =>
        have hn : ¬ AP S := by
          intro hap
          have hc := core_longest (show S.Nonempty from ⟨x,hx hS⟩)
          have h₁ : core S = S := eq_of_subset_of_card_le hc.sub (hc.longest Subset.rfl hap)
          rw [h₁] at h
          exact h (.inl (hd.elim (fun hx' => ⟨x,hx',hx hS⟩) (fun hy' => ⟨y,hy',hy hS⟩)))
        rw [ite_eq_left hn]
    have hg := sum_le_sum hw
    rw [sum_boole] at hg
    have sub : F.filter (fun S => ¬ AP S) ⊆ F := filter_subset ..
    simpa only [Hit.totalHit,add_zero] using hg.trans (fixed_off_board (hf.sub sub) (hx.sub sub) (hy.sub sub) he
      (fun _ h => (mem_filter.mp h).2) (B:=W) (fun S h _ hz _ _ => hs S (sub h) hz))
end PairRay.Ridge

namespace WorstPoint.Gram
variable {n : ℕ} {F G : Family} {c u : ℤ} {Y B : Block}
theorem Wide.lagoon_one (v : Wide F n Y.card) (h : Witness F n c B) (r : Second F c u Y)
    (hg : G ⊆ F) (hap : ∀ S ∈ G, ¬ AP S)
    (hk : 4 ≤ Y.card) (hl : Y.card ≤ B.card) (hj : 2*Y.card ≤ n) :
    G.card*unit ≤ slots Y.card B.card * unit * n := by
  have hw := (card_le_card (h.inside (mem_avoids.mp h.misses).1)).trans_eq (card_board n)
  obtain ⟨D,_,he⟩ := v.lagoonSupport h r (PairRay.Ridge.single n) hg hk hl hw hj
    (by decide : 0 < (1:ℕ)) (by omega) (by decide : 0 < (1:ℕ)) (by omega)
  have hi : G.card ≤ PairRay.Hit.totalHit D G 1 := by
    have hu := sum_le_sum (s:=G) (fun S hS => (show 1 ≤ PairRay.Hit.raised D 1 S by
      unfold PairRay.Hit.raised
      split
      · exact le_min le_rfl (card_pos.mpr (fringe_ne (h.good.ne h.many (hg hS)) (hap S hS)))
      exact le_rfl))
    simpa only [PairRay.Hit.totalHit,sum_const,smul_eq_mul,mul_one] using hu
  exact (Nat.mul_le_mul_right _ hi).trans he
end WorstPoint.Gram

end
end Conjectures.Erdos272
