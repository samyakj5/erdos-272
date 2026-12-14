module

public import Conjectures.Erdos272.CragChain

/-! Apply the two-cost descent to the family in the problem. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {F A G : Family} {n N M k H m v L P Δ α β j i t q u b D R U : ℕ}
variable {c x a : ℤ} {B Y : Block}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open Cliff CloseRows Quay

theorem finish (hp' : Rates) (w : Witness F n c B) (r : Second F c x Y)
    (hN : 300 ≤ N) (hn : N ≤ n) (hm : n ≤ M) (hM : M ≤ 368)
    (h₂ : 2 ≤ k) (hl : k ≤ Y.card) (hy : Y.card ≤ H) (hs : H < v) (hJ : 2*(H-1) ≤ N)
    (hv : 9 ≤ v) (hB : v ≤ B.card) (hup : B.card ≤ m) (ht : m ≤ N)
    (hck : verify N k m v L P b (M+1-N) = true)
    (hr : Covers N M m k H v L P b) : F.card ≤ szabo n := by
  by_contra! hbad
  obtain ⟨a,l⟩ := w.main_data (k:=Y.card)
  have hg : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have l' : Data n k (ordinary F) (mainRows F Y.card) a :=
    {l with big := fun _ hS => hl.trans (l.big hS)}
  have he : gaps F c ⊆ avoids (mainRows F Y.card) c := by
    intro S hS
    have ⟨hx,hi⟩ := mem_crooked.mp hS
    have ⟨hf,hc⟩ := mem_avoids.mp hx
    exact mem_avoids.mpr ⟨mem_filter.mpr ⟨mem_crooked.mpr ⟨hf,hi⟩,
      (show Y.card ≤ B.card by omega).trans (w.lower S hx)⟩,hc⟩
  have hi : Inputs N M m k H v L P b n (gaps F c).card (through (mainRows F Y.card) c).card
      (ordinary F) := by
    refine ⟨?_,by omega,?_,?_,?_⟩
    · intro α β Δ hb hd
      refine ⟨hb.low,?_⟩
      rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
      exact le_min hb.high (Maple.outer l.atlas hd)
    · intro q u Δ α β hR hb hd hq hq₀ hq₁
      exact (Nat.mul_le_mul_right unit (card_le_card he)).trans
        (Cliff.outer_cost (j:=H-1) (v:=v) hp' hR hb w r hg l' hd hN hn hm (by omega) hB
          (by omega) (by omega) (by omega) (by omega) (by omega) hq hq₀ hq₁)
    · intro t u Δ α β hR hb hd hk hs ht₀ ht₁
      exact Cliff.center_cost hp' hR hb w hg l' hd hN hn hm (by omega) hup ht hk hs ht₀ ht₁
    intro g hf
    exact forced w r (by omega) (by omega) hv hB hup (by omega) h₂ hl (by omega)
      (verify_sound hck hn (by omega)) hbad hf
  have hb : Pine.Band n (ordinary F) 0 unit := by
    refine ⟨by simp,?_⟩
    have hx : (exterior n (ordinary F)).card ≤ n := by have := l.atlas.cut; omega
    exact (Nat.mul_le_mul_right _ hx).trans_eq (mul_comm ..)
  exact hr hi hb (HitCheck.ceiling (by omega) (ordinary F))

end Crag
end
end Conjectures.Erdos272

