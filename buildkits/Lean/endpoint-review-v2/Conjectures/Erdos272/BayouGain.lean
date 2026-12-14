module

public import Conjectures.Erdos272.DescentGramRegular
public import Conjectures.Erdos272.RiverCount
public import Conjectures.Erdos272.TidalGain

/-! If few members are shorter, count them only once. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
variable {n k : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}


open WorstPoint.Gram Holes
variable {j N P₀ : ℕ}

theorem small_count {m M : ℕ} (h : (lower F m).card ≤ M) (w : Witness F n c B)
    (hk : 4 ≤ k) (hh : k ≤ m) :
    F.card ≤ M + (mainRows F m).card + (ordinary F).card +
      ∑ d ∈ Icc 2 ((n-1)/(k-1)), (longProgressions F k d).card := by
  let V := F.filter (fun S => m ≤ S.card ∧ AP S ∧ 2 ≤ step S)
  have hb : F.card ≤ ((lower F m ∪ mainRows F m) ∪ ordinary F).card + V.card := by
    apply count_union
    intro S hS
    rcases lt_or_ge S.card m with he|he
    · exact .inl (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,he⟩)))
    by_cases ha : AP S
    case neg => exact .inl (mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨mem_crooked.mpr ⟨hS,ha⟩,he⟩)))
    have := ha.line.pos
    by_cases hs : step S = 1
    · exact .inl (mem_union_right _ (mem_byStep.mpr
        ⟨mem_regular.mpr ⟨hS,ha,by omega⟩,hs⟩))
    exact .inr (mem_filter.mpr ⟨hS,he,ha,by omega⟩)
  refine hb.trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_right h _)) _))
    (count_cover _ ?_))
  intro S hS
  obtain ⟨hS,he,ha,hp⟩ := mem_filter.mp hS
  have ht := (ha.line.bounds (w.inside hS)).2.2
  have hv : step S ≤ (n-1)/(k-1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
    rw [Nat.mul_comm]
    have := Nat.mul_le_mul_right (step S) (show k-1 ≤ S.card-1 by omega)
    omega
  exact ⟨step S,mem_Icc.mpr ⟨hp,hv⟩,mem_filter.mpr
    ⟨mem_byStep.mpr ⟨mem_regular.mpr ⟨hS,ha,by omega⟩,rfl⟩,by omega⟩⟩


end WorstPoint.Dawn
namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


open WorstPoint
open ShortBound.GramCheck (level)
variable {B Y : Block} {j N P H₀ t₀ : ℕ} {c₀ : ℤ} {lift : Bool}

theorem budget_gain {m D : ℕ} (h : (WorstPoint.Dawn.lower F m).card ≤ D) (w : Witness F n c B)
    (hs : m ≤ 43) (hN : 300 ≤ n) (hk : 4 ≤ k) (hh : k ≤ m)
    (hc : Gram.checkGain true (k-1) P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    4000*F.card + 1000*deficit n (ordinary F) + 1000*fee F n k + P*n ≤
      1656*n^2 + 4000*D + 4000*(mainRows F m).card := by
  obtain ⟨a,ha⟩ := w.data
  have hv := ha.atlas.eq
  have h₁ := WorstPoint.Dawn.small_count h w hk hh
  have ht := fee_bound w (show 2 ≤ k by omega) (by omega) hN
  have he := Gram.gain_sound hc hn hu
  simp only [ite_true,Gram.base,Nat.sub_add_cancel (show 1 ≤ k by omega)] at he
  omega

end Tidal
end
end Conjectures.Erdos272
