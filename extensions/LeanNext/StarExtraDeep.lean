module

public import LeanNext.StarExtraFallback
public import LeanNext.StarTiesPrice

/-!
paper/tex/pairs.tex, Proposition pairs-pre, remaining small-board
pivots. Use the actual through reach at multiplier 140, retaining
the signed charge on every possible right extent. The final tied
cases use the independent left-arm refinement in StarTies.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraDeep
open PairAggregate
open StarExtraPivot (listed listed_valid line)
open StarExtraCharge (positive_reach alternatives)
open StarGapExtra (Raw Ready)
open scoped Classical
noncomputable section

variable {W N n m g A P d : ℕ} {L : List ℕ} {T : Raw}
  {S : StarLow.Sheet} {clip : StarWeightedClip.Clip}

def cost (n m g A P : ℕ) (L : List ℕ) (d : ℕ) : ℕ :=
  let w := (n-1)/d
  let t := StarExtraPivot.first P d
  StarGapExtra.trueFee 140 w w w m (if d ∣ g then P/d else 0) t
    (t + StarWidths.gap g A d) (StarExtraCells.count ((listed L).clear d) m)

def stop (n m g A P : ℕ) (L : List ℕ) : Bool :=
  StarTies.selected n m g A P L ||
    StarExtraCharge.test n m g A 140 (StarExactFixed.fee n m g A 140 L)
      (listed L) (cost n m g A P L)

theorem cost_ok (hn : n ≤ 39) (dom : StarLow.Domain n m g A L.toFinset)
    (hp : 1 ≤ P) (hd : d ∈ live n L.toFinset) :
    line (listed L) n m g A P d 140 (cost n m g A P L d) := by
  have pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hw : (n-1)/d ≤ 174 := (Nat.div_le_self _ d).trans (by omega)
  exact StarGapExtra.true_step (K := StarExtraCells.count ((listed L).clear d) m)
    (show 100 ≤ 140 by decide) hw le_rfl le_rfl dom.high (positive_reach hp pos)
    (alternatives dom.step dom.size pos)

theorem enough (hn : n ≤ 39) : StarExtraFallback.Enough stop n := by
  intro m g A L dom fixed rows
  apply StarTies.referral
  intro P hp fit space
  rcases rows P hp fit space with paid|late
  · exact .inl paid
  rw [stop,Bool.or_eq_true] at late
  rcases late with special|tested
  · exact .inr (StarTies.closed special)
  unfold StarExtraCharge.test at tested
  have strict := of_decide_eq_true tested
  exact .inl ⟨listed L,140,StarExactFixed.fee n m g A 140 L,cost n m g A P L,
    by decide,listed_valid L n,fixed 140,fun _ hd => cost_ok hn dom hp hd,strict⟩

def fallback (T : Raw) (N : ℕ) (clip : StarWeightedClip.Clip) (S : StarLow.Sheet) :
    StarExtraTree.Test := StarExtraFallback.check T N clip S stop

theorem covers (ready : Ready T W N clip S) (hn : n ≤ 39) (width : n-1 ≤ W) :
    StarExtraTree.Covers (fallback T N clip S) n :=
  StarExtraFallback.covers_with ready hn width (enough hn)

end
end Conjectures.Erdos272.Middle.StarExtraDeep
