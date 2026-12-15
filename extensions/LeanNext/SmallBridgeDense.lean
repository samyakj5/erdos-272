module

public import LeanNext.SmallBridgeCurveTest

/-! Keep the same two tails for a hitting set of size six.
For small steps the separator pays for four occurrences of
each label, with the fixed per-step charge for other residues. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeDense
open Finset Holes ShortBound CloseRows
open scoped Classical BigOperators
noncomputable section

variable {n q d : ℕ} {A G : Family} {a : ℤ}

theorem low_step (data : Data n 6 A G a) (base : Hit.Base G 6)
    (hd : 0 < d) (low : d ≤ q) :
    (atStep G 1 d).card ≤ (SmallBridgeTail.marks G q).card*4+14 := by
  let H := atStep G 1 d
  have sub : H ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have h : Batch n 6 1 d (SmallBridgeTail.marks G q) H := by
    have ht := data.make (by decide : 3*1+2 ≤ 6) hd
    refine ⟨ht.good,ht.inside,ht.long,ht.step_pos,ht.size,ht.line,ht.count,ht.positive,?_⟩
    intro S hs x hx
    have eq := (mem_filter.mp hs).2
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨(mem_filter.mp hs).1,eq.le.trans low⟩,hx⟩
  have cap := Hit.witness_fan h (base.sub sub)
  have bill := SevenBridge.priced h cap (fun _ => 4) (fun _ _ _ => min_le_left ..)
  rw [sum_const,smul_eq_mul] at bill
  change H.card ≤ _
  omega

theorem high_step (data : Data n 6 A G a) (base : Hit.Base G 6)
    (bound : n ≤ 7*q) (high : q < d) :
    (atStep G 1 d).card ≤ (Holes.allowed n A d).card + (SevenBridge.marks n 6 d 1 A).card+14 := by
  have sub : atStep G 1 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have hd : 0 < d := by omega
  have cap := Hit.witness_fan (data.make (by decide : 3*1+2 ≤ 6) hd) (base.sub sub)
  have bill := SevenBridge.step_cost data le_rfl hd cap
  have h2 : SevenBridge.marks n 6 d 2 A = ∅ :=
    ite_eq_right (show ¬ d ≤ n/8 by omega)
  have h3 : SevenBridge.marks n 6 d 3 A = ∅ :=
    ite_eq_right (show ¬ d ≤ n/11 by omega)
  rw [h2,h3,card_empty,show (6:ℕ)-5 = 1 by decide,one_mul] at bill
  omega

theorem cost (data : Data n 6 A G a) (base : Hit.Base G 6)
    (bound : n ≤ 7*q) (cap : q ≤ n/4) :
    (near G 1).card ≤ q*((SmallBridgeTail.marks G q).card*4)+SmallBridgeTail.tail n 1 q (n/4) A+SmallBridgeTail.tail n 4 q (n/5) A+
      14*(n/4) := by
  have cover := data.range_cover (by decide : 3*1+2 ≤ 6)
  change (near G 1).card ≤ ∑ i ∈ range (n/4), (atStep G 1 (i+1)).card at cover
  rw [← Nat.add_sub_of_le cap,sum_range_add] at cover
  have start := sum_le_sum (s := range q) (fun i hi =>
    low_step data base (show 0 < i+1 by omega) (mem_range.mp hi))
  rw [sum_const,smul_eq_mul,card_range,mul_add] at start
  have last := sum_le_sum (s := range (n/4-q)) (fun i _ =>
    high_step data base bound (show q < q+i+1 by omega))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_range] at last
  have finish := SmallBridgeTail.late A n q
  have eq : (∑ i ∈ range (n/4-q), (Holes.allowed n A (q+i+1)).card) =
      SmallBridgeTail.tail n 1 q (n/4) A := by
    apply sum_congr rfl
    intro i _
    rw [one_mul,show q+i+1 = i+1+q by omega]
  rw [eq] at last
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeDense
