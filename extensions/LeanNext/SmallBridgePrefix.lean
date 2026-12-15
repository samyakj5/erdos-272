module

public import LeanNext.SmallBridgeTail
public import LeanNext.LargeHeightSeparator

/-! Let a separator count distinct labels over a prefix of the
steps. Beyond it use the two ordinary-degree tails at rates one
and four, for the first and second occurrences respectively. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeTail
open Finset Holes CloseRows ShortBound
open LargeHeightSeparator (Marked)
open scoped Classical BigOperators
noncomputable section

variable {n q d : ℕ} {A G : Family} {a c : ℤ}

def marks (G : Family) (q : ℕ) : Block :=
  ((near G 1).filter (fun S => step (core S) ≤ q)).biUnion fringe

theorem marked (data : Data n 6 A G a) (y : ℤ) (hy : y ∈ marks G q) :
    Marked (G ∪ A) q y := by
  obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hy
  obtain ⟨hn,step⟩ := mem_filter.mp hs
  obtain ⟨hg,small⟩ := mem_filter.mp hn
  have size := data.big hg
  have eq := core_card S
  unfold f at small
  exact ⟨S,mem_union_left _ hg,small,by omega,step,hx⟩

theorem early (data : Data n 6 A G a) (all : ∀ S ∈ G, c ∈ core S)
    (hd : 0 < d) (low : d ≤ q) :
    (atStep G 1 d).card ≤ (marks G q).card*2 := by
  let H := atStep G 1 d
  have sub : H ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have h := data.make (by decide : 3*1+2 ≤ 6) hd
  have base : Hit.Base H 1 :=
    ⟨{c},(card_singleton _).le,fun _ hs => ⟨c,mem_singleton_self _,all _ (sub hs)⟩⟩
  have per (x : ℤ) (_ : x ∈ marks G q) : (fans H x).card ≤ 2 :=
    Hit.witness_fan h base x
  have sum := sum_le_sum per
  rw [sum_const,smul_eq_mul] at sum
  apply le_trans _ sum
  apply count_cover (fans H)
  intro S hs
  obtain ⟨x,hx⟩ := card_pos.mp (h.positive hs)
  have eq := (mem_filter.mp hs).2
  exact ⟨x,mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨(mem_filter.mp hs).1,eq.le.trans low⟩,hx⟩,
    mem_filter.mpr ⟨hs,hx⟩⟩

theorem late (A : Family) (n q : ℕ) :
    (∑ i ∈ range (n/4-q), (SevenBridge.marks n 6 (q+i+1) 1 A).card) ≤
      tail n 4 q (n/5) A := by
  let V := (range (n/4-q)).filter (fun i => q+i+1 ≤ n/5)
  have sub : V ⊆ range (n/5-q) := by
    intro i hi
    have act : q+i+1 ≤ n/5 := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  unfold tail
  apply le_trans _ (sum_le_sum_of_subset sub)
  unfold V
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  change (if q+i+1 ≤ n/5 then Holes.allowed n A (4*(q+i+1)) else ∅).card ≤ _
  rw [show q+i+1 = i+1+q by omega]
  split <;> simp

theorem prefix_count (data : Data n 6 A G a) (all : ∀ S ∈ G, c ∈ core S)
    (cap : q ≤ n/4) :
    (near G 1).card ≤ q*((marks G q).card*2)+tail n 1 q (n/4) A+tail n 4 q (n/5) A := by
  have cover := data.range_cover (by decide : 3*1+2 ≤ 6)
  change (near G 1).card ≤ ∑ i ∈ range (n/4), (atStep G 1 (i+1)).card at cover
  rw [← Nat.add_sub_of_le cap,sum_range_add] at cover
  have start := sum_le_sum (s := range q) (fun i hi =>
    early data all (Nat.succ_pos i) (mem_range.mp hi))
  rw [sum_const,smul_eq_mul,card_range] at start
  have last := sum_le_sum (s := range (n/4-q)) (fun i _ =>
    SmallBridgeRoot.per_step data all (Nat.succ_pos (q+i)))
  simp only [SmallBridgeRoot.count,sum_add_distrib] at last
  have finish := late A n q
  have eq : (∑ i ∈ range (n/4-q), (Holes.allowed n A (q+i+1)).card) =
      tail n 1 q (n/4) A := by
    apply sum_congr rfl
    intro i _
    rw [one_mul,show q+i+1 = i+1+q by omega]
  rw [eq] at last
  rw [add_assoc]
  exact cover.trans (Nat.add_le_add start (last.trans (Nat.add_le_add_left finish _)))

end
end Conjectures.Erdos272.Middle.SmallBridgeTail
