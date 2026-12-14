module

public import LeanNext.CoverGraph

/-! The second count in the paragraph “Combining two counts” after
Lemma lem:pairs-one in pairs.tex. We count all distinct pairs protected
by rooted regular members, and then specialize to the primitive pairs
billed separately at each step. No avoidance or height restriction is
necessary for the count itself. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ProtectedPairs
open Finset WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Family} {B S T : Block} {c : ℤ} {p : Pair}

/-- Pairs off the root which are not spanned with it inside this row. -/
def unpaid (c : ℤ) (S : Block) : Pool :=
  (links c S).filter fun p => ¬ Spans S c p.1 p.2

/-- The exceptional rows charged to E₁. Each rooted crooked row has
at least one unspanned pair, so the upper bound of one is exact. -/
def singles (F : Family) (c : ℤ) : Family :=
  (crooked (through F c)).filter fun S => 4 ≤ S.card ∧ (unpaid c S).card ≤ 1

@[simp] theorem mem_unpaid :
    p ∈ unpaid c S ↔ p ∈ links c S ∧ ¬ Spans S c p.1 p.2 := mem_filter

@[simp] theorem mem_singles :
    S ∈ singles F c ↔
      S ∈ crooked (through F c) ∧ 4 ≤ S.card ∧ (unpaid c S).card ≤ 1 := mem_filter

theorem unpaid_pos (hc : c ∈ S) (bad : ¬ AP S) : 1 ≤ (unpaid c S).card := by
  obtain ⟨x,hx,hxc,y,hy,hyc,hxy,hn⟩ := private_pair hc bad
  exact card_pos.mpr ⟨(x,y),mem_unpaid.mpr ⟨mem_links.mpr ⟨hx,hy,hxc,hyc,hxy⟩,hn⟩⟩

theorem single_exact (hs : S ∈ singles F c) : (unpaid c S).card = 1 := by
  obtain ⟨hr,_,le⟩ := mem_singles.mp hs
  obtain ⟨ht,bad⟩ := mem_crooked.mp hr
  exact le_antisymm le (unpaid_pos (mem_through.mp ht).2 bad)

/-- An unspanned pair is unavailable to every other rooted member,
even when that member is crooked. -/
theorem private_link (hf : Good F) (hs : S ∈ through F c) (ht : T ∈ through F c)
    (hp : p ∈ unpaid c S) (hq : p ∈ links c T) : S = T := by
  obtain ⟨hS,cs⟩ := mem_through.mp hs
  obtain ⟨hT,ct⟩ := mem_through.mp ht
  obtain ⟨link,hn⟩ := mem_unpaid.mp hp
  obtain ⟨a,b,_⟩ := mem_links.mp link
  obtain ⟨a',b',_⟩ := mem_links.mp hq
  exact hf.unique hS hT cs a b ct a' b' hn

/-- The entire pool of unspanned pairs and the protected pool fit
disjointly among the board pairs off c. -/
theorem capacity (hf : Good F) (inside : Inside n F) (hc : c ∈ board n) :
    (∑ S ∈ crooked (through F c), (unpaid c S).card) +
      (covered (regular (through F c)) c).card ≤ (n-1).choose 2 := by
  have sub := covered_sub c ((inside.sub (through_sub F c)).sub (regular_sub _))
  have bound : (∑ S ∈ crooked (through F c), (unpaid c S).card) ≤
      (links c (board n) \ covered (regular (through F c)) c).card := by
    apply count_disjoint (unpaid c)
    · intro S hs p hp
      obtain ⟨ht,bad⟩ := mem_crooked.mp hs
      have land := links_mono c (inside (mem_through.mp ht).1) (mem_unpaid.mp hp).1
      refine mem_sdiff.mpr ⟨land,?_⟩
      intro hm
      obtain ⟨T,hr,hlink⟩ := mem_covered.mp hm
      obtain ⟨ht',hap,_⟩ := mem_regular.mp hr
      have eq := private_link hf ht ht' hp hlink
      exact bad (eq.symm ▸ hap)
    intro S hs T ht p hp hq
    exact private_link hf (mem_crooked.mp hs).1 (mem_crooked.mp ht).1 hp (mem_unpaid.mp hq).1
  have h := (Nat.add_le_add_right bound _).trans_eq (card_sdiff_add_card_eq_card sub)
  rw [links_card hc,card_board] at h
  exact h

/-- A crooked rooted triple has a single available pair. For larger
rows the one-pair exception is counted only in singles. -/
theorem charge (hs : S ∈ crooked (through F c)) :
    2 + ((unpaid c S).card - 2) ≤ (unpaid c S).card +
      (if S ∈ CoverGraph.triples F then 1 else 0) +
      (if S ∈ singles F c then 1 else 0) := by
  obtain ⟨ht,bad⟩ := mem_crooked.mp hs
  obtain ⟨hS,hc⟩ := mem_through.mp ht
  have one := unpaid_pos hc bad
  have size : 3 ≤ S.card := by
    by_contra! small
    exact bad (small_ap ⟨c,hc⟩ (by omega))
  by_cases two : 2 ≤ (unpaid c S).card
  · omega
  by_cases three : S.card = 3
  · have mem : S ∈ CoverGraph.triples F :=
      mem_filter.mpr ⟨mem_crooked.mpr ⟨hS,bad⟩,three⟩
    rw [ite_eq_left mem]
    omega
  have mem : S ∈ singles F c := mem_singles.mpr ⟨hs,by omega,by omega⟩
  rw [ite_eq_left mem]
  omega

theorem indicators (G H : Family) :
    (∑ S ∈ G, if S ∈ H then 1 else 0) ≤ H.card := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card (fun _ h => (mem_filter.mp h).2)

/-- The double charge with every private pair beyond the second
retained as a further deduction. -/
theorem full_count (hf : Good F) (inside : Inside n F) (hc : c ∈ board n) :
    2 * (crooked (through F c)).card + (covered (regular (through F c)) c).card +
      (∑ S ∈ crooked (through F c), ((unpaid c S).card - 2)) ≤
      (n-1).choose 2 + (CoverGraph.triples F).card + (singles F c).card := by
  have h := sum_le_sum (s := crooked (through F c)) (fun _ hs => charge hs)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib] at h
  have h₁ := indicators (crooked (through F c)) (CoverGraph.triples F)
  have h₂ := indicators (crooked (through F c)) (singles F c)
  have h₃ := capacity hf inside hc
  omega

/-- The reader's inequality, in additive form without truncated subtraction. -/
theorem protected_bound (w : Witness F n c B) :
    2 * (crooked (through F c)).card + (covered (regular (through F c)) c).card ≤
      (n-1).choose 2 + (CoverGraph.triples F).card + (singles F c).card := by
  have h := full_count w.good w.inside w.point
  omega

/-- The version of the bound with the sum of primitive protections
at each step, as in pairs.tex. -/
theorem primitive_bound (w : Witness F n c B) :
    2 * (crooked (through F c)).card +
      (∑ d ∈ Icc 1 n, (tokens (byStep (regular (through F c)) d) c d).card) ≤
      (n-1).choose 2 + (CoverGraph.triples F).card + (singles F c).card := by
  have h := tokens_sum (regular (through F c)) c n ∅
  simp at h
  exact (Nat.add_le_add_left h _).trans (protected_bound w)

end
end Conjectures.Erdos272.Middle.ProtectedPairs
