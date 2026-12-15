module

public import LeanNext.FixedBridge

/-!
Section lg:coverage-bound of paper/tex/large.tex. Jointly keep steps two
and three. Their common triples lie on one residue modulo six. Each
step costs its own reciprocal cube against the ordinary cover. Using
two adjacent integer slopes avoids rounding the ordinary coefficient.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeThird
open Finset TriplePrice WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {F G H : Family} {n d : ℕ}

theorem residue (hf : Good F) (hb : Inside n F) (sub : G ⊆ byStep (regular F) d) :
    ∃ a : ℤ, ∀ T ∈ LargeHeightFrame.intervals G, T.card = 3 ∧ T ⊆ board n ∧
      ∀ z ∈ T, (d : ℤ) ∣ z-a := by
  by_cases he : G.Nonempty
  case neg =>
    refine ⟨0,?_⟩
    intro T ht
    obtain ⟨I,hi,_⟩ := mem_biUnion.mp ht
    exact (he ⟨I,hi⟩).elim
  obtain ⟨a,ha⟩ := byStep_anchor hf Subset.rfl (he.mono sub)
  refine ⟨a,?_⟩
  intro T ht
  obtain ⟨I,hi,part⟩ := mem_biUnion.mp ht
  obtain ⟨ti,card⟩ := mem_powersetCard.mp part
  exact ⟨card,ti.trans (hb (step_sub Subset.rfl d (sub hi))),
    fun _ hz => (ha.line (sub hi)).divides (ha.star (sub hi)) (ti hz)⟩

theorem six (hf : Good F) (hb : Inside n F)
    (g : G ⊆ byStep (regular F) 2) (h : H ⊆ byStep (regular F) 3) :
    (LargeHeightFrame.intervals G ∩ LargeHeightFrame.intervals H).card ≤ ((n-1)/6+1).choose 3 := by
  obtain ⟨a,ha⟩ := residue hf hb g
  obtain ⟨b,hb'⟩ := residue hf hb h
  let R := (board n).filter fun z => (2 : ℤ) ∣ z-a ∧ (3 : ℤ) ∣ z-b
  have small : R.card ≤ (n-1)/6+1 := by
    have val : R.card ≤ (range ((n-1)/6+1)).card := by
      apply card_le_card_of_injOn (fun z : ℤ => (z-1).toNat/6)
      · intro z hz
        have := mem_board.mp (mem_filter.mp hz).1
        apply mem_range.mpr
        change (z-1).toNat/6 < (n-1)/6+1
        omega
      intro z hz u hu eq
      obtain ⟨zr,⟨v,p⟩,⟨w,q⟩⟩ := mem_filter.mp hz
      obtain ⟨ur,⟨s,l⟩,⟨t,r⟩⟩ := mem_filter.mp hu
      have := mem_board.mp zr
      have := mem_board.mp ur
      change (z-1).toNat/6 = (u-1).toNat/6 at eq
      have mult : z-u = 6*(v-s-(w-t)) := by omega
      omega
    simpa only [card_range] using val
  have cover : LargeHeightFrame.intervals G ∩ LargeHeightFrame.intervals H ⊆ powersetCard 3 R := by
    intro T ht
    obtain ⟨left,right⟩ := mem_inter.mp ht
    obtain ⟨len,inside,dv⟩ := ha T left
    exact mem_powersetCard.mpr ⟨fun z hz => mem_filter.mpr
      ⟨inside hz,dv z hz,(hb' T right).2.2 z hz⟩,len⟩
  have cost := card_le_card cover
  rw [card_powersetCard] at cost
  exact cost.trans (Nat.choose_le_choose 3 small)

theorem combined (hf : Good F) (hb : Inside n F)
    (g : G ⊆ byStep (regular F) 2) (h : H ⊆ byStep (regular F) 3) :
    216*(∑ X ∈ F, (privateSet X).card) + 181*(LargeHeightFrame.intervals (ordinary F)).card +
      216*((LargeHeightFrame.intervals G).card+(LargeHeightFrame.intervals H).card) ≤
    216*(n.choose 3 + ((n-1)/6+1).choose 3) := by
  let A := LargeHeightFrame.intervals (ordinary F)
  let B := LargeHeightFrame.intervals G
  let C := LargeHeightFrame.intervals H
  have sub : ordinary F ∪ (G ∪ H) ⊆ regular F :=
    union_subset (filter_subset ..) (union_subset
      (g.trans (filter_subset ..)) (h.trans (filter_subset ..)))
  have full := LargeHeightGrid.pack hf hb (sub.trans (regular_sub _))
    (fun _ hi => (mem_regular.mp (sub hi)).2.1)
  have incl : A ∪ (B ∪ C) ⊆ A ∪ LargeHeightFrame.intervals (G ∪ H) := by
    refine union_subset_union Subset.rfl ?_
    intro T ht
    rcases mem_union.mp ht with l|r
    · obtain ⟨I,hi,part⟩ := mem_biUnion.mp l
      exact mem_biUnion.mpr ⟨I,mem_union_left _ hi,part⟩
    obtain ⟨I,hi,part⟩ := mem_biUnion.mp r
    exact mem_biUnion.mpr ⟨I,mem_union_right _ hi,part⟩
  have part : A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C) := by
    intro T ht
    obtain ⟨l,r⟩ := mem_inter.mp ht
    rcases mem_union.mp r with y|z
    · exact mem_union_left _ (mem_inter.mpr ⟨l,y⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨l,z⟩)
  have used := card_le_card incl
  have count := (card_le_card part).trans (card_union_le _ _)
  have cost2 := LargeHeightPrime.overlap hf (by decide : 0 < 2) g
  have cost3 := LargeHeightPrime.overlap hf (by decide : 0 < 3) h
  have cost6 := six hf hb g h
  have e := card_union_add_card_inter A (B ∪ C)
  have f := card_union_add_card_inter B C
  dsimp only [A,B,C] at used count e f
  omega

def ordinaryCap (n q : ℕ) :=
  let t := 216*q/181
  let r := 216*q%181
  (181-r)*LargeHeightGrid.cap n t + r*LargeHeightGrid.cap n (t+1)

theorem ordinary_bound (hf : Good F) (hb : Inside n F) (pos : 0 < n) (q : ℕ) :
    216*q*(ordinary F).card ≤
    181*(LargeHeightFrame.intervals (ordinary F)).card + ordinaryCap n q := by
  let t := 216*q/181
  let r := 216*q%181
  have line (s : ℕ) : s*(ordinary F).card ≤ (LargeHeightFrame.intervals (ordinary F)).card + LargeHeightGrid.cap n s := by
    have one := LargeHeightPrime.step hf hb (by decide : 0 < 1)
      (show ordinary F ⊆ byStep (regular F) 1 from Subset.rfl) s
    rw [Nat.div_one,Nat.sub_add_cancel pos] at one
    exact one
  have mul : (181-r)*t + r*(t+1) = 216*q := by
    rw [mul_add,mul_one,← add_assoc,← add_mul,Nat.sub_add_cancel
      (show r ≤ 181 by unfold r; omega)]
    exact Nat.div_add_mod (216*q) 181
  have total := Nat.add_le_add (Nat.mul_le_mul_left (181-r) (line t))
    (Nat.mul_le_mul_left r (line (t+1)))
  rw [← mul_assoc,← mul_assoc r,← add_mul,mul,mul_add,mul_add r] at total
  rw [add_add_add_comm,← add_mul,Nat.sub_add_cancel
    (show r ≤ 181 by unfold r; omega)] at total
  exact total

def budget (n q : ℕ) :=
  216*(LargeHeightCap.triples n + LargeHeightCap.triples ((n-1)/6+1) +
    LargeHeightGrid.cap ((n-1)/2+1) q + LargeHeightGrid.cap ((n-1)/3+1) q) + ordinaryCap n q

theorem pack (hf : Good F) (hb : Inside n F) (pos : 0 < n)
    (g : G ⊆ byStep (regular F) 2) (h : H ⊆ byStep (regular F) 3) (q : ℕ) :
    216*(∑ X ∈ F, (privateSet X).card) +
      216*(q*((ordinary F).card+G.card+H.card)) ≤ budget n q := by
  have cover := combined hf hb g h
  have first := ordinary_bound hf hb pos q
  have second := LargeHeightPrime.step hf hb (by decide : 0 < 2) g q
  have third := LargeHeightPrime.step hf hb (by decide : 0 < 3) h q
  rw [mul_assoc] at first
  rw [budget,LargeHeightCap.triples_eq,LargeHeightCap.triples_eq,mul_add q,mul_add q]
  omega

end
end Conjectures.Erdos272.Middle.FixedBridgeThird
