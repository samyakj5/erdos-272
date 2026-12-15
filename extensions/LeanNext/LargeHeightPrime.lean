module

public import LeanNext.LargeHeightAtlas
public import LeanNext.LargeHeightGrid
public import LeanNext.LargeHeightOverlap

/-!
The prime step in Section lg:coverage-bound and the lines lg:lines
of paper/tex/large.tex. Give ordinary coverage weight seven eighths
and step-two coverage weight one. The discarded eighth already
pays for the overlap of these two covers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrime
open Finset Holes TriplePrice WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {n d : ℕ}

theorem overlap (hf : Good F) (hd : 0 < d) (sub : G ⊆ byStep (regular F) d) :
    d*d*d*(LargeHeightFrame.intervals (ordinary F) ∩ LargeHeightFrame.intervals G).card ≤ (LargeHeightFrame.intervals (ordinary F)).card := by
  by_cases ne : G.Nonempty
  case neg =>
    simp [not_nonempty_iff_eq_empty.mp ne,LargeHeightFrame.intervals]
  have straight : ∀ I ∈ ordinary F, Line I 1 :=
    fun _ hi => byStep_line (F := F) Subset.rfl hi
  obtain ⟨a,ha⟩ := byStep_anchor hf Subset.rfl (ne.mono sub)
  apply LargeHeightOverlap.bound (a := a) hd straight inter_subset_left
  intro T ht x hx
  obtain ⟨I,hi,part⟩ := mem_biUnion.mp (mem_inter.mp ht).2
  have hi' := sub hi
  exact (ha.line hi').divides (ha.star hi') ((mem_powersetCard.mp part).1 hx)

theorem step (hf : Good F) (hb : Inside n F) (hd : 0 < d)
    (sub : G ⊆ byStep (regular F) d) (s : ℕ) :
    s*G.card ≤ (LargeHeightFrame.intervals G).card + LargeHeightGrid.cap ((n-1)/d+1) s := by
  obtain ⟨A,p,atlas,eq,large,shrink⟩ := LargeHeightAtlas.compress hf hb hd sub
  rw [← eq]
  exact (LargeHeightGrid.bill atlas large s).trans (Nat.add_le_add_right shrink _)

theorem pack (hf : Good F) (hb : Inside n F) (pos : 0 < n)
    (sub : G ⊆ byStep (regular F) 2) (t : ℕ) :
    8*(∑ X ∈ F, (privateSet X).card) + 8*(7*t*((ordinary F).card+G.card)) ≤
      8*n.choose 3 + 7*LargeHeightGrid.cap n (8*t) + 8*LargeHeightGrid.cap ((n-1)/2+1) (7*t) := by
  have subset : ordinary F ∪ G ⊆ regular F :=
    union_subset (filter_subset ..) (sub.trans (filter_subset ..))
  have full := LargeHeightGrid.pack hf hb (subset.trans (regular_sub _))
    (fun _ hi => (mem_regular.mp (subset hi)).2.1)
  have debit := overlap hf (by decide : 0 < 2) sub
  have union := card_union_add_card_inter (LargeHeightFrame.intervals (ordinary F)) (LargeHeightFrame.intervals G)
  have one := step hf hb (by decide : 0 < 1)
    (show ordinary F ⊆ byStep (regular F) 1 from Subset.rfl) (8*t)
  have two := step hf hb (by decide : 0 < 2) sub (7*t)
  rw [Nat.div_one,Nat.sub_add_cancel pos] at one
  rw [show 8*(7*t*((ordinary F).card+G.card)) =
      7*(8*t*(ordinary F).card)+8*(7*t*G.card) by ring]
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightPrime
