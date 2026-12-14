module

public import Conjectures.Erdos272.CoprimeSegments

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {n l r : ℕ}

def below (l : ℕ) : Block := Ico (-(l:ℤ)) 0

theorem negative (l : ℕ) (S : Block) : tally (below l) S = tally (seg 0 l) S := by
  apply card_bij' (fun p _ => (-p.1,p.2)) (fun p _ => (-p.1,p.2))
  · simp
  · simp
  · intro p hp
    simp only [below,seg,mem_sift,mem_product,mem_Ico,mem_Ioc,Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_neg] at hp ⊢
    exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
  · intro p hp
    simp only [below,seg,mem_sift,mem_product,mem_Ico,mem_Ioc,Int.gcd_eq_natAbs_gcd_natAbs,
      Int.natAbs_neg] at hp ⊢
    exact ⟨⟨by omega,hp.1.2⟩,hp.2⟩
theorem add_marks (l r : ℕ) (S : Block) :
    tally (marks l r) S = tally (seg 0 l) S + tally (seg 0 r) S := by
  have e : marks l r = below l ∪ seg 0 r := by
    ext x
    simp only [mem_marks,mem_union,below,seg,mem_Ico,mem_Ioc]
    omega
  have hd : Disjoint (below l) (seg 0 r) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [below,seg,mem_Ico,mem_Ioc] at *
    omega
  rw [e,split_left hd,negative]

theorem marks_lower (hc : Checked n) (h : l+r ≤ n) :
    rho/2*(marks l r).card^2 - 3/5*(marks l r).card - 47/5 ≤
      ((sift (pairs (marks l r))).card:ℚ) := by
  have hl : l ≤ n := by omega
  have hr : r ≤ n := by omega
  have e : (tally (marks l r) (marks l r):ℚ) = (pref l l:ℚ)+pref r l+(pref l r+pref r r) := by
    rw [add_marks,tally_swap (seg 0 l),tally_swap (seg 0 r),add_marks,add_marks]
    unfold pref
    push_cast
    rfl
  have h2 : ((diag (marks l r)).card:ℚ) ≤ 2 := by exact_mod_cast diag_le _
  rw [pair_count] at e
  push_cast at e
  rw [marks_card]
  push_cast
  linarith only [h2,e,base hc hl hl,base hc hr hr,base hc hl hr,base hc hr hl,
    show (0:ℚ) ≤ l from Nat.cast_nonneg _,show (0:ℚ) ≤ r from Nat.cast_nonneg _]

end
end Conjectures.Erdos272.ReserveGrid.Plane

