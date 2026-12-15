module

public import LeanNext.TripleTinyStep

/-! If no middle progression of step five is available, either endpoint
has at most three exterior choices on its grid. If a step-two progression
contains an adjacent pair of its grid, the pair itself is too short. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyStep
open Finset WorstPoint
open TripleInnerStep (D)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {W : Block} {n : ℕ} {c x y : ℤ}

private theorem three_strips {a b m : ℕ} (fit : a+b ≤ m) (wide : 12 ≤ m) :
    a*b - (a-3)*(b-3) + 9 ≤ 3*m := by
  rcases le_total a 3 with h|ha
  · have := short fit (by omega : 2*3 ≤ m) h
    omega
  rcases le_total b 3 with h|hb
  · have := short (by omega : b+a ≤ m) (by omega : 2*3 ≤ m) h
    rw [Nat.mul_comm b a] at this
    omega
  have eq : a*b+9 = (a-3)*(b-3)+3*(a+b) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  omega

set_option maxHeartbeats 600000 in
theorem five (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (empty : ∀ S ∈ longProgressions F 3 5, ¬ S ⊆ D n) :
    (longProgressions F 3 5).card + 6 ≤ TripleEnd.stepCost (n-1) 5 := by
  let m := (n-1)/5+2
  let V := longProgressions F 3 5
  have wide : 12 ≤ m := by unfold m; omega
  have paid : 3*m ≤ m^2/4 := by
    have h : m = 12 ∨ m = 13 := by unfold m; omega
    rcases h with h|h <;> rw [h] <;> decide
  change V.card + 6 ≤ m^2/4-3
  by_cases many : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp many,card_empty]
    omega
  have sub : V ⊆ byStep (regular F) 5 := filter_subset ..
  obtain ⟨p,hp⟩ := byStep_anchor w.good Subset.rfl (many.mono sub)
  have star := hp.star.sub sub
  have line (S : Block) (hs : S ∈ V) := hp.line (sub hs)
  have hb := w.inside.sub (sub.trans (step_sub Subset.rfl 5))
  obtain ⟨U,hU⟩ := many
  have point := mem_board.mp (hb hU (star hU))
  let a := (p-1).toNat/5+1
  let b := ((n:ℤ)-p).toNat/5+1
  let R := range a ×ˢ range b
  let I := range (a-3) ×ˢ range (b-3)
  have incl : I ⊆ R := by
    intro q hq
    obtain ⟨l,r⟩ := mem_product.mp hq
    exact mem_product.mpr ⟨range_mono (Nat.sub_le a 3) l,range_mono (Nat.sub_le b 3) r⟩
  have ext : V.card ≤ (R \ I).card := by
    apply endpoints line star star
    intro S hs
    have bounds := (line S hs).bounds (hb hs)
    refine mem_sdiff.mpr ⟨?_,?_⟩
    · simp only [R,mem_product,mem_range,a,b]
      omega
    intro hi
    simp only [I,mem_product,mem_range,a,b] at hi
    apply empty S hs
    intro z hz
    have left := lo_le hz
    have right := le_hi hz
    have row := line S hs
    have l := index_of (lo_le (star hs)) (row.divides (lo_mem row.ne) (star hs))
    have r := index_of (le_hi (star hs)) (row.divides (star hs) (hi_mem row.ne))
    apply mem_Icc.mpr
    omega
  rw [card_sdiff_of_subset incl] at ext
  simp only [R,I,card_product,card_range] at ext
  have fit : a+b ≤ m := by unfold a b m; omega
  have charge := three_strips fit wide
  omega

private theorem adjacent (sub : G ⊆ byStep (regular F) 2)
    (inside : ∀ S ∈ G, S ⊆ D n) (hx : x ∈ D n) (hy : y ∈ D n) (dist : y-x = 2)
    (left : Star G x) (right : Star G y) :
    G.card ≤ ((n-1)/2+2-24/2-1)^2/4 - 1 := by
  let a := (x-13).toNat/2+1
  let b := ((n:ℤ)-12-y).toNat/2+1
  let R := range a ×ˢ range b
  have line (S : Block) (hs : S ∈ G) := byStep_line (F := F) Subset.rfl (sub hs)
  have cap : G.card ≤ (R.erase (0,0)).card := by
    apply endpoints line left right
    intro S hs
    have row := line S hs
    have l := (mem_Icc.mp (inside S hs (lo_mem row.ne))).1
    have r := (mem_Icc.mp (inside S hs (hi_mem row.ne))).2
    refine mem_erase.mpr ⟨?_,?_⟩
    · intro eq
      obtain ⟨u,v⟩ := Prod.mk.inj eq
      have l0 := lo_le (left hs)
      have r0 := le_hi (right hs)
      have l1 := index_of l0 (row.divides (lo_mem row.ne) (left hs))
      have r1 := index_of r0 (row.divides (right hs) (hi_mem row.ne))
      have sz := (mem_regular.mp (byStep_sub _ _ (sub hs))).2.2
      have span := row.width
      omega
    simp only [R,mem_product,mem_range,a,b]
    omega
  rw [card_erase_of_mem (by simp [R,a,b])] at cap
  simp only [R,card_product,card_range] at cap
  have fit : a+b ≤ (n-1)/2+2-24/2-1 := by
    have l := mem_Icc.mp hx
    have r := mem_Icc.mp hy
    unfold a b
    omega
  rw [sq]
  exact cap.trans (Nat.sub_le_sub_right
    ((product_bound a b).trans (Nat.div_le_div_right (Nat.mul_le_mul fit fit))) 1)

theorem edge (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (hx : x ∈ D n) (hy : y ∈ D n) (a : (y-x).natAbs = 2)
    (fixed : ∀ S ∈ regular F, S ⊆ D n → x ∈ S ∧ y ∈ S) :
    (longProgressions F 3 2).card + TripleInnerStep.loss n 2 2 + 1 ≤
      TripleEnd.stepCost (n-1) 2 := by
  have fee : TripleInnerStep.loss n 2 2 + 1 =
      ((n-1)/2+2-24/2)^2/4 - (((n-1)/2+2-24/2-1)^2/4 - 1) - 3 := by
    rcases (by omega : n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57)
      with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [Nat.add_assoc,fee]
  apply account w (by omega) (Or.inl rfl)
  intro A sub inside
  have both (S : Block) (hs : S ∈ A) :=
    fixed S (byStep_sub _ _ (sub hs)) (inside S hs)
  have left : Star A x := fun {_} h => (both _ h).1
  have right : Star A y := fun {_} h => (both _ h).2
  rcases le_total x y with h|h
  · exact adjacent sub inside hx hy (by omega) left right
  exact adjacent sub inside hy hx (by omega) right left

end
end Conjectures.Erdos272.Middle.TripleTinyStep
