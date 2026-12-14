module

public import Conjectures.Erdos272.TidalGrid

/-! Outward rounding preserves the absence of ordinary coverings. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


def roundOut (a b x : ℤ) := if keep b x then x else if x < a then x-1 else x+1

theorem round_keep (a b x : ℤ) : keep b (roundOut a b x) := by
  unfold roundOut keep stretch project
  split_ifs <;> omega

theorem round_span (h : Line S 1) (ha : a ∈ S) (hx : roundOut a b x ∈ S) : x ∈ S := by
  unfold roundOut at hx
  split at hx
  · exact hx
  split at hx
  · exact segment h hx ha (by omega) (by omega)
  exact segment h ha hx (by omega) (by omega)

theorem round_eq (hx : ¬keep b x) (hy : ¬keep b y)
    (he : roundOut a b x = roundOut a b y) : x = y := by
  simp only [roundOut,ite_eq_right hx,ite_eq_right hy] at he
  split_ifs at he <;> omega

theorem round_board (hn : x ∈ board n) (hu : 1 < x) (hv : x < n) :
    roundOut a b x ∈ board n := by
  rw [mem_board] at hn ⊢
  unfold roundOut
  split_ifs <;> omega

theorem round_exposed (h : Atlas n A a) :
    exposed n A x ⊆ exposed n A (roundOut a b x) := by
  intro p hp
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,fun I hi hx => ht I hi (round_span (h.line hi) (h.centre hi) hx)⟩


theorem round_flag (he : decide (keep b x) = decide (keep b y))
    (hr : roundOut a b x = roundOut a b y) : x = y := by
  by_cases h : keep b x
  · have hy : keep b y := of_decide_eq_true (he.symm.trans (decide_eq_true h))
    simpa only [roundOut,ite_eq_left h,ite_eq_left hy] using hr
  have hy : ¬keep b y := fun hh => h (of_decide_eq_true (he.trans (decide_eq_true hh)))
  exact round_eq h hy hr

def panel (n : ℕ) (b : ℤ) := (board n).filter (keep b)

def slice (n : ℕ) (A : Family) (b x : ℤ) :=
  exposed n A x ∩ (panel n b ×ˢ panel n b)

theorem slice_cost (h : Atlas n A a) (b x : ℤ) :
    (exposed n A x).card ≤ 4*(slice n A b x).card + 4*n := by
  let D := Icc (2:ℤ) ((n:ℤ)-1)
  let P := D ×ˢ D
  let U := exposed n A x ∩ P
  let V := (board n ×ˢ board n) \ P
  let W := (univ : Finset Bool) ×ˢ (univ : Finset Bool)
  let f := fun p : Pair => ((decide (keep b p.1),decide (keep b p.2)),
    roundOut a b p.1,roundOut a b p.2)
  have hd : D ⊆ board n := by
    intro y hy
    rw [mem_board]
    have := mem_Icc.mp hy
    omega
  have leg {y} (hy : y ∈ D) : roundOut a b y ∈ panel n b := by
    have := mem_Icc.mp hy
    exact mem_filter.mpr ⟨round_board (hd hy) (by omega) (by omega),round_keep ..⟩
  have hu : U.card ≤ (W ×ˢ slice n A b x).card := by
    apply count_inj f
    · intro p hp
      obtain ⟨hp,hq⟩ := mem_inter.mp hp
      obtain ⟨hy,hz⟩ := mem_product.mp hq
      have he : (roundOut a b p.1,roundOut a b p.2) ∈ panel n b ×ˢ panel n b := mem_product.mpr (show roundOut a b p.1 ∈ panel n b ∧ roundOut a b p.2 ∈ panel n b
        from ⟨leg hy,leg hz⟩)
      refine mem_product.mpr ⟨by simp [W,f],mem_inter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,he⟩⟩
      · exact mem_product.mpr ⟨(mem_filter.mp (leg hy)).1,(mem_filter.mp (leg hz)).1⟩
      intro I hi hx hI hI'
      exact (mem_filter.mp hp).2 I hi hx (round_span (h.line hi) (h.centre hi) hI)
        (round_span (h.line hi) (h.centre hi) hI')
    intro p hp q hq he
    simp only [f,Prod.mk.injEq] at he
    exact Prod.ext (round_flag he.1.1 he.2.1) (round_flag he.1.2 he.2.2)
  have hv : V.card ≤ 4*n := by
    have hd' : D.card = n-2 := by unfold D; rw [Int.card_Icc]; omega
    have hh := card_sdiff_add_card_eq_card (product_subset_product hd hd)
    rw [card_product,card_product,hd',card_board] at hh
    change V.card + (n-2)*(n-2)=n*n at hh
    have : n ≤ (n-2)+2 := by omega
    by_cases hn : 2 ≤ n
    · nlinarith only [hh,congrArg (fun v => v*v) (Nat.sub_add_cancel hn),hn,Nat.sub_add_cancel hn]
    nlinarith only [hh,show n ≤ 1 by omega,Nat.zero_le n, Nat.zero_le (n-2)]
  have hw : W.card = 4 := by decide
  rw [card_product,hw] at hu
  refine (count_union (A:=exposed n A x) (B:=U) (C:=V) ?_).trans (Nat.add_le_add hu hv)
  intro p hp
  by_cases he : p ∈ P
  · exact .inl (mem_inter.mpr ⟨hp,he⟩)
  exact .inr (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,he⟩)

end Tidal


end
end Conjectures.Erdos272
