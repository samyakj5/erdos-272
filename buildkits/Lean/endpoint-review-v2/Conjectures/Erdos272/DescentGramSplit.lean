module

public import Conjectures.Erdos272.DescentGramCount
public import Conjectures.Erdos272.DescentHitCount

/-! Two shorter or partially overlapping witnesses, or a small layer of shortest members. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint.Gram
open scoped Classical
open PairRay.DescentArm
variable {n k : ℕ} {F G : Family} {B E T X I Y : Block} {x c u : ℤ}

def exactSize (F : Family) (k : ℕ) := F.filter fun S => S.card = k

structure Sparse (F : Family) (n k : ℕ) : Prop where
  large : ∀ S ∈ F, k ≤ S.card
  bound : (exactSize F k).card ≤ n

structure Blocks (F : Family) (n k : ℕ) (I X T : Block) : Prop where
  left : I ⊆ board n
  right : X ⊆ board n \ I
  positive : 1 ≤ I.card
  remaining : 2 ≤ T.card
  add : I.card + T.card = k
  either : (2 ≤ I.card ∧ X.card = T.card) ∨ X.card+1=T.card
  hit : ∀ S ∈ F, ¬Hits I S → Hits X S ∧ Hits T S
  diff : ∀ x ∈ X, x ∉ T

def Wide (F : Family) (n k : ℕ) := ∃ I X T, Blocks F n k I X T

theorem extract (w : Witness F n c B) (he : E ∈ F) (ht : T ∈ F)
    (hk : T.card = k) (hn : 2*k ≤ n) (hj : (E ∩ T).card+2 ≤ k)
    (hh : E.card < k ∨ E.card = k ∧ 2 ≤ (E ∩ T).card) : Wide F n k := by
  let I := E ∩ T
  let U := T \ I
  have hi : I ⊆ T := inter_subset_right
  have hu : U.card + I.card = k := (card_sdiff_add_card_eq_card hi).trans hk
  have hj' : 2 ≤ U.card := by change I.card+2 ≤ k at hj; omega
  have hp : 1 ≤ I.card := by
    obtain ⟨x,hx,hx'⟩ := w.good.hits he ht (w.good.ne w.many he)
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  let v := if E.card < k then U.card-1 else U.card
  have h₁ : (E \ T).card ≤ v := by
    have ht' : (E \ T).card + I.card = E.card := card_sdiff_add_card_inter E T
    unfold v
    split <;> omega
  have h₂ : v ≤ (board n \ T).card := by
    have hT := card_sdiff_add_card_eq_card (w.inside ht)
    rw [card_board] at hT
    unfold v
    split <;> omega
  obtain ⟨X,hX,hX',hv⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff (w.inside he) Subset.rfl) h₁ h₂
  refine ⟨I,X,U,hi.trans (w.inside ht),hX'.trans (sdiff_subset_sdiff Subset.rfl hi),hp,
    hj',by omega,?_,?_,?_⟩
  · rw [hv]
    unfold v
    split
    · exact .inr (by omega)
    next hg =>
      exact .inl ⟨(hh.resolve_left hg).2,rfl⟩
  · intro S hs hno
    obtain ⟨x,hx,hx'⟩ := w.good.hits he hs (w.good.ne w.many he)
    have hnx : x ∉ T := fun hxT => hno ⟨x,mem_inter.mpr ⟨hx,hxT⟩,hx'⟩
    exact ⟨⟨x,hX (mem_sdiff.mpr ⟨hx,hnx⟩),hx'⟩,
      hit_diff (w.good.hits ht hs (w.good.ne w.many ht)) hno⟩
  exact fun _ hx ht => (mem_sdiff.mp (hX' hx)).2 (mem_sdiff.mp ht).1

theorem split (w : Witness F n c B) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (hn : 2*Y.card ≤ n) : Wide F n Y.card ∨ Sparse F n Y.card := by
  by_cases h : ∀ S ∈ F, Y.card ≤ S.card
  case neg =>
    push Not at h
    obtain ⟨S,hs,hl⟩ := h
    have hu : u ∈ S := by
      by_contra hx
      exact hl.not_ge (r.lower S (mem_avoids.mpr ⟨hs,hx⟩))
    have hs' : S ∩ Y ⊂ S :=
      (ssubset_iff_of_subset inter_subset_left).mpr ⟨u,hu,
        fun hi => (mem_avoids.mp r.misses).2 (mem_inter.mp hi).2⟩
    exact .inl (extract w hs (mem_avoids.mp r.misses).1 rfl hn
      (by have := card_lt_card hs'; omega) (.inl hl))
  let G := exactSize F Y.card
  have he : G ⊆ F := filter_subset ..
  by_cases hw : ∃ S ∈ G, ∃ T ∈ G, 2 ≤ (S ∩ T).card ∧ (S ∩ T).card+2 ≤ Y.card
  · obtain ⟨S,hs,T,ht,h₁,h₂⟩ := hw
    exact .inl (extract w (he hs) (he ht) (mem_filter.mp ht).2 hn h₂
      (.inr ⟨(mem_filter.mp hs).2,h₁⟩))
  right
  refine ⟨h,Conjectures.Erdos272.Gram.Tight.rank (G:=G) (k:=Y.card)
    ⟨hk,fun _ hs => (mem_filter.mp hs).2,?_⟩ (w.inside.sub he)⟩
  intro S hs T ht hne
  have h₁ : 1 ≤ (S ∩ T).card := by
    obtain ⟨x,hx,hx'⟩ := w.good.hits (he hs) (he ht) (w.good.ne w.many (he hs))
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  have h₂ : (S ∩ T).card < Y.card := by
    by_contra! h₀
    have hS : S = S ∩ T := eq_of_subset_of_card_le inter_subset_left
      ((mem_filter.mp hs).2.le.trans h₀) |>.symm
    have hT : T = S ∩ T := eq_of_subset_of_card_le inter_subset_right
      ((mem_filter.mp ht).2.le.trans h₀) |>.symm
    exact hne (hS.trans hT.symm)
  have h₃ : ¬ (2 ≤ (S ∩ T).card ∧ (S ∩ T).card+2 ≤ Y.card) :=
    fun hv => hw ⟨S,hs,T,ht,hv⟩
  omega

end WorstPoint.Gram

end
end Conjectures.Erdos272
