module

public import Conjectures.Erdos272.DescentIntervals
public import Conjectures.Erdos272.Spine

/-! A height threshold from three avoiders. Two intersections of common step
two use only one parity; the third intersection cannot be long enough. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace PairRay
namespace Dense
variable {S T U A B : Block} {n : ℕ} {F : Family} {x c : ℤ}

set_option maxHeartbeats 1300000

theorem union_le (h : A ⊆ board n) (g : B ⊆ board n) :
    A.card+B.card ≤ n+(A ∩ B).card := by
  have he := card_le_card (union_subset h g)
  rw [card_board] at he
  have := card_union_add_card_inter A B
  omega

theorem join (a : S ⊆ board n) (b : T ⊆ board n) (c : U ⊆ board n)
    (hS : 7*n+4 < 10*S.card) (hT : 7*n+4 < 10*T.card) (hU : 7*n+4 < 10*U.card) :
    2 ≤ ((T ∩ S) ∩ (U ∩ S)).card := by
  have hs := union_le b a
  have ht := union_le c a
  have hv := card_le_card (show (T ∩ S) ∪ (U ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  have he := card_union_add_card_inter (T ∩ S) (U ∩ S)
  omega

theorem span (a : S ⊆ board n) (b : T ⊆ board n)
    (hS : 7*n+4 < 10*S.card) (hT : 7*n+4 < 10*T.card) (h : AP (S ∩ T)) :
    Line (S ∩ T) 1 ∨ Line (S ∩ T) 2 := by
  obtain ⟨d,hd⟩ := h
  have hu := union_le a b
  have hp := hd.pos
  have hw := hd.bounds (inter_subset_left.trans a)
  rcases (show d = 1 ∨ d = 2 by
    by_contra! h'
    have := Nat.mul_le_mul_left ((S ∩ T).card-1) (show 3 ≤ d by omega)
    omega) with rfl|rfl
  · exact .inl hd
  exact .inr hd

theorem line_union (h : Line A 2) (g : Line B 2) (ha : A ⊆ board n)
    (hb : B ⊆ board n) (hx : x ∈ A) (hy : x ∈ B) :
    A ∪ B ⊆ residue n 2 x := by
  intro y h'
  refine mem_filter.mpr ⟨union_subset ha hb h',?_⟩
  rcases mem_union.mp h' with h'|h'
  · exact h.divides hx h'
  exact g.divides hy h'

theorem impossible (hn : 6 ≤ n) (a : S ⊆ board n) (b : T ⊆ board n) (c : U ⊆ board n)
    (hS : 7*n+4 < 10*S.card) (hT : 7*n+4 < 10*T.card) (hU : 7*n+4 < 10*U.card)
    (f : Line (T ∩ S) 2) (g : Line (U ∩ S) 2) (h : AP (T ∩ U)) : False := by
  have hp := join a b c hS hT hU
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((T ∩ S) ∩ (U ∩ S)).card by omega)
  obtain ⟨ht,hu⟩ := mem_inter.mp hx
  have hr := residue_count n (by decide : 0 < 2) x
  have hP := (card_le_card (line_union f g (inter_subset_left.trans b)
    (inter_subset_left.trans c) ht hu)).trans hr
  have h1 := union_le (union_subset b c) a
  rw [union_inter_distrib_right] at h1
  have h2 := card_union_add_card_inter T U
  rcases span b c hT hU h with hline|hline
  · have h3 := union_le a (inter_subset_left.trans b : T ∩ U ⊆ board n)
    have h4 := residue_width (S:=S ∩ (T ∩ U)) (a:=lo (T ∩ U)) (b:=hi (T ∩ U))
      (by decide : 0 < 2) (fun y hy z hz =>
        f.divides (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).2).1,(mem_inter.mp hy).1⟩)
          (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩))
      (fun _ h => ⟨lo_le (mem_inter.mp h).2, le_hi (mem_inter.mp h).2⟩)
      (lo_le (hi_mem hline.ne))
    rw [hline.width] at h4
    simp only [Nat.cast_one,mul_one] at h4
    omega
  have h3 := card_le_card (show T ∩ U ⊆ residue n 2 x from fun _ hy =>
    mem_filter.mpr ⟨b (mem_inter.mp hy).1,hline.divides
      (mem_inter.mpr ⟨(mem_inter.mp ht).1,(mem_inter.mp hu).1⟩) hy⟩)
  omega

end Dense
end PairRay
end
end Conjectures.Erdos272
