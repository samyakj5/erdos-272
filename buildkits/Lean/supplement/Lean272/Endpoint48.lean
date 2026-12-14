module

public import Conjectures.Erdos272.ReduceSecond

/-! Short progressions at the exceptional pivot in endpoints.tex (the size-six ledger).
The project board starts at one, so the distinguished coordinate and pivot are 11 and 26.
Progression indices, including the last index m, start at zero. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.Endpoint48
open Finset WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {S T B Y : Block} {F : Family} {d : ℤ}

/-- A progression crossing the pivot and containing 11 cannot have many earlier terms.
This uses the left board boundary and the actual right endpoint of the progression. -/
theorem index_le {u i m : ℕ} (h : Line S u) (hb : S ⊆ board 48)
    (hp : 26 ≤ hi S) (hm : hi S = lo S + m * (u : ℤ))
    (hc : lo S + i * (u : ℤ) = 11) (him : i ≤ m) : 25 * i ≤ 10 * m := by
  have ha := (h.bounds hb).1
  have hleft : (i : ℤ) * u ≤ 10 := by omega
  have hright : 15 ≤ ((m : ℤ) - i) * u := by
    rw [sub_mul]
    omega
  have h₁ := mul_le_mul_of_nonneg_left hleft (show 0 ≤ (m : ℤ) - i by omega)
  have h₂ := mul_le_mul_of_nonneg_left hright (show 0 ≤ (i : ℤ) by omega)
  have he : (i : ℤ) * 15 ≤ ((m : ℤ) - i) * 10 := by
    apply le_trans h₂
    rw [← mul_assoc, mul_comm (i : ℤ), mul_assoc]
    exact h₁
  omega

/-- Codes are triples (last index, index of 11, index of d). -/
def codes (d : ℤ) : Finset (ℕ × ℕ × ℕ) :=
  (range 5).biUnion fun m =>
    (range (if 3 ≤ m then 2 else 1)).biUnion fun i =>
      (range (if 11 < d then m - i else i)).image fun q =>
        (m, i, if 11 < d then i + 1 + q else q)

/-- With d to the right the rows contribute 1, 2, 3+2, 4+3 choices.
To the left only the last two lengths contribute, once each. -/
theorem codes_card (d : ℤ) : (codes d).card ≤ if 11 < d then 15 else 2 := by
  apply le_trans (b := ∑ m ∈ range 5, ∑ i ∈ range (if 3 ≤ m then 2 else 1),
    (if 11 < d then m - i else i))
  · unfold codes
    refine card_biUnion_le.trans (sum_le_sum fun m _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
    exact card_image_le.trans (le_of_eq (card_range _))
  · by_cases hd : 11 < d <;> norm_num [hd, sum_range_succ]

/-- The two marked positions determine the common difference and the initial term. -/
def Represents (d : ℤ) (S : Block) (z : ℕ × ℕ × ℕ) : Prop :=
  ∃ (a : ℤ) (u : ℕ), 0 < u ∧ S = seqAP a u (z.1 + 1) ∧
    a + z.2.1 * (u : ℤ) = 11 ∧ a + z.2.2 * (u : ℤ) = d

theorem represents_unique (hd : 11 ≠ d) {z : ℕ × ℕ × ℕ}
    (hs : Represents d S z) (ht : Represents d T z) : S = T := by
  obtain ⟨a,u,_,hS,ha,hb⟩ := hs
  obtain ⟨b,v,_,hT,hc,he⟩ := ht
  have hu : ((z.2.2 : ℤ) - z.2.1) * u = d - 11 := by rw [sub_mul]; omega
  have hv : ((z.2.2 : ℤ) - z.2.1) * v = d - 11 := by rw [sub_mul]; omega
  have hn : (z.2.2 : ℤ) - z.2.1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hu
    omega
  have huv : (u : ℤ) = v := mul_left_cancel₀ hn (hu.trans hv.symm)
  have huv' : u = v := by omega
  subst v
  have hab : a = b := add_right_cancel (ha.trans hc.symm)
  rw [hS,hT,hab]

theorem exists_code (hd : 11 ≠ d) (hb : S ⊆ board 48) (h : AP S)
    (hc : 11 ∈ S) (hx : d ∈ S) (hp : 26 ≤ hi S) (hk : S.card ≤ 5) :
    ∃ z ∈ codes d, Represents d S z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨m,hm,hs⟩ := hu.exact
  have hs' : S.card = m + 1 := by
    conv => lhs; rw [hs, seqAP_card _ hu.pos]
  rw [hs] at hc hx
  obtain ⟨i,hi,hi'⟩ := mem_seqAP.mp hc
  obtain ⟨l,hl,hl'⟩ := mem_seqAP.mp hx
  have hbound := index_le hu hb hp hm hi' (by omega)
  refine ⟨(m,i,l), ?_, lo S, u, hu.pos, hs, hi', hl'⟩
  unfold codes
  refine mem_biUnion.mpr ⟨m,mem_range.mpr (by omega),?_⟩
  refine mem_biUnion.mpr ⟨i,mem_range.mpr ?_,?_⟩
  · split <;> omega
  · have hpos : (0 : ℤ) ≤ u := by omega
    by_cases hr : 11 < d
    · have hil : i < l := by
        by_contra! hv
        have := mul_le_mul_of_nonneg_right (show (l : ℤ) ≤ i by omega) hpos
        omega
      refine mem_image.mpr ⟨l - (i+1),mem_range.mpr ?_,?_⟩
      · rw [ite_eq_left hr]
        omega
      · simp [hr, show i + 1 + (l - (i + 1)) = l by omega]
    · have hli : l < i := by
        by_contra! hv
        have := mul_le_mul_of_nonneg_right (show (i : ℤ) ≤ l by omega) hpos
        omega
      refine mem_image.mpr ⟨l,mem_range.mpr ?_,?_⟩
      · rw [ite_eq_right hr]
        exact hli
      · rw [ite_eq_right hr]

/-- A bound for an arbitrary family of short progressions through the two points.
The hypothesis on the right endpoint suffices since every row contains 11. -/
theorem family_card (hd : 11 ≠ d) (hb : Inside 48 F) (hc : Star F 11) (hx : Star F d)
    (h : ∀ S ∈ F, AP S ∧ S.card ≤ 5 ∧ 26 ≤ hi S) :
    F.card ≤ if 11 < d then 15 else 2 := by
  refine le_trans (count_cert (Represents d) ?_ ?_) (codes_card d)
  · intro S hS
    obtain ⟨ha,hk,hp⟩ := h S hS
    exact exists_code hd (hb hS) ha (hc hS) (hx hS) hp hk
  · intro S _ T _ z _ hs ht
    exact represents_unique hd hs ht

/-- Include pairs in the short progression reserve. -/
def shortRows (F : Family) : Family :=
  F.filter fun S => AP S ∧ 2 ≤ S.card ∧ S.card ≤ 5

/-- The two avoidance minima force both marked terms in every row being counted. -/
theorem endpoint_card (w : Witness F 48 11 B) (r : Second F 11 d Y)
    (hB : 6 ≤ B.card) (hY : 6 ≤ Y.card) (hp : ∀ S ∈ F, 26 ≤ hi S) :
    (shortRows F).card ≤ if 11 < d then 15 else 2 := by
  have sub : shortRows F ⊆ F := filter_subset ..
  refine family_card r.diff (w.inside.sub sub) ?_ ?_ ?_
  · intro S hS
    have hk := (mem_filter.mp hS).2.2.2
    by_contra hn
    have := w.lower S (mem_avoids.mpr ⟨sub hS,hn⟩)
    omega
  · intro S hS
    have hk := (mem_filter.mp hS).2.2.2
    by_contra hn
    have := r.lower S (mem_avoids.mpr ⟨sub hS,hn⟩)
    omega
  · intro S hS
    obtain ⟨hs,ha,_,hk⟩ := mem_filter.mp hS
    exact ⟨ha,hk,hp S hs⟩

/-- Applying the reserve correction to the recorded margin of -61 quarters at q = 21. -/
theorem corrected_margin (w : Witness F 48 11 B) (r : Second F 11 d Y)
    (hB : 8 ≤ B.card) (hY : 6 ≤ Y.card) (hp : ∀ S ∈ F, 26 ≤ hi S) :
    14 ≤ (-61 : ℤ) + (20 - ((shortRows F).card : ℤ)) * (21 - 6) := by
  have h := endpoint_card w r (by omega) hY hp
  split at h <;> omega

end
end Conjectures.Erdos272.Middle.Endpoint48
