module

public import LeanNext.AvoidanceHeight

/-!
An alternative to the grid calculation in paper/tex/pairs.tex,
Proposition pairs-pre, when n+3 ≤ 2m. Refine the charge of
equation pairs-large by deleting an entire interval A from the
possible private positions of every run meeting A in an edge.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightCharge
open Finset WorstPoint AvoidanceHeight
open scoped BigOperators Classical
noncomputable section

variable {n m : ℕ} {F G : Family} {S T D A B : Block} {x c : ℤ}

/-- Only points outside the given interval and the entire run can
serve as private positions. -/
def room (D A S : Block) (x : ℤ) := D \ (run S x ∪ A)

def price (D A S : Block) (x : ℤ) : ℚ :=
  ((S \ run S x).card : ℚ) / (room D A S x).card

theorem edge_sub (hx : x ∈ edges (S ∩ A)) : x ∈ edges S :=
  edges_mono inter_subset_left hx

theorem traced (hl : Line (S ∩ A) 1) (hx : x ∈ edges (S ∩ A)) :
    run S x ∩ A = S ∩ A :=
  Subset.antisymm (inter_subset_inter (run_sub S x) Subset.rfl)
    (subset_inter (sub_run hl.ap inter_subset_left hx) inter_subset_right)

private theorem free (hs : S ⊆ D) (hl : Line (S ∩ A) 1) (hx : x ∈ edges (S ∩ A)) :
    S \ run S x ⊆ room D A S x := by
  intro z hz
  obtain ⟨hzs,hz'⟩ := mem_sdiff.mp hz
  refine mem_sdiff.mpr ⟨hs hzs,?_⟩
  intro h
  rcases mem_union.mp h with h|h
  · exact hz' h
  exact hz' (sub_run hl.ap inter_subset_left hx (mem_inter.mpr ⟨hzs,h⟩))

private theorem room_pos (hs : S ⊆ D) (hl : Line (S ∩ A) 1) (bad : ¬ AP S)
    (hx : x ∈ edges (S ∩ A)) : (0:ℚ) < (room D A S x).card := by
  have hp := card_le_card (free hs hl hx)
  rw [card_sdiff_of_subset (run_sub S x)] at hp
  have h := run_short (edge_sub hx) bad
  exact_mod_cast (show 0 < (room D A S x).card by omega)

/-- At a single edge choose the row with least room. The extra
positions of every row lie in this same space and are disjoint. -/
theorem edge_charge (hf : Good G) (hb : ∀ S ∈ G, S ⊆ D)
    (bad : ∀ S ∈ G, ¬ AP S) (hl : ∀ S ∈ G, Line (S ∩ A) 1)
    (all : ∀ S ∈ G, x ∈ edges (S ∩ A)) :
    ∑ S ∈ G, price D A S x ≤ 1 := by
  by_cases hne : G.Nonempty
  · obtain ⟨T,ht,hmin⟩ := exists_min_image G (fun S => (room D A S x).card) hne
    have uniq : ∀ S ∈ G, ∀ U ∈ G, ∀ z ∈ S \ run S x, z ∈ U → S = U := by
      intro S hs U hu z hz hzu
      obtain ⟨hzs,hn⟩ := mem_sdiff.mp hz
      obtain ⟨h1,h2⟩ := edge_iff.mp (edge_sub (all S hs))
      obtain ⟨h3,h4⟩ := edge_iff.mp (edge_sub (all U hu))
      exact hf.unique hs hu h1 h2 hzs h3 h4 hzu (fun h => hn (mem_filter.mpr ⟨hzs,h⟩))
    have dis : ∑ S ∈ G, (S \ run S x).card ≤ (room D A T x).card := by
      apply count_disjoint (fun S => S \ run S x)
      · intro S hs z hz
        obtain ⟨hzd,hn⟩ := mem_sdiff.mp (free (hb S hs) (hl S hs) (all S hs) hz)
        refine mem_sdiff.mpr ⟨hzd,?_⟩
        intro hz'
        rcases mem_union.mp hz' with hu|hu
        · have he := uniq S hs T ht z hz (run_sub T x hu)
          exact (mem_sdiff.mp hz).2 (he.symm ▸ hu)
        exact hn (mem_union_right _ hu)
      · exact fun S hs U hu z hz hz' => uniq S hs U hu z hz (mem_sdiff.mp hz').1
    have pos (S) (hs : S ∈ G) := room_pos (hb S hs) (hl S hs) (bad S hs) (all S hs)
    apply le_of_mul_le_mul_right _ (pos T ht)
    rw [sum_mul,one_mul]
    refine le_trans (b := ∑ S ∈ G, ((S \ run S x).card : ℚ)) (sum_le_sum ?_) ?_
    · intro S hs
      have hle : ((room D A T x).card : ℚ) ≤ (room D A S x).card := by
        exact_mod_cast hmin S hs
      have hp : 0 ≤ price D A S x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left hle hp).trans_eq (div_mul_cancel₀ _ (pos S hs).ne')
    · exact_mod_cast dis
  rw [not_nonempty_iff_eq_empty.mp hne]
  simp

private theorem product {d t k : ℕ} (hk : 0 < k) (ht : 0 < t) (h : d+1 ≤ k+t) :
    d ≤ t*k := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  rw [hv,hu,add_mul,one_mul,mul_add,mul_one]
  omega

/-- If k usable edges remain and t positions lie outside the run,
the room has at most k+t-1 positions, hence at most kt positions. -/
theorem row_charge (hd : D.card+1 = n) (hs : S ⊆ D) (bad : ¬ AP S) (ha : A ⊆ D)
    (hl : Line (S ∩ A) 1)
    (size : (edges (S ∩ A) ∩ B).card + S.card + A.card ≥ n + (S ∩ A).card) :
    1 ≤ ∑ x ∈ edges (S ∩ A) ∩ B, price D A S x := by
  let E := edges (S ∩ A) ∩ B
  have hk : 0 < E.card := by
    have h1 := card_union_add_card_inter S A
    have h2 := card_le_card (union_subset hs ha)
    unfold E
    omega
  have hp : (0:ℚ) < E.card := by exact_mod_cast hk
  have hw : ∀ x ∈ E, 1 / (E.card:ℚ) ≤ price D A S x := by
    intro x hx
    have h := (mem_inter.mp hx).1
    have hc := room_pos hs hl bad h
    have ht := run_short (edge_sub h) bad
    have he := card_sdiff_add_card_eq_card (run_sub S x)
    have hd' := card_sdiff_add_card_eq_card (union_subset ((run_sub S x).trans hs) ha)
    have hu := card_union_add_card_inter (run S x) A
    rw [traced hl h] at hu
    unfold price
    rw [div_le_div_iff₀ hp hc,one_mul]
    have hroom : (room D A S x).card + 1 ≤ E.card + (S \ run S x).card := by
      unfold room E
      omega
    exact_mod_cast product hk (show 0 < (S \ run S x).card by omega) hroom
  have hw' := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self hp.ne'] at hw'
  exact hw'

/-- Use an arbitrary pool B of adjacencies in A. A different pool can
therefore pay for each of the trace patterns of the two boundary intervals. -/
theorem charged (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (sub : G ⊆ gaps F c) (hA : A ⊆ (board n).erase c)
    (trace : ∀ S ∈ G, Line (S ∩ A) 1)
    (size : ∀ S ∈ G, (edges (S ∩ A) ∩ B).card + S.card + A.card ≥ n + (S ∩ A).card) :
    G.card ≤ B.card := by
  let D := (board n).erase c
  have hd : D.card+1 = n := by
    have := mem_board.mp hc
    unfold D
    rw [card_erase_of_mem hc,card_board]
    omega
  have hg : G ⊆ avoids F c := sub.trans (filter_subset ..)
  have small : ∀ S ∈ G, S ⊆ D := fun _ hs => off hb (hg hs)
  have bad : ∀ S ∈ G, ¬ AP S := fun _ hs => (mem_crooked.mp (sub hs)).2
  let f := fun S x => if x ∈ edges (S ∩ A) then price D A S x else 0
  have h1 : ∑ _S ∈ G, (1 : ℚ) ≤ ∑ S ∈ G, ∑ x ∈ B, f S x := by
    apply sum_le_sum
    intro S hs
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,inter_comm B]
    exact row_charge hd (small S hs) (bad S hs) hA (trace S hs) (size S hs)
  have h2 : ∀ x ∈ B, ∑ S ∈ G, f S x ≤ 1 := by
    intro x _
    unfold f
    rw [← sum_filter]
    have hsub : G.filter (fun S => x ∈ edges (S ∩ A)) ⊆ G := filter_subset ..
    exact edge_charge ((hf.sub (hg.trans (avoids_sub F c))).sub hsub)
      (fun S hs => small S (hsub hs)) (fun S hs => bad S (hsub hs))
      (fun S hs => trace S (hsub hs)) (fun _ hs => (mem_filter.mp hs).2)
  rw [sum_comm] at h1
  have h3 := h1.trans (sum_le_sum h2)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h3
  exact_mod_cast h3

end
end Conjectures.Erdos272.Middle.HeightCharge
