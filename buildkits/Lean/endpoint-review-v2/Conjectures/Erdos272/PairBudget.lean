module

public import Conjectures.Erdos272.RowBudget

/-! Covering by pairs selected from short witnesses. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

variable {cost : ℕ → ℕ} {τ : ℕ}

/-- When the union through the pair is an AP, at least the fringe size many points
are private to this set among the sets containing the pair. -/
theorem clipped_private (hf : Good G) (hb : Inside n G) (hx : Star G x) (hy : Star G y)
    (hp : ∀ S ∈ G, AP (neighbours S x y)) :
    ∑ S ∈ G, clipped t S ≤ n := by
  let V := fun S => S \ neighbours S x y
  have hp' : ∀ S ∈ G, V S ⊆ board n := fun _ hs => sdiff_subset.trans (hb hs)
  have hq : ∀ S ∈ G, ∀ T ∈ G, ∀ z ∈ V S, z ∈ V T → S = T := by
    intro S hs T ht z hz hz'
    obtain ⟨hu,hu'⟩ := mem_sdiff.mp hz
    exact hf.unique hs ht (hx hs) (hy hs) hu (hx ht) (hy ht) (mem_sdiff.mp hz').1
      (fun h => hu' (mem_neighbours.mpr ⟨hu,h⟩))
  rw [← card_board n]
  apply le_trans _ (count_disjoint V hp' hq)
  apply sum_le_sum
  intro S hs
  have hu := (core_longest ⟨_,hx hs⟩).longest
    (show neighbours S x y ⊆ S from filter_subset ..) (hp S hs)
  have := core_card S
  unfold V clipped
  rw [card_sdiff_of_subset (show neighbours S x y ⊆ S from filter_subset ..)]
  omega

theorem ErrorBudget.clipped_pair (he : ErrorBudget n cost τ) (hf : Good G) (hb : Inside n G)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    ∑ S ∈ G, clipped t S ≤ n + t * cost (y-x).natAbs := by
  let R := fun S => AP (neighbours S x y)
  have h : ∀ S ∈ G.filter R, R S := fun _ hS => (mem_filter.mp hS).2
  have sub : G.filter R ⊆ G := filter_subset ..
  have hn := clipped_private (t:=t) (hf.sub sub) (hb.sub sub) (hx.sub sub) (hy.sub sub) h
  have hw : ∀ S ∈ G.filter (fun S => ¬ R S), clipped t S ≤ t :=
    fun _ _ => min_le_left ..
  rw [← sum_filter_add_sum_filter_not G R]
  apply Nat.add_le_add hn
  apply (sum_le_sum hw).trans
  simpa [mul_comm,R] using Nat.mul_le_mul_left t (he.ray hf hx hy hne)

def shortWitnesses (F : Family) (h : ℕ) : Prop :=
  ∀ x : ℤ, ∃ S ∈ F, x ∉ S ∧ S.card ≤ h

theorem ErrorBudget.clipped_line (he : ErrorBudget n cost τ) (hf : Good F) (hb : Inside n F)
    (hg : G ⊆ F) (hx : Star G x) (hB : B ∈ F) (hn : x ∉ B) :
    ∑ S ∈ G, clipped t S ≤ B.card*n + t * ∑ y ∈ B, cost (y-x).natAbs := by
  have hi : ∀ S ∈ G, ∃ y ∈ B, y ∈ S :=
    fun _ hs => hf.meets hB (hg hs) (by rintro rfl; exact hn (hx hs))
  apply (hit_mass _ hi).trans
  have hp (y : ℤ) (hy : y ∈ B) : mass G (clipped t) y ≤ n + t * cost (y-x).natAbs := by
    have hs := through_sub G y
    exact he.clipped_pair (hf.sub (hs.trans hg)) (hb.sub (hs.trans hg))
      (hx.sub hs) (star_through G y) (by rintro rfl; contradiction)
  apply (sum_le_sum hp).trans
  simp [sum_add_distrib,← mul_sum]

theorem ErrorBudget.clipped_cover (he : ErrorBudget n cost τ) (hf : Good F) (hb : Inside n F)
    (hg : G ⊆ F) (hh : shortWitnesses F h) (hB : B ∈ F) (hcard : B.card ≤ h)
    (hp : ∀ S ∈ G, ∃ x ∈ B, x ∈ S)
    (hm : ∀ x ∈ board n, ∀ y ∈ board n, x ≠ y → cost (y-x).natAbs ≤ m) :
    ∑ S ∈ G, clipped t S ≤ h^2 * (n+t*m) := by
  apply (hit_mass _ hp).trans
  have bound (x : ℤ) (hx : x ∈ B) : mass G (clipped t) x ≤ h*(n+t*m) := by
    obtain ⟨Y,hY,hn,hs⟩ := hh x
    apply (he.clipped_line hf hb ((through_sub G x).trans hg) (star_through G x) hY hn).trans
    have he' : ∑ y ∈ Y, cost (y-x).natAbs ≤ Y.card*m := by
      have h (y : ℤ) (hy : y ∈ Y) : cost (y-x).natAbs ≤ m :=
        hm x (hb hB hx) y (hb hY hy) (by rintro rfl; contradiction)
      simpa using sum_le_sum h
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left t he') _).trans
    rw [show Y.card*n+t*(Y.card*m)=Y.card*(n+t*m) by ring]
    exact Nat.mul_le_mul_right _ hs
  apply (sum_le_sum bound).trans
  simpa [sq,mul_assoc] using Nat.mul_le_mul_right (h*(n+t*m)) hcard

end
end Conjectures.Erdos272
