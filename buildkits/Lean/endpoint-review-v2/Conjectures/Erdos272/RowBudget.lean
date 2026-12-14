module

public import Conjectures.Erdos272.GoodClasses

/-! A weighted packing of large members using pairs that escape the regular intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

/-- Two quantitative facts supplied by the simultaneous trace bound. -/
structure ErrorBudget (n : ℕ) (C : ℕ → ℕ) (τ : ℕ) : Prop where
  ray : ∀ {H : Family} {a b : ℤ}, Good H → Star H a → Star H b → a ≠ b →
    (H.filter fun S => ¬ AP (neighbours S a b)).card ≤ C (b-a).natAbs
  point : ∀ a ∈ board n, ∑ b ∈ (board n).erase a, C (b-a).natAbs ≤ τ

variable {cost : ℕ → ℕ} {τ : ℕ}

theorem incidence_eq {α β : Type} [DecidableEq β] (D : Finset α) (E : Finset β) (f : α → Finset β)
    (hs : ∀ a ∈ D, f a ⊆ E) :
    ∑ a ∈ D, (f a).card = ∑ b ∈ E, (D.filter (fun a => b ∈ f a)).card := by
  have hh := sum_comm (s := D) (t := E) (f := fun a b => if b ∈ f a then (1:ℕ) else 0)
  simp only [sum_boole,Nat.cast_id] at hh
  rw [← hh]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext b
  simp only [mem_filter]
  exact ⟨fun hb => ⟨hs a ha hb,hb⟩,And.right⟩

theorem ErrorBudget.star (he : ErrorBudget n cost τ) (hf : Good F) (hb : Inside n F)
    (hx : Star F x) (hx' : x ∈ board n) : ∑ S ∈ F, (exceptionalAt S x).card ≤ τ := by
  rw [incidence_eq F ((board n).erase x) (fun S => exceptionalAt S x)
    (fun S hS => (filter_subset ..).trans (erase_subset_erase _ (hb hS)))]
  apply le_trans _ (he.point _ hx')
  apply sum_le_sum
  intro y hy
  apply le_trans _ (he.ray (hf.sub (through_sub F y)) (hx.sub (through_sub F y))
    (star_through F y) (mem_erase.mp hy).1.symm)
  apply card_le_card
  intro S hS
  obtain ⟨hS,h₁⟩ := mem_filter.mp hS
  obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
  exact mem_filter.mpr ⟨mem_through.mpr ⟨hS,(mem_erase.mp h₂).2⟩,h₃⟩

def clipped (t : ℕ) (S : Block) := min t (fringe S).card
def rowWeight (k t : ℕ) (S : Block) :=
  clipped t S * (k - (clipped t S + 1))

def exposed (n : ℕ) (A : Family) (x : ℤ) : Pool :=
  ((board n) ×ˢ (board n)).filter fun p =>
    ∀ I ∈ A, x ∈ I → p.1 ∈ I → p.2 ∉ I

theorem exposed_le (n : ℕ) (A : Family) (x : ℤ) : (exposed n A x).card ≤ n^2 := by
  simpa [exposed,card_product,sq] using (card_filter_le (s := board n ×ˢ board n)
    (fun p => ∀ I ∈ A, x ∈ I → p.1 ∈ I → p.2 ∉ I))

theorem use_exposed (hf : Good F) (hb : Inside n F) (ha : A ⊆ F)
    (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F) (hx : Star G x) :
    ∑ S ∈ G, (rowTriples S x).card ≤ (exposed n A x).card := by
  apply count_disjoint (fun S => rowTriples S x)
  · intro S hS p hp
    obtain ⟨hh,hn⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hh
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb (hg hS) hu,hb (hg hS) hv⟩,?_⟩
    intro I hi hi' hiu hiv
    have eq := hf.unique (hg hS) (ha hi) (hx hS) hu hv hi' hiu hiv hn
    exact hn ((eq.symm ▸ hap I hi : AP S).spans (hx hS) hu hv)
  intro S hS T hT p hp hq
  obtain ⟨hh,hn⟩ := mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_product.mp hh
  obtain ⟨hu',hv'⟩ := mem_product.mp (mem_filter.mp hq).1
  exact hf.unique (hg hS) (hg hT) (hx hS) hu hv (hx hT) hu' hv' hn

theorem weight_bound (hx : x ∈ S) (hk : k ≤ S.card) (ht : t < k) :
    2 * rowWeight k t S ≤ (rowTriples S x).card + 2 * t * (exceptionalAt S x).card := by
  have hm : clipped t S ≤ t := min_le_left ..
  have he := row_weight hx hk (show clipped t S ≤ (fringe S).card from min_le_right ..) hm
  have hh : k - (clipped t S+1) + (clipped t S+1) = k := by omega
  unfold rowWeight
  nlinarith only [he,congrArg (fun a => clipped t S * a) hh]

def mass (G : Family) (W : Block → ℕ) (x : ℤ) := ∑ S ∈ through G x, W S

theorem ErrorBudget.admit (he : ErrorBudget n cost τ) (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) (hx : x ∈ board n) :
    2 * mass G (rowWeight k t) x ≤ (exposed n A x).card + 2 * t * τ := by
  have hu := (through_sub G x).trans hg
  have hv := he.star (hf.sub hu) (hb.sub hu) (star_through G x) hx
  have hw := use_exposed hf hb ha hap hu (star_through G x)
  have ha' := sum_le_sum (s:=through G x) (fun S hs => weight_bound
    (star_through G x hs) (hk S (through_sub G x hs)) ht)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at ha'
  exact ha'.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hv))

theorem cover_mass {α : Type} (G : Family) (W : Block → ℕ)
    (H : α → Family) {D : Finset α} (hh : ∀ S ∈ G, ∃ i ∈ D, S ∈ H i) :
    ∑ S ∈ G, W S ≤ ∑ i ∈ D, ∑ S ∈ H i, W S := by
  calc
    _ ≤ ∑ S ∈ G, ∑ i ∈ D, if S ∈ H i then W S else 0 := by
      apply sum_le_sum
      intro S hS
      obtain ⟨i,hi,hi'⟩ := hh S hS
      rw [← sum_filter]
      exact single_le_sum (f:=fun _ => W S) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hi,hi'⟩)
    _ ≤ ∑ i ∈ D, ∑ S ∈ H i, W S := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      exact sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2)

theorem hit_mass (W : Block → ℕ) (hh : ∀ S ∈ G, ∃ x ∈ B, x ∈ S) :
    ∑ S ∈ G, W S ≤ ∑ x ∈ B, mass G W x := by
  apply cover_mass G W (through G)
  intro S hs
  obtain ⟨x,hx,hx'⟩ := hh S hs
  exact ⟨x,hx,mem_through.mpr ⟨hs,hx'⟩⟩

theorem square_mass (hf : Good G) (hb : Inside n G) (hg : ∀ S ∈ G, S.Nonempty)
    (W : Block → ℕ) :
    (∑ S ∈ G, W S)^2 ≤ ∑ x ∈ board n, (mass G W x)^2 := by
  have hi (S : Block) (hs : S ∈ G) : ∑ T ∈ G, W T ≤ ∑ x ∈ S, mass G W x := by
    apply hit_mass
    intro T ht
    by_cases he : S = T
    · subst T
      obtain ⟨x,hx⟩ := hg S hs
      exact ⟨x,hx,hx⟩
    exact hf.meets hs ht he
  have hh := sum_le_sum (s:=G) (fun S hS => Nat.mul_le_mul_left (W S) (hi S hS))
  rw [← sum_mul,← sq] at hh
  refine hh.trans (le_of_eq ?_)
  calc
    _ = ∑ S ∈ G, ∑ x ∈ board n, if x ∈ S then W S * mass G W x else 0 := by
      refine sum_congr rfl (fun S hs => ?_)
      rw [← sum_filter,← mul_sum,filter_mem_eq_inter,inter_eq_right.mpr (hb hs)]
    _ = ∑ x ∈ board n, (mass G W x)^2 := by
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← sum_filter,← sum_mul,sq]
      rfl

theorem ErrorBudget.moment (he : ErrorBudget n cost τ) (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hap : ∀ S ∈ A, AP S) (hg : G ⊆ F)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) :
    (2 * ∑ S ∈ G, rowWeight k t S)^2 ≤
      ∑ x ∈ board n, ((exposed n A x).card + 2 * t * τ)^2 := by
  have hne (S : Block) (hS : S ∈ G) : S.Nonempty :=
    card_pos.mp (by have := hk S hS; omega)
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ (square_mass (hf.sub hg) (hb.sub hg) hne _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (he.admit hf hb ha hap hg hk ht hx) _

theorem ErrorBudget.hitting (he : ErrorBudget n cost τ) (hf : Good G) (hb : Inside n G)
    (hk : ∀ S ∈ G, k ≤ S.card) (ht : t < k) (hs : B ⊆ board n)
    (hh : ∀ S ∈ G, ∃ x ∈ B, x ∈ S) :
    2 * ∑ S ∈ G, rowWeight k t S ≤ B.card * (n^2 + 2*t*τ) := by
  apply (Nat.mul_le_mul_left 2 (hit_mass _ hh)).trans
  rw [mul_sum]
  have H (x : ℤ) (hx : x ∈ B) : 2 * mass G (rowWeight k t) x ≤ n^2 + 2*t*τ :=
    (he.admit hf hb (empty_subset G) (by simp) Subset.rfl hk ht (hs hx)).trans
      (Nat.add_le_add_right (exposed_le ..) _)
  simpa using sum_le_sum H

end
end Conjectures.Erdos272
