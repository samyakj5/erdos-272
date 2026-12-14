module

public import Conjectures.Erdos272.Pay

/-! The exact star bound with explicit deductions for the missing singleton, pairs and opposite-end pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {p : Pair} {Q : Pool}
open scoped Classical

def through (F : Family) (c : ℤ) := F.filter fun S => c ∈ S
def avoids (F : Family) (c : ℤ) := F.filter fun S => c ∉ S
def tiny (G : Family) := G.filter fun S => S.card ≤ 2
def crooked (G : Family) := G.filter fun S => ¬ AP S
def available (F : Family) (c : ℤ) (n : ℕ) : Block :=
  (board n).filter fun x => ∀ B ∈ avoids F c, x ∈ B

def base (n : ℕ) := n.choose 2 + 1
def szabo (n : ℕ) := base n + (n-1)/4

@[simp] theorem mem_through : S ∈ through F c ↔ S ∈ F ∧ c ∈ S := mem_filter
@[simp] theorem mem_avoids : S ∈ avoids F c ↔ S ∈ F ∧ c ∉ S := mem_filter
@[simp] theorem mem_crooked : S ∈ crooked G ↔ S ∈ G ∧ ¬ AP S := mem_filter
@[simp] theorem mem_tiny : S ∈ tiny G ↔ S ∈ G ∧ S.card ≤ 2 := mem_filter
@[simp] theorem mem_available : x ∈ available F c n ↔ x ∈ board n ∧
    ∀ B ∈ avoids F c, x ∈ B := mem_filter

theorem through_sub (F : Family) (c : ℤ) : through F c ⊆ F := filter_subset ..
theorem avoids_sub (F : Family) (c : ℤ) : avoids F c ⊆ F := filter_subset ..
theorem star_through (F : Family) (c : ℤ) : Star (through F c) c :=
  fun _ hs => (mem_through.mp hs).2

theorem Inside.sub (h : Inside n F) (hs : G ⊆ F) : Inside n G := fun _ h' => h (hs h')
theorem Star.sub (h : Star F c) (hs : G ⊆ F) : Star G c := fun _ h' => h (hs h')

theorem split_through (F : Family) (c : ℤ) :
    (through F c).card + (avoids F c).card = F.card := card_filter_add_card_filter_not _

theorem tiny_shape (hc : c ∈ S) (hl : S.card ≤ 2) : ∃ x ∈ S, S = {c,x} := by
  by_cases h : (S.erase c).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hn,hx'⟩ := mem_erase.mp hx
    refine ⟨x,hx',Eq.symm (eq_of_subset_of_card_le
      (insert_subset hc (singleton_subset_iff.mpr hx')) ?_)⟩
    simpa [hn.symm] using hl
  · have he := insert_erase hc
    rw [not_nonempty_iff_eq_empty.mp h] at he
    exact ⟨c,hc,by simpa using he.symm⟩

theorem tiny_count (hf : Good F) (hb : Inside n F) (hs : G ⊆ F)
    (hc : Star G c) : (tiny G).card ≤ (available F c n).card := by
  apply count_cert (fun S x => S = {c,x})
  · intro S hS
    obtain ⟨hS,hl⟩ := mem_tiny.mp hS
    obtain ⟨x,hx,he⟩ := tiny_shape (hc hS) hl
    refine ⟨x,mem_available.mpr ⟨hb (hs hS) hx,?_⟩,he⟩
    intro B hB
    obtain ⟨hB,hn⟩ := mem_avoids.mp hB
    have heq : S ≠ B := fun hh => hn (hh ▸ hc hS)
    obtain ⟨y,hy,hy'⟩ := hf.meets (hs hS) hB heq
    rw [he,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · contradiction
    exact hy'
  · intro S _ T _ x _ h k
    exact h.trans k.symm

theorem split_regular (G : Family) :
    G.card ≤ (tiny G).card + ((regular G).card + (crooked G).card) := by
  have h : G.card ≤ (tiny G).card + (regular G ∪ crooked G).card := by
    apply count_union
    intro S hs
    by_cases ht : S.card ≤ 2
    · exact .inl (mem_tiny.mpr ⟨hs,ht⟩)
    right
    by_cases hp : AP S
    · exact mem_union_left _ (mem_regular.mpr ⟨hs,hp,by omega⟩)
    exact mem_union_right _ (mem_crooked.mpr ⟨hs,hp⟩)
  exact h.trans (Nat.add_le_add_left (card_union_le ..) _)

/-- Every crooked set rooted at c admits a private pair outside Q. -/
def Redirect (G : Family) (c : ℤ) (Q : Pool) : Prop :=
  ∀ S ∈ G, ¬ AP S → ∃ p ∈ links c S, ¬ Spans S c p.1 p.2 ∧ p ∉ Q

theorem redirect_empty (hc : Star G c) : Redirect G c ∅ := by
  intro S hs h
  obtain ⟨x,hx,hn,y,hy,hm,hxy,k⟩ := private_pair (hc hs) h
  exact ⟨(x,y),mem_links.mpr ⟨hx,hy,hn,hm,hxy⟩,k,notMem_empty _⟩

theorem crooked_count (hf : Good G) (hb : Inside n G) (hc : Star G c)
    (hq : Redirect G c Q) :
    (crooked G).card ≤ ((links c (board n) \ Q) \ (covered (regular G) c \ Q)).card := by
  have hs : crooked G ⊆ G := filter_subset ..
  apply count_crooked hf hs (hc.sub hs)
  intro S hS
  obtain ⟨hi,hn⟩ := mem_crooked.mp hS
  obtain ⟨p,hp,hu,hq⟩ := hq S hi hn
  refine ⟨p,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨links_mono _ (hb hi) hp,hq⟩,?_⟩,hp,hu⟩
  intro hx
  obtain ⟨T,ht,hp'⟩ := mem_covered.mp (mem_sdiff.mp hx).1
  obtain ⟨ht,ht',-⟩ := mem_regular.mp ht
  have h1 := mem_links.mp hp
  have h2 := mem_links.mp hp'
  have eq := hf.unique hi ht (hc hi) h1.1 h1.2.1 (hc ht) h2.1 h2.2.1 hu
  exact hn (eq ▸ ht')

theorem combined_pay (hf : Good F) (hb : Inside n F) (hs : G ⊆ F)
    (hc : Star G c) (hq : Q ⊆ links c (board n)) (hr : Redirect G c Q) (hk : Safe n G c Q) :
    G.card + Q.card ≤ (available F c n).card + (links c (board n)).card +
      (credits F c n).card := by
  have h1 := tiny_count hf hb hs hc
  have h2 := crooked_count (hf.sub hs) (hb.sub hs) hc hr
  have h3 := regular_pay (hb.sub hs) hc hs hk
  have h4 := card_sdiff_add_card_eq_card hq
  have h5 := card_sdiff_add_card_eq_card (sdiff_subset_sdiff
    (covered_sub c ((hb.sub hs).sub (regular_sub G))) (Subset.rfl : Q ⊆ Q))
  have h6 := split_regular G
  omega

theorem base_decomp (hc : c ∈ board n) : n + (links c (board n)).card = base n := by
  have hn : 1 ≤ n := by have := mem_board.mp hc; omega
  rw [links_card hc,card_board,base]
  have h : n.choose 2 = (n-1).choose 1 + (n-1).choose 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hn]
    exact Nat.choose_succ_succ _ _
  rw [h,Nat.choose_one_right]
  omega

theorem rooted_pay (hf : Good F) (hb : Inside n F) (hs : G ⊆ F) (hc : Star G c) :
    G.card ≤ (available F c n).card + (links c (board n)).card + (credits F c n).card := by
  simpa using combined_pay hf hb hs hc (empty_subset _) (redirect_empty hc) (safe_empty n G c)

/-- The sharp common-point bound of Zhanfu Yang, via the full rectangle argument. -/
theorem sharp_star_bound (hf : Good F) (hb : Inside n F) (hc : Star F c) :
    F.card ≤ szabo n := by
  by_cases h : F.Nonempty
  · obtain ⟨S,hs⟩ := h
    have h1 := base_decomp (hb hs (hc hs))
    have h2 := rooted_pay hf hb Subset.rfl hc
    have h3 := credit_cap hb c
    have h4 := card_le_card (show available F c n ⊆ board n from filter_subset ..)
    rw [card_board] at h4
    unfold szabo
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Conjectures.Erdos272
