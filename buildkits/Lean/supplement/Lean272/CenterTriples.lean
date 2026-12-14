module

public import Conjectures.Erdos272.TriplePrice

/-! Marked triple supply in the large-avoidance argument. The paper's zero-based
index c is the integer c + 1 on the project's board. We retain the two-sided
formula so that reflecting the mark is unnecessary. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CenterTriples
open Finset
open scoped Classical
noncomputable section

/-- Unordered triples of V containing p. -/
def triplesAt (V : Block) (p : ℤ) : Family :=
  (powersetCard 3 V).filter fun T => p ∈ T

theorem card_triplesAt {V : Block} {p : ℤ} (hp : p ∈ V) :
    (triplesAt V p).card = (V.card - 1).choose 2 := by
  let P := powersetCard 2 (V.erase p)
  have eq : triplesAt V p = P.image (fun S : Block => insert p S) := by
    ext T
    constructor
    · intro ht
      obtain ⟨hs,hp'⟩ := mem_filter.mp ht
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      refine mem_image.mpr ⟨T.erase p, mem_powersetCard.mpr ⟨?_,?_⟩, insert_erase hp'⟩
      · intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact mem_erase.mpr ⟨hne,hsub hx⟩
      · rw [card_erase_of_mem hp',hcard]
    · intro ht
      obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      have hn : p ∉ S := fun h => notMem_erase _ _ (hsub h)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp
        (hsub.trans (erase_subset ..)), ?_⟩, mem_insert_self ..⟩
      rw [card_insert_of_notMem hn,hcard]
  have inj : Set.InjOn (fun S : Block => insert p S) ↑P := by
    intro S hs T ht he
    have hS : p ∉ S := fun h => notMem_erase _ _ ((mem_powersetCard.mp hs).1 h)
    have hT : p ∉ T := fun h => notMem_erase _ _ ((mem_powersetCard.mp ht).1 h)
    change insert p S = insert p T at he
    ext x
    by_cases hx : x = p
    · simp [hx,hS,hT]
    · have hw : x ∈ insert p S ↔ x ∈ insert p T := by rw [he]
      simpa only [mem_insert,hx,false_or] using hw
  rw [eq,card_image_iff.mpr inj]
  unfold P
  rw [card_powersetCard,card_erase_of_mem hp]

theorem mem_three {x a : ℤ} {d : ℕ} :
    x ∈ seqAP a d 3 ↔ x = a ∨ x = a + d ∨ x = a + 2 * d := by
  rw [seqAP,show range 3 = {0,1,2} by decide]
  simp

theorem seq_mem_iff {n d : ℕ} {p a : ℤ} (hd : 0 < d) :
    seqAP a d 3 ∈ triplesAt (board n) p ↔
      1 ≤ a ∧ a + 2 * d ≤ n ∧ (p = a ∨ p = a + d ∨ p = a + 2 * d) := by
  rw [triplesAt,mem_filter,mem_powersetCard,seqAP_card _ hd,mem_three]
  constructor
  · rintro ⟨⟨hs,_⟩,hc⟩
    exact ⟨(mem_board.mp (hs (mem_three.mpr (.inl rfl)))).1,
      (mem_board.mp (hs (mem_three.mpr (.inr (.inr rfl))))).2,hc⟩
  · rintro ⟨hl,hr,hc⟩
    refine ⟨⟨?_,rfl⟩,hc⟩
    intro x hx
    rw [mem_three] at hx
    rw [mem_board]
    omega

/-- A progression is uniquely specified by its start and positive step. -/
theorem seq_three_inj {a b : ℤ} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : seqAP a d 3 = seqAP b e 3) : d = e ∧ a = b := by
  have hs := (seqAP_line a hd (by decide : 0 < 3)).step_eq
    (by rw [seqAP_card _ hd]; decide)
  have ht := (seqAP_line b he (by decide : 0 < 3)).step_eq
    (by rw [seqAP_card _ he]; decide)
  rw [h] at hs
  have ha : a ∈ seqAP b e 3 := by rw [← h]; exact mem_three.mpr (.inl rfl)
  have hb : b ∈ seqAP a d 3 := by rw [h]; exact mem_three.mpr (.inl rfl)
  rw [mem_three] at ha hb
  exact ⟨hs.symm.trans ht,by omega⟩

/-- With p at index i from the left, enumerate the first k positive steps. -/
def atIndex (p i : ℤ) (k : ℕ) : Family :=
  (range k).image fun j => seqAP (p - i * (↑(j + 1 : ℕ) : ℤ)) (j + 1) 3

theorem card_atIndex (p i : ℤ) (k : ℕ) : (atIndex p i k).card = k := by
  unfold atIndex
  rw [card_image_of_injective,card_range]
  intro j l h
  exact Nat.succ.inj (seq_three_inj (Nat.succ_pos j) (Nat.succ_pos l) h).1

theorem disjoint_atIndex (p : ℤ) {i l : ℤ} (hil : i ≠ l) (k m : ℕ) :
    Disjoint (atIndex p i k) (atIndex p l m) := by
  apply disjoint_left.mpr
  intro T ht hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  obtain ⟨s,_,hs⟩ := mem_image.mp hu
  obtain ⟨hd,ha⟩ := seq_three_inj (Nat.succ_pos s) (Nat.succ_pos j) hs
  have he : s = j := Nat.succ.inj hd
  subst s
  apply hil
  apply mul_right_cancel₀ (show (↑(j + 1 : ℕ) : ℤ) ≠ 0 by omega)
  omega

/-- Disjoint lists, in order of the mark being rightmost, leftmost and middle. -/
theorem marked_AP_eq {n c : ℕ} (hc : c < n) :
    (triplesAt (board n) (↑c + 1)).filter AP =
      atIndex (↑c + 1) 2 (c / 2) ∪ atIndex (↑c + 1) 0 ((n - 1 - c) / 2) ∪
      atIndex (↑c + 1) 1 (min c (n - 1 - c)) := by
  ext T
  rw [mem_union,mem_union]
  constructor
  · intro ht
    obtain ⟨hs,hap⟩ := mem_filter.mp ht
    obtain ⟨a,d,k,hd,_,rfl⟩ := (ap_iff _).mp hap
    have hk := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    rw [seqAP_card _ hd] at hk
    subst k
    obtain ⟨hl,hr,hp⟩ := (seq_mem_iff hd).mp hs
    have hd' : d - 1 + 1 = d := by omega
    rcases hp with hp | hp | hp
    · refine .inl (.inr (mem_image.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩))
      rw [hd',show (↑c : ℤ) + 1 - 0 * d = a by omega]
    · refine .inr (mem_image.mpr ⟨d-1,mem_range.mpr (lt_min (by omega) (by omega)),?_⟩)
      rw [hd',show (↑c : ℤ) + 1 - 1 * d = a by omega]
    · refine .inl (.inl (mem_image.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩))
      rw [hd',show (↑c : ℤ) + 1 - 2 * d = a by omega]
  · rintro ((ht | ht) | ht)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨(seq_mem_iff (Nat.succ_pos j)).mpr (by omega),
        (seqAP_line _ (Nat.succ_pos j) (by decide : 0 < 3)).ap⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨(seq_mem_iff (Nat.succ_pos j)).mpr (by omega),
        (seqAP_line _ (Nat.succ_pos j) (by decide : 0 < 3)).ap⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      have := lt_min_iff.mp (mem_range.mp hj)
      exact mem_filter.mpr ⟨(seq_mem_iff (Nat.succ_pos j)).mpr (by omega),
        (seqAP_line _ (Nat.succ_pos j) (by decide : 0 < 3)).ap⟩

theorem card_marked_AP {n c : ℕ} (hc : c < n) :
    ((triplesAt (board n) (↑c + 1)).filter AP).card =
      c / 2 + (n - 1 - c) / 2 + min c (n - 1 - c) := by
  rw [marked_AP_eq hc,card_union_of_disjoint,
    card_union_of_disjoint (disjoint_atIndex _ (by decide : (2 : ℤ) ≠ 0) _ _)]
  · rw [card_atIndex,card_atIndex,card_atIndex]
  · apply disjoint_left.mpr
    intro T ht hu
    rcases mem_union.mp ht with ht | ht
    · exact disjoint_left.mp (disjoint_atIndex _ (by decide : (2 : ℤ) ≠ 1) _ _) ht hu
    · exact disjoint_left.mp (disjoint_atIndex _ (by decide : (0 : ℤ) ≠ 1) _ _) ht hu

/-- Exact supply of marked nonprogression triples at any board index. -/
theorem card_marked_pool {n c : ℕ} (hc : c < n) :
    ((TriplePrice.pool (board n)).filter fun T => (↑c : ℤ) + 1 ∈ T).card =
      (n - 1).choose 2 - c / 2 - (n - 1 - c) / 2 - min c (n - 1 - c) := by
  have hp : (↑c : ℤ) + 1 ∈ board n := mem_board.mpr (by omega)
  have h := card_filter_add_card_filter_not (s := triplesAt (board n) (↑c + 1)) AP
  have he : ((triplesAt (board n) (↑c + 1)).filter fun T => ¬ AP T) =
      (TriplePrice.pool (board n)).filter fun T => (↑c : ℤ) + 1 ∈ T := by
    ext T
    simp only [triplesAt,TriplePrice.pool,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [card_marked_AP hc,he,card_triplesAt hp,card_board] at h
  omega

/-- The left-half formula D_n(c) in large.tex. -/
theorem card_marked_left {n c : ℕ} (hc : c < n) (hl : 2*c ≤ n-1) :
    ((TriplePrice.pool (board n)).filter fun T => (↑c : ℤ) + 1 ∈ T).card =
      (n - 1).choose 2 - c / 2 - (n - 1 - c) / 2 - c := by
  rw [card_marked_pool hc,min_eq_left (by omega : c ≤ n - 1 - c)]

end
end Conjectures.Erdos272.Middle.CenterTriples
