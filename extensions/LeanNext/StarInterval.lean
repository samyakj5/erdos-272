module

public import LeanNext.PairWindow
public import Conjectures.Erdos272.CoprimeMarks

/-!
paper/tex/pairs.tex, (eq:pairs-window). An interval minimum for both
primitive-pair penalties. Each point of the first interval is allowed
its own cheapest terminal interval. The second interval slides as a
whole, retaining exactly its pairs with at least one terminal point.
All counts reduce to one prefix table of coprime positive pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarInterval
open Finset ReserveGrid PairWindow
open scoped Classical BigOperators
noncomputable section

variable {A B X Y : Block} {N l r x y a b t : ℕ} {α p q β : ℤ}

abbrev stripe (x a : ℕ) : Block := Plane.seg x (x+a)
abbrev ordered := Plane.tally
abbrev matrix := Plane.pref
def rectangle (x a y b : ℕ) :=
  matrix (x+a) (y+b) + matrix x y - (matrix x (y+b) + matrix (x+a) y)
def same (x b : ℕ) := rectangle x b x b / 2

private theorem stripe_mem {i : ℤ} : i ∈ stripe x a ↔ x < i ∧ i ≤ (x:ℤ)+a := by
  simp only [stripe, Plane.seg, mem_Ioc, Nat.cast_add]

private theorem join (x a b : ℕ) : stripe x a ∪ stripe (x+a) b = stripe x (a+b) := by
  ext i
  rw [mem_union, stripe_mem, stripe_mem, stripe_mem]
  omega

private theorem separate (x a b : ℕ) : Disjoint (stripe x a) (stripe (x+a) b) := by
  apply disjoint_left.mpr
  intro i hi hj
  rw [stripe_mem] at hi hj
  omega

theorem rectangle_eq (x a y b : ℕ) :
    rectangle x a y b = ordered (stripe x a) (stripe y b) := by
  have h := Plane.corners (show x ≤ x+a by omega) (show y ≤ y+b by omega)
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq] at h
  have he : ordered (stripe x a) (stripe y b) + matrix (x+a) y + matrix x (y+b) =
      matrix (x+a) (y+b) + matrix x y := by exact_mod_cast h
  unfold rectangle
  omega

theorem same_eq (x b : ℕ) : same x b = primitiveCount (stripe x b) := by
  have hs : Plane.diag (stripe x b) ⊆ ({(1,1)}:Pool) := by
    rintro ⟨i,j⟩ hp
    simp only [Plane.diag, mem_filter, mem_sift, mem_product, stripe_mem] at hp
    obtain ⟨⟨⟨hi,_⟩,hg⟩,rfl⟩ := hp
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Nat.gcd_self] at hg
    have he : i = 1 := by omega
    exact mem_singleton.mpr (by rw [he])
  have hd := card_le_card hs
  rw [card_singleton] at hd
  rw [same, rectangle_eq]
  change Plane.tally (stripe x b) (stripe x b) / 2 = (sift (pairs (stripe x b))).card
  rw [Plane.pair_count]
  omega

set_option maxHeartbeats 500000 in
private theorem count_join (h : ∀ i ∈ A, ∀ j ∈ B, i < j) :
    primitiveCount (A ∪ B) = primitiveCount A + primitiveCount B + ordered A B := by
  have he : sift (pairs (A ∪ B)) =
      sift (pairs A) ∪ sift (pairs B) ∪ sift (A ×ˢ B) := by
    ext e
    simp only [mem_sift, mem_pairs, mem_union, mem_product]
    by_cases h1 : e.1 ∈ A
    · by_cases h2 : e.2 ∈ B
      · have := h _ h1 _ h2
        tauto
      tauto
    by_cases h2 : e.1 ∈ B
    · by_cases h3 : e.2 ∈ A
      · have hn := (h _ h3 _ h2).not_gt
        tauto
      tauto
    tauto
  have hd (i : ℤ) (hi : i ∈ A) (hi' : i ∈ B) : False := (lt_irrefl i) (h _ hi _ hi')
  have h1 : Disjoint (sift (pairs A)) (sift (pairs B)) := by
    apply disjoint_left.mpr
    exact fun _ hs ht => hd _ (mem_pairs.mp (mem_sift.mp hs).1).1
      (mem_pairs.mp (mem_sift.mp ht).1).1
  have h2 : Disjoint (sift (pairs A) ∪ sift (pairs B)) (sift (A ×ˢ B)) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_sift.mp he').1
    rcases mem_union.mp he with hs|hs
    · exact hd _ (mem_pairs.mp (mem_sift.mp hs).1).2.1 hy
    exact hd _ hx (mem_pairs.mp (mem_sift.mp hs).1).1
  unfold primitiveCount ordered Plane.tally
  rw [he, card_union_of_disjoint h2, card_union_of_disjoint h1]

def rootPrice (N l r : ℕ) :=
  if l+r ≤ N then same 0 l + same 0 r + matrix l r else 0

private theorem below_eq (l : ℕ) :
    primitiveCount (Plane.below l) = primitiveCount (stripe 0 l) := by
  let f : Pair → Pair := fun e => (-e.2, -e.1)
  have hf : Function.Involutive f := by rintro ⟨i,j⟩; simp [f]
  have hm (e : Pair) : e ∈ sift (pairs (Plane.below l)) ↔ f e ∈ sift (pairs (stripe 0 l)) := by
    have he : Int.gcd (-e.2) (-e.1) = Int.gcd e.1 e.2 := by
      simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_neg]
      exact Nat.gcd_comm _ _
    simp only [f, Plane.below, mem_sift, mem_pairs, stripe_mem, mem_Ico, he]
    omega
  apply le_antisymm
  · exact count_inj f (fun e he => (hm e).mp he) (fun _ _ _ _ he => hf.injective he)
  refine count_inj f ?_ (fun _ _ _ _ he => hf.injective he)
  intro e he
  exact (hm _).mpr (by rwa [hf e])

theorem root_lower (l r : ℕ) (h : l+r ≤ N) :
    rootPrice N l r ≤ (prim l r).card := by
  have he : marks l r = Plane.below l ∪ stripe 0 r := by
    ext x
    simp only [mem_marks, mem_union, Plane.below, mem_Ico, stripe_mem]
    omega
  have hs : ∀ i ∈ Plane.below l, ∀ j ∈ stripe 0 r, i < j := by
    intro i hi j hj
    have := (mem_Ico.mp hi).2
    have := (stripe_mem.mp hj).1
    omega
  have hc : ordered (Plane.below l) (stripe 0 r) = matrix l r := by
    simpa only [ordered, stripe, Nat.zero_add, matrix, Plane.pref] using
      Plane.negative l (Plane.seg 0 r)
  change rootPrice N l r ≤ primitiveCount (marks l r)
  apply le_of_eq
  rw [rootPrice, ite_eq_left h, same_eq, same_eq, he, count_join hs, below_eq, hc]

/-- The minimum of f at offsets from 0 through n, inclusive. -/
def leastAt (n : ℕ) (f : ℕ → ℕ) :=
  ((range (n+1)).image f).min' ⟨f 0, mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩

theorem leastAt_le {i n : ℕ} (f : ℕ → ℕ) (hi : i ≤ n) : leastAt n f ≤ f i :=
  min'_le _ _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩)

def within (N b t : ℕ) :=
  leastAt (N-b) (fun y => same y b - same y (b-t))

def pointCost (N t i : ℕ) :=
  leastAt (N-t-i) (fun z => rectangle (i-1) 1 (i+z) t)

def across (N a t : ℕ) :=
  leastAt (N-t-a) fun x => ∑ i ∈ stripe x a, pointCost N t i.toNat

def emptyPrice (N a b : ℕ) := within N a a + within N b b + across N a b
def visitorPrice (N a b t : ℕ) := within N b t + across N a t

theorem within_le (hn : y+b ≤ N) (t : ℕ) :
    within N b t ≤ primitiveCount (stripe y b) - primitiveCount (stripe y (b-t)) := by
  rw [← same_eq, ← same_eq]
  exact leastAt_le _ (show y ≤ N-b by omega)

theorem across_le (h : x+a ≤ y) (hn : y+t ≤ N) :
    across N a t ≤ ordered (stripe x a) (stripe y t) := by
  unfold across
  refine (leastAt_le _ (show x ≤ N-t-a by omega)).trans ?_
  have one (i : ℤ) (hi : i ∈ stripe x a) :
      pointCost N t i.toNat ≤ (sift (({i}:Block) ×ˢ stripe y t)).card := by
    rw [stripe_mem] at hi
    have h1 : y-i.toNat ≤ N-t-i.toNat := by omega
    have ht := leastAt_le (fun z => rectangle (i.toNat-1) 1 (i.toNat+z) t) h1
    have he : stripe (i.toNat-1) 1 = {i} := by
      ext z
      rw [stripe_mem, mem_singleton]
      omega
    rw [show i.toNat+(y-i.toNat) = y by omega, rectangle_eq, he] at ht
    exact ht
  refine (sum_le_sum one).trans ?_
  apply count_disjoint
  · intro i hi e he
    obtain ⟨he, hg⟩ := mem_sift.mp he
    obtain ⟨hl, hr⟩ := mem_product.mp he
    exact mem_sift.mpr ⟨mem_product.mpr ⟨(mem_singleton.mp hl).symm ▸ hi, hr⟩, hg⟩
  intro i _ j _ e hi hj
  exact (mem_singleton.mp (mem_product.mp (mem_sift.mp hi).1).1).symm.trans
    (mem_singleton.mp (mem_product.mp (mem_sift.mp hj).1).1)

private theorem left_before (h : x+a ≤ y) (b : ℕ) :
    ∀ i ∈ stripe x a, ∀ j ∈ stripe y b, i < j := by
  intro i hi j hj
  rw [stripe_mem] at hi hj
  omega

theorem empty_stripes (h : x+a ≤ y) (hn : y+b ≤ N) :
    emptyPrice N a b ≤ primitiveCount (stripe x a ∪ stripe y b) := by
  rw [emptyPrice, count_join (left_before h b)]
  have h1 := within_le (show x+a ≤ N by omega) a
  have h2 := within_le hn b
  have h3 := across_le h hn
  omega

theorem visitor_stripes (h : x+a ≤ y) (hn : y+b ≤ N) (ht : t ≤ b) :
    visitorPrice N a b t + primitiveCount (stripe x a ∪ stripe y (b-t)) ≤
      primitiveCount (stripe x a ∪ stripe y b) := by
  rw [visitorPrice, count_join (left_before h (b-t)), count_join (left_before h b)]
  have h1 := within_le hn t
  have h2 := across_le (show x+a ≤ y+(b-t) by omega) (show y+(b-t)+t ≤ N by omega)
  have h3 : ordered (stripe x a) (stripe y (b-t) ∪ stripe (y+(b-t)) t) =
      ordered (stripe x a) (stripe y (b-t)) + ordered (stripe x a) (stripe (y+(b-t)) t) :=
    Plane.split_right (separate y (b-t) t) _
  rw [join, Nat.sub_add_cancel ht] at h3
  have h4 : primitiveCount (stripe y (b-t)) ≤ primitiveCount (stripe y b) := by
    have hs : stripe y (b-t) ⊆ stripe y b := by
      intro i hi
      rw [stripe_mem] at hi ⊢
      omega
    exact card_le_card (filter_subset_filter _ (pairs_mono hs))
  omega

private theorem active_eq (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β) :
    active α p q β = stripe (α-1).toNat (p-α).toNat ∪ stripe q.toNat (β-q).toNat := by
  ext i
  simp only [active, mem_union, stripe_mem, mem_Ico, mem_Ioc]
  omega

theorem empty_lower (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hn : β ≤ N) :
    emptyPrice N (p-α).toNat (β-q).toNat ≤ primitiveCount (active α p q β) := by
  rw [active_eq ha hp hq hb]
  exact empty_stripes (by omega) (by omega)

theorem visitor_lower (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hn : β ≤ N) (hr : p ≤ (r : ℤ)) :
    visitorPrice N (p-α).toNat (β-q).toNat (β-max q (r:ℤ)).toNat +
        primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) ≤ primitiveCount (active α p q β) := by
  have he : active α p q β ∩ Icc 1 (r:ℤ) =
      stripe (α-1).toNat (p-α).toNat ∪ stripe q.toNat
        ((β-q).toNat - (β-max q (r:ℤ)).toNat) := by
    ext i
    simp only [active, mem_inter, mem_union, mem_Icc, mem_Ico, mem_Ioc, stripe_mem]
    omega
  rw [he, active_eq ha hp hq hb]
  exact visitor_stripes (by omega) (by omega) (by omega)

/-- Exact four-corner version for the small-board endpoint checks. -/
theorem active_exact (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β) :
    primitiveCount (active α p q β) =
      same (α-1).toNat (p-α).toNat + same q.toNat (β-q).toNat +
        rectangle (α-1).toNat (p-α).toNat q.toNat (β-q).toNat := by
  rw [active_eq ha hp hq hb, same_eq, same_eq, rectangle_eq]
  exact count_join (left_before (by omega) _)

/-- Exact overlap, including the case in which no right term is visible. -/
theorem clipped_exact (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hr : p ≤ (r : ℤ)) :
    primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) =
      same (α-1).toNat (p-α).toNat + same q.toNat (min β (r:ℤ)-q).toNat +
        rectangle (α-1).toNat (p-α).toNat q.toNat (min β (r:ℤ)-q).toNat := by
  have he : active α p q β ∩ Icc 1 (r:ℤ) =
      stripe (α-1).toNat (p-α).toNat ∪ stripe q.toNat (min β (r:ℤ)-q).toNat := by
    ext i
    simp only [active, mem_inter, mem_union, mem_Icc, mem_Ico, mem_Ioc, stripe_mem]
    omega
  rw [he, same_eq, same_eq, rectangle_eq]
  exact count_join (left_before (by omega) _)

end
end Conjectures.Erdos272.Middle.StarInterval
