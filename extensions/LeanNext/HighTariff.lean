module

public import LeanNext.IntervalCells
public import Conjectures.Erdos272.TriplePrice

/-! The ordinary-grid estimate in the proof of (lg:high), paper/tex/large.tex,
lines 1694–1722. We prove the first line of (lg:tariff-formula) by splitting
unordered triples according to their first gap. For any lower bound on the
number of ordinary members we then specialize to the least possible width. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HighTariff
open Finset Holes IntervalCells WorstPoint TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {F A : Family} {n a s w : ℕ} {p : ℤ} {T : Block}

def m0 (w : ℕ) := (w+1)^2 / 4 - 3
def w0 (a : ℕ) := Nat.sqrt (4*a+11)

/-- Unordered triples not contained in any of the intervals in A. -/
def missing (A : Family) (R : Block) : Family :=
  (powersetCard 3 R).filter fun T => ∀ I ∈ A, ¬ T ⊆ I

private theorem interior (h : Atlas n A p) (ne : A.Nonempty)
    (large : ∀ I ∈ A, 3 ≤ I.card) :
    ∃ c : ℤ, Atlas n A c ∧ c-1 ∈ region A ∧ c+1 ∈ region A := by
  obtain ⟨J,hJ⟩ := ne
  have he : (region A).Nonempty := ⟨p,mem_region.mpr ⟨J,hJ,h.centre hJ⟩⟩
  let c := min (max p (lo (region A) + 1)) (hi (region A) - 1)
  have bounds (I : Block) (hiA : I ∈ A) :
      lo I ≤ c ∧ c ≤ hi I ∧ lo (region A) < c ∧ c < hi (region A) := by
    have hl := lo_le (mem_region.mpr ⟨I,hiA,lo_mem (h.line hiA).ne⟩)
    have hr := le_hi (mem_region.mpr ⟨I,hiA,hi_mem (h.line hiA).ne⟩)
    have hu := lo_le (h.centre hiA)
    have hv := le_hi (h.centre hiA)
    have ht := large I hiA
    rw [(h.line hiA).interval,Int.card_Icc] at ht
    unfold c
    omega
  have hcx := (bounds J hJ).2.2
  refine ⟨c,⟨h.inside,h.line,?_⟩,h.between (lo_mem he) (hi_mem he) (by omega) (by omega),
    h.between (lo_mem he) (hi_mem he) (by omega) (by omega)⟩
  intro I hiA
  rw [(h.line hiA).interval]
  exact mem_Icc.mpr ⟨(bounds I hiA).1,(bounds I hiA).2.1⟩

/-- The three covered cells of length one or two must all be reserved.
Moving an extremal pivot inwards ensures the three cells exist. -/
theorem cells (h : Atlas n A p) (ne : A.Nonempty) (large : ∀ I ∈ A, 3 ≤ I.card) :
    A.card + (Holes.holes A).card ≤ m0 (region A).card := by
  obtain ⟨c,hc,hl,hr⟩ := interior h ne large
  obtain ⟨I,hiA,hi⟩ := mem_region.mp hl
  obtain ⟨J,hjA,hj⟩ := mem_region.mp hr
  have small {x y : ℤ} {X : Block} (hX : X ∈ A) (hx : x ∈ X) (hy : y ∈ X)
      (hxc : x ≤ c) (hcy : c ≤ y) (hxy : y ≤ x+1) : (x,y) ∈ absent A c := by
    refine (absent_iff hc).mpr ⟨marked_iff.mpr ⟨mem_product.mpr ⟨?_,?_⟩,X,hX,hx,hy⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_region.mpr ⟨X,hX,hx⟩,hxc⟩
    · exact mem_filter.mpr ⟨mem_region.mpr ⟨X,hX,hy⟩,hcy⟩
    intro hab
    have ht := large (Icc x y) hab
    rw [Int.card_Icc] at ht
    omega
  have hs : ({(c-1,c),(c,c),(c,c+1)} : Pool) ⊆ absent A c := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact small hiA hi (hc.centre hiA) (by omega) le_rfl (by omega)
    · exact small hiA (hc.centre hiA) (hc.centre hiA) le_rfl le_rfl (by omega)
    exact small hjA (hc.centre hjA) hj le_rfl (by omega) le_rfl
  have h3 := card_le_card hs
  rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega),
    card_pair (by simp only [Ne,Prod.mk.injEq]; omega)] at h3
  have v := pieces_size (region A) c
  rw [pieces,card_product] at v
  change 4*(leftArm A c * rightArm A c) ≤ _ at v
  rw [← rectangle hc] at v
  unfold m0
  omega

private theorem sort_three (ht : T.card = 3) :
    ∃ x z y : ℤ, x < z ∧ z < y ∧ T = {x,z,y} := by
  have hx := lo_mem (show T.Nonempty from card_pos.mp (by omega))
  have h2 : (T.erase (lo T)).card = 2 := by rw [card_erase_of_mem hx,ht]
  obtain ⟨z,y,ne,hzy⟩ := card_eq_two.mp h2
  have hz := mem_erase.mp (show z ∈ T.erase (lo T) by rw [hzy]; simp)
  have hy := mem_erase.mp (show y ∈ T.erase (lo T) by rw [hzy]; simp)
  have ez := lo_le hz.2
  have ey := lo_le hy.2
  have eq : T = {lo T,z,y} := by rw [← hzy,insert_erase hx]
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨lo T,z,y,by omega,h,eq⟩
  exact ⟨lo T,y,z,by omega,h,eq.trans (by rw [Finset.pair_comm z y])⟩

private def shortCode (q : Pair × ℕ) : Block := {q.1.1, q.1.1 + q.2 + 1, q.1.2}
private def longCode (s : ℕ) (S : Block) := insert (lo S - s) (S.erase (lo S))

/-- Each uncovered triple x < z < y with z-x ≤ s can use its hole (x,y)
and one of s labels. Otherwise shifting x to x+s gives a triple in a
shorter interval. Both encodings admit a left inverse on their domains. -/
theorem inside_missing (h : Atlas n A p) (he : (region A).Nonempty) (s : ℕ) :
    (missing A (region A)).card ≤
      s * (Holes.holes A).card + ((region A).card - s).choose 3 := by
  let R := Icc (lo (region A) + s) (hi (region A))
  have sizeR : R.card = (region A).card - s := by
    unfold R
    rw [Int.card_Icc,(arms h he).2.2]
    omega
  let L := Holes.holes A ×ˢ range s
  let H := powersetCard 3 R
  have sub : missing A (region A) ⊆ L.image shortCode ∪ H.image (longCode s) := by
    intro T ht
    obtain ⟨ht,hout⟩ := mem_filter.mp ht
    obtain ⟨hst,h3⟩ := mem_powersetCard.mp ht
    obtain ⟨x,z,y,hxz,hzy,rfl⟩ := sort_three h3
    have hx := hst (show x ∈ ({x,z,y} : Block) by simp)
    have hy := hst (show y ∈ ({x,z,y} : Block) by simp)
    by_cases gap : z ≤ x + s
    · have hole : (x,y) ∈ Holes.holes A := by
        refine Holes.mem_holes.mpr ⟨hx,hy,(hxz.trans hzy).le,?_⟩
        intro I hI hxi hyi
        have hzi := segment (h.line hI) hxi hyi hxz.le hzy.le
        apply hout I hI
        intro b hb
        simp only [mem_insert,mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> assumption
      refine mem_union.mpr (.inl (mem_image.mpr ⟨((x,y),(z-x-1).toNat),
        mem_product.mpr ⟨hole,mem_range.mpr (by omega)⟩,?_⟩))
      change ({x,x + ((z-x-1).toNat : ℤ) + 1,y} : Block) = _
      rw [show x + ((z-x-1).toNat : ℤ) + 1 = z by omega]
    let S : Block := {x+s,z,y}
    have hne : x + (s:ℤ) ∉ ({z,y} : Block) := by
      simp only [mem_insert,mem_singleton]
      omega
    have hs : S ∈ H := by
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro b hb
        have h1 := lo_le hx
        have h2 := le_hi hy
        simp only [S,mem_insert,mem_singleton] at hb
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      rw [show S = insert (x + (s:ℤ)) ({z,y} : Block) by rfl,
        card_insert_of_notMem hne,card_pair hzy.ne]
    have hlo : lo S = x+s := by
      have ha : x+(s:ℤ) ∈ S := mem_insert_self _ _
      have hu := lo_le ha
      have hb := lo_mem (show S.Nonempty from ⟨_,ha⟩)
      change lo S ∈ ({x+(s:ℤ),z,y} : Block) at hb
      simp only [mem_insert,mem_singleton] at hb
      omega
    refine mem_union.mpr (.inr (mem_image.mpr ⟨S,hs,?_⟩))
    rw [longCode,hlo,add_sub_cancel_right]
    unfold S
    rw [erase_insert hne]
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  simpa only [L,H,card_product,card_range,card_powersetCard,sizeR,
    Nat.mul_comm (Holes.holes A).card s] using bound

/-- First line of (lg:tariff-formula) for an arbitrary nonempty atlas of
intervals of length at least three. The deficit is moved to the left. -/
theorem tariff (h : Atlas n A p) (ne : A.Nonempty) (large : ∀ I ∈ A, 3 ≤ I.card)
    (s : ℕ) :
    (missing A (board n)).card + (region A).card.choose 3 + s*A.card ≤
      n.choose 3 + s*m0 (region A).card + ((region A).card-s).choose 3 := by
  obtain ⟨I,hI⟩ := ne
  have he : (region A).Nonempty := ⟨p,mem_region.mpr ⟨I,hI,h.centre hI⟩⟩
  have inside := inside_missing h he s
  have budget := Nat.mul_le_mul_left s (cells h ⟨I,hI⟩ large)
  rw [Nat.mul_add] at budget
  have hs : powersetCard 3 (region A) ⊆ powersetCard 3 (board n) := by
    intro T ht
    obtain ⟨ht,h3⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨ht.trans h.sub,h3⟩
  have count : (missing A (board n)).card ≤ (missing A (region A)).card +
      (powersetCard 3 (board n) \ powersetCard 3 (region A)).card := by
    apply count_union
    intro T ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    by_cases hm : T ∈ powersetCard 3 (region A)
    · exact .inl (mem_filter.mpr ⟨hm,hn⟩)
    exact .inr (mem_sdiff.mpr ⟨ht,hm⟩)
  have total := card_sdiff_add_card_eq_card hs
  rw [card_powersetCard,card_powersetCard,card_board] at total
  omega

/-- The floor in m₀ changes by at most (w+2)/2. -/
private theorem rise (w : ℕ) : 2*m0 (w+1) ≤ 2*m0 w + (w+2) := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k : ℕ, w = 2*k ∨ w = 2*k+1 := ⟨w/2,by omega⟩
  · unfold m0
    rw [show (2*k+1+1)^2 = 4*(k*k+2*k+1) by ring,
      show (2*k+1)^2 = 4*(k*k+k)+1 by ring]
    omega
  unfold m0
  rw [show (2*k+1+1+1)^2 = 4*(k*k+3*k+2)+1 by ring,
    show (2*k+1+1)^2 = 4*(k*k+2*k+1) by ring]
  omega

private theorem step (h : s+3 ≤ w) :
    s*m0 (w+1) + (w-s).choose 2 ≤ s*m0 w + w.choose 2 := by
  generalize hu : w-s = u
  have he : w = u+s := by omega
  have hlo : 3 ≤ u := by omega
  subst w
  have small := pairs_card (board u)
  have big := pairs_card (board (u+s))
  rw [card_pairs,card_board] at small big
  nlinarith only [small,big,Nat.mul_le_mul_left s (rise (u+s)),
    Nat.mul_le_mul_left s hlo]

/-- At fixed s, the bound on uncovered triples is nonincreasing once
the width reaches s+3. This additive form avoids truncated differences. -/
theorem monotone_width (h : s+3 ≤ w) :
    s*m0 w + (w-s).choose 3 + (s+3).choose 3 ≤
      s*m0 (s+3) + 1 + w.choose 3 := by
  induction w, h using Nat.le_induction with
  | base =>
    rw [show s+3-s = 3 by omega, Nat.choose_self]
  | succ w hw ih =>
    have hs := step hw
    rw [show w+1-s = w-s+1 by omega,
      show (w-s+1).choose 3 = (w-s).choose 2 + (w-s).choose 3 from
        Nat.choose_succ_succ (w-s) 2,
      show (w+1).choose 3 = w.choose 2 + w.choose 3 from Nat.choose_succ_succ w 2]
    omega

theorem least_width (ha : 2 ≤ a) : 4 ≤ w0 a ∧ a ≤ m0 (w0 a) ∧
    ∀ w, a ≤ m0 w → w0 a ≤ w := by
  have hu : 4*a+11 < (w0 a+1)*(w0 a+1) := Nat.lt_succ_sqrt _
  have hl : w0 a * w0 a ≤ 4*a+11 := Nat.sqrt_le _
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have t := Nat.mul_le_mul (show w0 a + 1 ≤ 4 by omega) (show w0 a + 1 ≤ 4 by omega)
    omega
  · unfold m0
    rw [pow_two]
    omega
  intro w hw
  by_contra! h
  have t := Nat.mul_le_mul (show w+1 ≤ w0 a by omega) (show w+1 ≤ w0 a by omega)
  rw [m0,pow_two] at hw
  omega

/-- The actual width need not be known. Only a lower bound on the number
of length-at-least-three intervals is used. -/
theorem least_missing (h : Atlas n A p) (large : ∀ I ∈ A, 3 ≤ I.card)
    (ha : 2 ≤ a) (hA : a ≤ A.card) :
    (missing A (board n)).card ≤
      n.choose 3 - (w0 a).choose 3 + (w0 a-3)*(m0 (w0 a)-a) + 1 := by
  have ne : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨hl,_,least⟩ := least_width ha
  have budget := cells h ne large
  have hw := least (region A).card (by omega)
  let s := w0 a - 3
  have he : s+3 = w0 a := by unfold s; omega
  have ht := tariff h ne large s
  have hm := monotone_width (show s+3 ≤ (region A).card by omega)
  rw [he] at hm
  have hh := Nat.mul_le_mul_left s hA
  change _ ≤ _ + s*(m0 (w0 a)-a) + 1
  rw [Nat.mul_sub]
  omega

/-- All private charges lie in the uncovered set. An interval containing
one would have to be the charging member itself, which is impossible. -/
theorem private_missing (hf : Good F) (hb : Inside n F) (sub : A ⊆ F)
    (ap : ∀ I ∈ A, AP I) :
    (∑ X ∈ F, (privateSet X).card) ≤ (missing A (board n)).card := by
  have dis : Set.PairwiseDisjoint (↑F : Set Block) privateSet := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro T ht hu
    exact ne (TriplePrice.unique hf hx hy ht (mem_private.mp hu).1)
  rw [← card_biUnion dis]
  apply card_le_card
  intro T ht
  obtain ⟨X,hx,hT⟩ := mem_biUnion.mp ht
  obtain ⟨htx,h3,hn⟩ := mem_private.mp hT
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨htx.trans (hb hx),h3⟩,?_⟩
  intro I hiA hti
  have eq := TriplePrice.unique hf hx (sub hiA) hT hti
  exact hn ⟨I,by rw [eq],ap I hiA,hti⟩

/-- The larger-height ordinary-grid estimate from (lg:high), also valid
without a lower bound on the avoiding height or a designated pivot. -/
theorem high (hf : Good F) (hb : Inside n F) (ha : 2 ≤ a)
    (hA : a ≤ (ordinary F).card) :
    (∑ X ∈ F, (privateSet X).card) ≤
      n.choose 3 - (w0 a).choose 3 + (w0 a-3)*(m0 (w0 a)-a) + 1 := by
  have sub : ordinary F ⊆ F := step_sub (A := regular F) Subset.rfl 1
  have line : ∀ I ∈ ordinary F, Line I 1 :=
    fun _ hi => byStep_line (F := F) Subset.rfl hi
  obtain ⟨p,hp⟩ := atlas_of hf hb sub line
  have large : ∀ I ∈ ordinary F, 3 ≤ I.card :=
    fun _ hi => (mem_regular.mp (mem_byStep.mp hi).1).2.2
  exact (private_missing hf hb sub (fun I hi => (line I hi).ap)).trans
    (least_missing hp large ha hA)

/-- The fallback used when the available lower bound is less than two. -/
theorem fallback (hf : Good F) (hb : Inside n F) :
    (∑ X ∈ F, (privateSet X).card) ≤ n.choose 3 := by
  have h := private_missing hf hb (A := ∅) (by simp) (by simp)
  have hs : missing ∅ (board n) ⊆ powersetCard 3 (board n) := filter_subset _ _
  exact h.trans ((card_le_card hs).trans_eq (by rw [card_powersetCard,card_board]))

end
end Conjectures.Erdos272.Middle.HighTariff
