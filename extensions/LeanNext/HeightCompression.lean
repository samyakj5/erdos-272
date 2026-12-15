module

public import LeanNext.IntervalCells

/-!
The endpoint matrix in (lg:separator), paper/tex/large.tex, lines 1360–1404.
Merge the two rows at the least remaining left cut. A repeated column
at the cut lies in an interval of d integers, so the merge costs at
most d cells. The shift preserves all remaining horizontal and vertical
inequalities. After all row merges, transpose and merge columns.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightCompression
open Finset
open scoped Classical
noncomputable section

variable {A : Pool} {L R U V : Block} {x : ℤ} {d : ℕ}

private def rowCut (A : Pool) (x : ℤ) (d : ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i.1 ≤ x → x < j.1 → i.2 < j.2 + (d:ℤ)

private def colCut (A : Pool) (y : ℤ) (d : ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, y ≤ i.2 → j.2 < y → j.1 < i.1 + (d:ℤ)

private def shift (x t : ℤ) := if t ≤ x then t+1 else t

private def move (x : ℤ) (i : Pair) : Pair := (shift x i.1,i.2)

private def repeated (A : Pool) (x : ℤ) :=
  A.filter fun i => i.1 = x ∧ (x+1,i.2) ∈ A

/-- Charge one lost cell in each column occurring in both boundary rows. -/
private theorem repeats (cut : rowCut A x d) : (repeated A x).card ≤ d := by
  let C := repeated A x
  change C.card ≤ d
  by_cases ne : C.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  obtain ⟨p,hp,least⟩ := exists_min_image C Prod.snd ne
  have top := (mem_filter.mp hp).2.2
  have small : C.card ≤ (Icc p.2 (p.2+d-1)).card := by
    apply count_inj Prod.snd
    · intro i hi
      obtain ⟨a,b,_⟩ := mem_filter.mp hi
      have upper : i.2 < p.2 + (d:ℤ) := cut i a (x+1,p.2) top b.le (by simp)
      exact mem_Icc.mpr ⟨least i hi,by omega⟩
    intro i hi j hj h
    exact Prod.ext ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm) h
  rw [Int.card_Icc] at small
  omega

private theorem collision {i j : Pair} (hi : i ∈ A \ repeated A x) (hj : j ∈ A)
    (eq : move x i = move x j) (lt : i.1 < j.1) : False := by
  have first : shift x i.1 = shift x j.1 := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change i.2 = j.2 at second
  have pair : i.1 = x ∧ j.1 = x+1 := by
    unfold shift at first
    split_ifs at first <;> omega
  have same : (x+1,i.2) = j := Prod.ext pair.2.symm second
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,pair.1,by rwa [same]⟩)

private theorem price (cut : rowCut A x d) :
    A.card ≤ (A.image (move x)).card + d := by
  have keep : (A \ repeated A x).card ≤ (A.image (move x)).card := by
    apply count_inj (move x)
    · intro i hi
      exact mem_image_of_mem _ (mem_sdiff.mp hi).1
    intro i hi j hj eq
    rcases lt_trichotomy i.1 j.1 with h|h|h
    · exact (collision hi (mem_sdiff.mp hj).1 eq h).elim
    · have second := congrArg Prod.snd eq
      exact Prod.ext h second
    exact (collision hj (mem_sdiff.mp hi).1 eq.symm h).elim
  have split : (A \ repeated A x).card + (repeated A x).card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  exact split.symm.le.trans (Nat.add_le_add keep (repeats cut))

private theorem afterRow {t : ℤ} (lt : x < t) (cut : rowCut A t d) :
    rowCut (A.image (move x)) t d := by
  intro i hi j hj l r
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  change shift x p.1 ≤ t at l
  change t < shift x q.1 at r
  apply cut p hp q hq
  · unfold shift at l
    split_ifs at l <;> omega
  unfold shift at r
  split_ifs at r <;> omega

private theorem afterCol {y : ℤ} (pos : 0 < d) (cut : colCut A y d) :
    colCut (A.image (move x)) y d := by
  intro i hi j hj l r
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  have h := cut p hp q hq l r
  change shift x q.1 < shift x p.1 + (d:ℤ)
  unfold shift
  split_ifs <;> omega

/-- The next untouched cut still has both of its rows present. -/
private theorem compact (k : ℕ) (steps : U.card ≤ k) (base : A ⊆ L ×ˢ R)
    (left : ∀ x ∈ U, x ∈ L ∧ x+1 ∈ L) (pos : 0 < d)
    (crossL : ∀ x ∈ U, rowCut A x d) (crossR : ∀ y ∈ V, colCut A y d) :
    ∃ (B : Pool) (D : Block), B ⊆ D ×ˢ R ∧ D.card ≤ L.card-U.card ∧
      A.card ≤ B.card+d*U.card ∧ ∀ y ∈ V, colCut B y d := by
  induction k generalizing U A L with
  | zero =>
    have z : U.card = 0 := by omega
    exact ⟨A,L,base,by rw [z,Nat.sub_zero],by rw [z,mul_zero,add_zero],crossR⟩
  | succ k ih =>
    by_cases ne : U.Nonempty
    case neg =>
      have z : U.card = 0 := by rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
      exact ⟨A,L,base,by rw [z,Nat.sub_zero],by rw [z,mul_zero,add_zero],crossR⟩
    let x := lo U
    have hx : x ∈ U := lo_mem ne
    obtain ⟨xl,xr⟩ := left x hx
    let E := (L.erase x).image (shift x)
    let C := A.image (move x)
    have inside : C ⊆ E ×ˢ R := by
      intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨pl,pr⟩ := mem_product.mp (base hp)
      refine mem_product.mpr ⟨?_,pr⟩
      by_cases h : p.1 = x
      · refine mem_image.mpr ⟨x+1,mem_erase.mpr ⟨by omega,xr⟩,?_⟩
        change shift x (x+1) = shift x p.1
        simp [shift,h]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨h,pl⟩)
    have rightOf (t : ℤ) (ht : t ∈ U.erase x) : x < t :=
      lt_of_le_of_ne (lo_le (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm
    have inE (t : ℤ) (ht : t ∈ L) (lt : x < t) : t ∈ E :=
      mem_image.mpr ⟨t,mem_erase.mpr ⟨lt.ne',ht⟩,by simp [shift,not_le.mpr lt]⟩
    have remain (t : ℤ) (ht : t ∈ U.erase x) : t ∈ E ∧ t+1 ∈ E := by
      obtain ⟨a,b⟩ := left t (mem_erase.mp ht).2
      have lt := rightOf t ht
      exact ⟨inE t a lt,inE _ b (by omega)⟩
    have nextL (t : ℤ) (ht : t ∈ U.erase x) : rowCut C t d :=
      afterRow (rightOf t ht) (crossL t (mem_erase.mp ht).2)
    have nextR (t : ℤ) (ht : t ∈ V) : colCut C t d := afterCol pos (crossR t ht)
    have uc := card_erase_of_mem hx
    obtain ⟨B,D,sub,bd,paid,hcol⟩ := ih (U := U.erase x) (by omega) inside remain nextL nextR
    have el : E.card ≤ (L.erase x).card := card_image_le
    rw [card_erase_of_mem xl] at el
    refine ⟨B,D,sub,by omega,?_,hcol⟩
    have cost : A.card ≤ C.card+d := price (crossL x hx)
    have active : 0 < U.card := card_pos.mpr ne
    have sum : d*U.card = d*(U.erase x).card+d := by
      rw [← Nat.mul_succ,show (U.erase x).card.succ = U.card by omega]
    omega

theorem bound {A : Pool} {L R U V : Block} {d : ℕ}
    (base : A ⊆ L ×ˢ R) (left : ∀ x ∈ U, x ∈ L ∧ x+1 ∈ L)
    (right : ∀ y ∈ V, y ∈ R ∧ y-1 ∈ R) (pos : 0 < d)
    (crossL : ∀ x ∈ U, ∀ i ∈ A, ∀ j ∈ A, i.1 ≤ x → x < j.1 → i.2 < j.2 + (d:ℤ))
    (crossR : ∀ y ∈ V, ∀ i ∈ A, ∀ j ∈ A, y ≤ i.2 → j.2 < y → j.1 < i.1 + (d:ℤ)) :
    A.card ≤ (L.card-U.card)*(R.card-V.card)+d*(U.card+V.card) := by
  obtain ⟨B,D,sub,bd,cost,hcol⟩ :=
    compact U.card le_rfl base left pos crossL (V := V) crossR
  let M := B.image Prod.swap
  let W := V.image (fun y => y-1)
  have mc : M.card = B.card := by
    apply card_image_of_injOn
    intro i _ j _ eq
    exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have wc : W.card = V.card := by
    apply card_image_of_injOn
    intro i _ j _ eq
    change i-1 = j-1 at eq
    omega
  have base' : M ⊆ R ×ˢ D := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr (mem_product.mp (sub hp)).symm
  have side (x : ℤ) (hx : x ∈ W) : x ∈ R ∧ x+1 ∈ R := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := right y hy
    exact ⟨b,by simpa using a⟩
  have transposed (x : ℤ) (hx : x ∈ W) : rowCut M x d := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    intro i hi j hj l r
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    change p.2 ≤ y-1 at l
    change y-1 < q.2 at r
    exact hcol y hy q hq p hp (by omega) (by omega)
  obtain ⟨N,E,within,be,fee,_⟩ := compact W.card le_rfl base' side pos transposed
    (V := ∅) (fun y hy => (notMem_empty y hy).elim)
  rw [wc] at be
  rw [mc,wc] at fee
  have cap := card_le_card within
  rw [card_product,mul_comm] at cap
  have room := cap.trans (Nat.mul_le_mul bd be)
  rw [Nat.mul_add]
  omega

end
end Conjectures.Erdos272.Middle.HeightCompression
