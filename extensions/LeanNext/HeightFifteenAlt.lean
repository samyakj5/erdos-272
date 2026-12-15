module

public import LeanNext.HeightFifteenThreeWire

/-!
paper/tex/large.tex, Lemma lg:denominator and Proposition lg:high.
On a row of length fifteen with a full eleven-point core residue,
an eight-term mixed progression uses all four points off that
residue. They alternate with the four core points. Their extremes
determine the progression up to the choice of orientation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenAlt
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

variable {X P Q : Block} {j : ℕ}

/-- The four core points have step twice the mixed step. -/
private theorem alternating (hp : Longest X P) (size : X.card = 15) (core : P.card = 11)
    (wire : ∀ x ∈ X, (step P : ℤ) ∣ x-lo P → x ∈ P)
    (hq : Q ∈ grids X 7 \ grids P 7) :
    ¬ (step P : ℤ) ∣ (step Q : ℤ) ∧
    Q \ P = X \ P ∧
    (lo Q ∈ P ∧ hi Q ∉ P ∨ lo Q ∉ P ∧ hi Q ∈ P) := by
  obtain ⟨ins,out⟩ := mem_sdiff.mp hq
  obtain ⟨sub,nq,ap⟩ := mem_grids.mp ins
  have room := card_le_card (union_subset hp.sub sub)
  have total := card_union_add_card_inter P Q
  have meet : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have both := (hp.ap.inter ap meet).line
  have bad : ¬ (step P : ℤ) ∣ (step Q : ℤ) := by
    intro div
    obtain ⟨z,hz⟩ := meet
    obtain ⟨zp,zq⟩ := mem_inter.mp hz
    apply out
    refine mem_grids.mpr ⟨?_,nq,ap⟩
    intro x hx
    apply wire x (sub hx)
    rw [show x-lo P = (x-z)+(z-lo P) by ring]
    exact dvd_add (dvd_trans div (ap.line.divides zq hx))
      (hp.ap.line.divides (lo_mem hp.ap.ne) zp)
  have multiple := hp.ap.line.dvd_of_subset both inter_subset_left (by omega)
  have diff : step (P ∩ Q) ≠ step Q := by
    intro eq
    rw [eq] at multiple
    exact bad (Int.natCast_dvd_natCast.mpr multiple)
  have count : (P ∩ Q).card = 4 := by
    by_contra ne
    exact diff (Twelve.step_of_dense ap.line both inter_subset_right (by omega))
  have stepEq := (GramBridge.small_multiple ap.line both inter_subset_right
    (by omega)).resolve_left diff
  have cover : P ∪ Q = X := eq_of_subset_of_card_le (union_subset hp.sub sub) (by omega)
  refine ⟨bad,?_,?_⟩
  · rw [← cover]
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  have narrow := both.width
  have wide := ap.line.width
  rw [count,stepEq] at narrow
  rw [nq] at wide
  norm_num at narrow wide
  have first := mem_inter.mp (lo_mem meet)
  have last := mem_inter.mp (hi_mem meet)
  have low := lo_le first.2
  have top := le_hi last.2
  have pos := ap.line.pos
  by_cases bot : lo Q ∈ P
  · left
    refine ⟨bot,?_⟩
    intro high
    have := lo_le (mem_inter.mpr ⟨bot,lo_mem ap.ne⟩)
    have := le_hi (mem_inter.mpr ⟨high,hi_mem ap.ne⟩)
    omega
  right
  refine ⟨bot,?_⟩
  have lt : lo Q < lo (P ∩ Q) := lt_of_le_of_ne low (fun eq => bot (eq.symm ▸ first.1))
  have := ap.line.sep (lo_mem ap.ne) first.2 lt
  have eq : hi Q = hi (P ∩ Q) := by omega
  rw [eq]
  exact last.1

private def endpoints (T Q : Block) (i : ℕ) : Prop :=
  (i = 0 ∧ lo T = lo Q + (step Q : ℤ) ∧ hi T = hi Q) ∨
  (i = 1 ∧ lo T = lo Q ∧ hi T = hi Q - (step Q : ℤ))

private theorem place (hp : Longest X P) (size : X.card = 15) (core : P.card = 11)
    (wire : ∀ x ∈ X, (step P : ℤ) ∣ x-lo P → x ∈ P)
    (hq : Q ∈ grids X 7 \ grids P 7) :
    ∃ i ∈ range 2, endpoints (X \ P) Q i := by
  obtain ⟨bad,same,side⟩ := alternating hp size core wire hq
  obtain ⟨_,nq,ap⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  have l := lo_mem ap.ne
  have u := hi_mem ap.ne
  have lt := card_ge_two.mp (show 2 ≤ Q.card by omega)
  rw [← same]
  rcases side with ⟨bot,top⟩|⟨bot,top⟩
  · have rt : hi Q ∈ Q \ P := mem_sdiff.mpr ⟨u,top⟩
    have lf : lo Q + (step Q : ℤ) ∈ Q \ P := by
      refine mem_sdiff.mpr ⟨ap.line.next l u lt,?_⟩
      intro hit
      exact bad (by simpa using hp.ap.line.divides bot hit)
    have ne : (Q \ P).Nonempty := ⟨_,lf⟩
    obtain ⟨hl,miss⟩ := mem_sdiff.mp (lo_mem ne)
    have unequal : lo Q ≠ lo (Q \ P) := fun h => miss (h ▸ bot)
    have gap := ap.line.sep l hl (lt_of_le_of_ne (lo_le hl) unequal)
    have bound := lo_le lf
    exact ⟨0,by decide,.inl ⟨rfl,by omega,
      le_antisymm (le_hi (mem_sdiff.mp (hi_mem ne)).1) (le_hi rt)⟩⟩
  have lf : lo Q ∈ Q \ P := mem_sdiff.mpr ⟨l,bot⟩
  have rt : hi Q - (step Q : ℤ) ∈ Q \ P := by
    refine mem_sdiff.mpr ⟨ap.line.prev l u lt,?_⟩
    intro hit
    exact bad (by simpa using hp.ap.line.divides hit top)
  have ne : (Q \ P).Nonempty := ⟨_,lf⟩
  obtain ⟨hr,miss⟩ := mem_sdiff.mp (hi_mem ne)
  have unequal : hi (Q \ P) ≠ hi Q := fun h => miss (h.symm ▸ top)
  have gap := ap.line.sep hr u (lt_of_le_of_ne (le_hi hr) unequal)
  have bound := le_hi rt
  exact ⟨1,by decide,.inr ⟨rfl,
    le_antisymm (lo_le lf) (lo_le (mem_sdiff.mp (lo_mem ne)).1),by omega⟩⟩

theorem eight (hp : Longest X P) (size : X.card = 15) (core : P.card = 11)
    (wire : ∀ x ∈ X, (step P : ℤ) ∣ x-lo P → x ∈ P) :
    (grids X 7 \ grids P 7).card ≤ 2 := by
  rw [← card_range 2]
  apply count_cert (endpoints (X \ P)) (fun _ hq => place hp size core wire hq)
  intro Q hq R hr i _ eq er
  obtain ⟨_,nq,aq⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  obtain ⟨_,nr,ar⟩ := mem_grids.mp (mem_sdiff.mp hr).1
  have wq := aq.line.width
  have wr := ar.line.width
  rw [nq] at wq
  rw [nr] at wr
  norm_num at wq wr
  unfold endpoints at eq er
  have same : step Q = step R := by omega
  have line := aq.line
  rw [same] at line
  exact line.ext ar.line (by omega) (by omega)

private def extra (j : ℕ) := if j = 7 then 2 else if j = 8 then 1 else 0

private theorem price : 152 = ∑ j ∈ Ico (7 : ℕ) 15, j.totient * (A 15 j - (A 11 j + extra j)) := by
  decide

theorem strong_bound (hp : Longest X P) (size : X.card = 15) (core : P.card = 11)
    (wire : ∀ x ∈ X, (step P : ℤ) ∣ x-lo P → x ∈ P) : 152 ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size,price]
  have sub : Ico 7 15 ⊆ Ico (2 : ℕ) 15 := fun j hj =>
    mem_Ico.mpr ⟨by have := mem_Ico.mp hj; omega,(mem_Ico.mp hj).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have mixed : (grids X j \ grids P j).card ≤ extra j := by
    unfold extra
    split
    next eq =>
      subst j
      exact eight hp size core wire
    split
    next eq =>
      subst j
      exact HeightFifteenThreeWire.tight hp wire (r := 4) (by omega) (by decide)
    have within := HeightFifteenThreeWire.long hp wire (r := 4) (j := j)
      (by omega) (by decide) (by omega)
    have empty : grids X j \ grids P j = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨Q,hq⟩
      exact (mem_sdiff.mp hq).2 (within (mem_sdiff.mp hq).1)
    rw [empty,card_empty]
  have total := card_sdiff_add_card_inter (grids X j) (grids P j)
  have base := (card_le_card (inter_subset_right : grids X j ∩ grids P j ⊆ grids P j)).trans
    (Denominator.count_le P j (by omega))
  rw [core] at base
  exact Nat.mul_le_mul_left _ (by omega)

theorem bound (hp : Longest X P) (size : X.card = 15) (core : P.card = 11)
    (wire : ∀ x ∈ X, (step P : ℤ) ∣ x-lo P → x ∈ P) : 141 ≤ (privateSet X).card :=
  le_trans (by decide : 141 ≤ 152) (strong_bound hp size core wire)

end
end Conjectures.Erdos272.Middle.HeightFifteenAlt
