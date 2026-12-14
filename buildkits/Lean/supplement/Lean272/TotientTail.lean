module

public import Conjectures.Erdos272.TriplePrice
public import Conjectures.Erdos272.Spine
public import Mathlib.Data.Nat.Totient

/-! The least progression of an unordered triple, and the denominator
identity in large.tex. We count the actual privateSet of the kernel. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TotientTail
open Finset TriplePrice
open scoped BigOperators Classical
noncomputable section

variable {X P Q T : Block} {i j k : ℕ}

def grids (X : Block) (j : ℕ) : Family :=
  (powersetCard (j+1) X).filter AP

theorem mem_grids : P ∈ grids X j ↔ P ⊆ X ∧ P.card = j+1 ∧ AP P := by
  simp only [grids, mem_filter, mem_powersetCard, and_assoc]

def indices (j : ℕ) := (range j).filter j.Coprime

def middle (P : Block) (i : ℕ) : ℤ := lo P + ((step P * i : ℕ) : ℤ)

def encode (P : Block) (i : ℕ) : Block := {lo P, middle P i, hi P}

def codes (P : Block) (j : ℕ) : Family := (indices j).image (encode P)

private theorem width (hp : AP P) (hc : P.card = j+1) :
    hi P - lo P = ((step P * j : ℕ) : ℤ) := by
  rw [hp.line.width, hc]
  push_cast
  ring

private theorem middle_spec (hp : AP P) (hc : P.card = j+1)
    (hj : 2 ≤ j) (hi' : i ∈ indices j) :
    lo P < middle P i ∧ middle P i < hi P ∧ middle P i ∈ P := by
  obtain ⟨hir, hco⟩ := mem_filter.mp hi'
  have hpos : 0 < i := by
    by_contra! hn
    rw [show i = 0 by omega, Nat.coprime_zero_right] at hco
    omega
  have hw := width hp hc
  have h1 := Nat.mul_pos hp.line.pos hpos
  have h2 := Nat.mul_lt_mul_of_pos_left (mem_range.mp hir) hp.line.pos
  unfold middle
  refine ⟨by omega, by omega, hp.line.fills (lo_mem hp.ne) (hi_mem hp.ne)
    (by omega) (by omega) ?_⟩
  rw [add_sub_cancel_left]
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)

/-- Once the progression and its two ends are fixed, a coprime
middle index is recovered from the three-element set itself. -/
theorem codes_card (hp : AP P) (hc : P.card = j+1) (hj : 2 ≤ j) :
    (codes P j).card = j.totient := by
  change ((indices j).image (encode P)).card = (indices j).card
  apply card_image_iff.mpr
  intro i hi' k _ he
  obtain ⟨ha, hb, _⟩ := middle_spec hp hc hj hi'
  have hm : middle P i ∈ encode P k := by
    rw [← he]
    simp [encode]
  simp only [encode, mem_insert, mem_singleton] at hm
  have heq : middle P i = middle P k :=
    (hm.resolve_left ha.ne').resolve_right hb.ne
  exact Nat.mul_left_cancel hp.line.pos (Int.ofNat_inj.mp (add_left_cancel heq))

private theorem code_spec (hp : AP P) (hc : P.card = j+1)
    (hj : 2 ≤ j) (ht : T ∈ codes P j) : T ⊆ P ∧ T.card = 3 := by
  obtain ⟨i, hi', rfl⟩ := mem_image.mp ht
  obtain ⟨ha, hb, hm⟩ := middle_spec hp hc hj hi'
  refine ⟨insert_subset (lo_mem hp.ne)
    (insert_subset hm (singleton_subset_iff.mpr (hi_mem hp.ne))), ?_⟩
  simp [encode, ha.ne, hb.ne, (ha.trans hb).ne]

/-- The gcd of the two displacements equals the grid step. Hence
every progression containing the triple contains the entire grid. -/
theorem least (hp : AP P) (hc : P.card = j+1)
    (ht : T ∈ codes P j) (hq : AP Q) (hs : T ⊆ Q) : P ⊆ Q := by
  obtain ⟨i, hi', rfl⟩ := mem_image.mp ht
  have hco := (mem_filter.mp hi').2
  have hx : lo P ∈ Q := hs (by simp [encode])
  have hy : middle P i ∈ Q := hs (by simp [encode])
  have hz : hi P ∈ Q := hs (by simp [encode])
  have h1 := hq.line.divides hx hz
  have h2 := hq.line.divides hx hy
  rw [width hp hc] at h1
  rw [middle, add_sub_cancel_left] at h2
  have hd := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp h1) (Int.natCast_dvd_natCast.mp h2)
  rw [Nat.gcd_mul_left, hco.gcd_eq_one, mul_one] at hd
  intro w hw
  exact hq.line.fills hx hz (lo_le hw) (le_hi hw)
    (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (hp.line.divides (lo_mem hp.ne) hw))

private theorem sorted_three (ht : T.card = 3) :
    ∃ a b c : ℤ, a < b ∧ b < c ∧ T = {a,b,c} := by
  have hn : T.Nonempty := card_pos.mp (by omega)
  have hl := lo_mem hn
  have hr := hi_mem hn
  have he : lo T < hi T := card_ge_two.mp (by omega)
  have hm : ∃ b ∈ T, b ≠ lo T ∧ b ≠ hi T := by
    by_contra! hh
    have hs : T ⊆ {lo T,hi T} := by
      intro w hw
      by_cases h : w = lo T
      · simp [h]
      · simp [hh w hw h]
    have hc := card_le_card hs
    simp [ht, he.ne] at hc
  obtain ⟨b, hb, h1, h2⟩ := hm
  refine ⟨lo T, b, hi T, lt_of_le_of_ne (lo_le hb) h1.symm,
    lt_of_le_of_ne (le_hi hb) h2, ?_⟩
  symm
  apply eq_of_subset_of_card_le (insert_subset hl (insert_subset hb (singleton_subset_iff.mpr hr)))
  simp [ht, h1.symm, he.ne, h2]

/-- Recover the grid from the triple. Dividing the endpoint and middle
displacements by their gcd gives the number of gaps and primitive index. -/
theorem recover (ht : T.card = 3) (htq : T ⊆ Q) (hq : AP Q) :
    ∃ j : ℕ, 2 ≤ j ∧ ∃ P ∈ grids Q j, T ∈ codes P j := by
  obtain ⟨a,b,c,hab,hbc,rfl⟩ := sorted_three ht
  let U := (c-a).toNat
  let V := (b-a).toNat
  let d := Nat.gcd U V
  let i := V / d
  let j := U / d
  have hu : (U : ℤ) = c-a := Int.toNat_of_nonneg (by omega)
  have hv : (V : ℤ) = b-a := Int.toNat_of_nonneg (by omega)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left V (by omega)
  have hdj : d*j = U := Nat.mul_div_cancel' (Nat.gcd_dvd_left U V)
  have hdi : d*i = V := Nat.mul_div_cancel' (Nat.gcd_dvd_right U V)
  have hi' : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_left d h
    omega
  have hj : 2 ≤ j := by
    have hi0 : i ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdi
      omega
    exact Nat.le_trans (Nat.succ_le_succ (Nat.pos_of_ne_zero hi0)) hi'
  have hco : j.Coprime i := Nat.coprime_div_gcd_div_gcd hd
  have ha : a ∈ Q := htq (by simp)
  have hb : b ∈ Q := htq (by simp)
  have hc : c ∈ Q := htq (by simp)
  have hdq : step Q ∣ d := by
    apply Nat.dvd_gcd
    · apply Int.natCast_dvd_natCast.mp
      rw [hu]
      exact hq.line.divides ha hc
    · apply Int.natCast_dvd_natCast.mp
      rw [hv]
      exact hq.line.divides ha hb
  let P := seqAP a d (j+1)
  have hp : Line P d := seqAP_line a hd (Nat.succ_pos j)
  have hcard : P.card = j+1 := seqAP_card a hd
  have hpa : a ∈ P := mem_seqAP.mpr ⟨0, by omega, by simp⟩
  have hpc : c ∈ P := by
    refine mem_seqAP.mpr ⟨j, by omega, ?_⟩
    rw [mul_comm, ← Nat.cast_mul, hdj, hu]
    omega
  have hbnd {w : ℤ} (hw : w ∈ P) : a ≤ w ∧ w ≤ c := by
    obtain ⟨r,hr,rfl⟩ := mem_seqAP.mp hw
    have hle := Nat.mul_le_mul_left d (show r ≤ j by omega)
    rw [mul_comm, ← Nat.cast_mul]
    omega
  have hpq : P ⊆ Q := by
    intro w hw
    exact hq.line.fills ha hc (hbnd hw).1 (hbnd hw).2
      (dvd_trans (Int.natCast_dvd_natCast.mpr hdq) (hp.divides hpa hw))
  refine ⟨j,hj,P,mem_grids.mpr ⟨hpq,hcard,hp.ap⟩,mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_range.mpr hi',hco⟩,?_⟩⟩
  have hlo : lo P = a := le_antisymm (lo_le hpa) (hbnd (lo_mem hp.ne)).1
  have hhi : hi P = c := le_antisymm (hbnd (hi_mem hp.ne)).2 (le_hi hpc)
  have he : middle P i = b := by
    rw [middle, hlo, hp.step_eq (by omega), hdi, hv]
    omega
  rw [encode, hlo, he, hhi]

def layer (X : Block) (j : ℕ) : Family :=
  (grids X j).biUnion (fun P => codes P j)

def spanned (X : Block) : Family :=
  (powersetCard 3 X).filter fun T => ∃ P ⊆ X, AP P ∧ T ⊆ P

theorem unique_grid (hp : P ∈ grids X j) (hq : Q ∈ grids X k)
    (ht : T ∈ codes P j) (hu : T ∈ codes Q k) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    P = Q := by
  obtain ⟨_,hpc,hpa⟩ := mem_grids.mp hp
  obtain ⟨_,hqc,hqa⟩ := mem_grids.mp hq
  exact Subset.antisymm (least hpa hpc ht hqa (code_spec hqa hqc hk hu).1)
    (least hqa hqc hu hpa (code_spec hpa hpc hj ht).1)

theorem layer_card (X : Block) (hj : 2 ≤ j) :
    (layer X j).card = j.totient * (grids X j).card := by
  have hdis : Set.PairwiseDisjoint (↑(grids X j) : Set Block) (fun P => codes P j) := by
    intro P hp Q hq hne
    exact disjoint_left.mpr fun _ ht hu => hne (unique_grid hp hq ht hu hj hj)
  rw [layer, card_biUnion hdis, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro P hp
  obtain ⟨_,hpc,hpa⟩ := mem_grids.mp hp
  exact codes_card hpa hpc hj

theorem spanned_eq (X : Block) :
    spanned X = (Ico 2 X.card).biUnion (layer X) := by
  ext T
  constructor
  · intro ht
    obtain ⟨htx,Q,hqx,hq,htq⟩ := mem_filter.mp ht
    obtain ⟨j,hj,P,hp,hu⟩ := recover (mem_powersetCard.mp htx).2 htq hq
    obtain ⟨hpq,hpc,hpa⟩ := mem_grids.mp hp
    have hpx := hpq.trans hqx
    have := card_le_card hpx
    exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hj,by omega⟩,
      mem_biUnion.mpr ⟨P,mem_grids.mpr ⟨hpx,hpc,hpa⟩,hu⟩⟩
  intro ht
  obtain ⟨j,hj,hu⟩ := mem_biUnion.mp ht
  obtain ⟨P,hp,hc⟩ := mem_biUnion.mp hu
  obtain ⟨hpx,hpc,hpa⟩ := mem_grids.mp hp
  obtain ⟨htp,htc⟩ := code_spec hpa hpc (mem_Ico.mp hj).1 hc
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨htp.trans hpx,htc⟩,P,hpx,hpa,htp⟩

/-- The spanned triples are partitioned by the length of their least grid. -/
theorem spanned_card (X : Block) :
    (spanned X).card = ∑ j ∈ Ico 2 X.card, j.totient * (grids X j).card := by
  have hdis : Set.PairwiseDisjoint (↑(Ico 2 X.card) : Set ℕ) (layer X) := by
    intro j hj k hk hne
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨P,hp,hc⟩ := mem_biUnion.mp ht
    obtain ⟨Q,hq,hd⟩ := mem_biUnion.mp hu
    have he := unique_grid hp hq hc hd (mem_Ico.mp hj).1 (mem_Ico.mp hk).1
    have hpc := (mem_grids.mp hp).2.1
    have hqc := (mem_grids.mp hq).2.1
    rw [he] at hpc
    exact hne (by omega)
  rw [spanned_eq, card_biUnion hdis]
  exact sum_congr rfl fun _ hj => layer_card X (mem_Ico.mp hj).1

/-- Exact counting identity for every finite block of integers. -/
theorem private_count (X : Block) :
    (privateSet X).card + (∑ j ∈ Ico 2 X.card, j.totient * (grids X j).card) =
      X.card.choose 3 := by
  rw [← spanned_card, Nat.add_comm, spanned, privateSet, card_filter_add_card_filter_not,
    card_powersetCard]

theorem board_sum (m : ℕ) :
    (∑ j ∈ Ico 2 m, j.totient * (grids (board m) j).card) = m.choose 3 := by
  have hempty : privateSet (board m) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    obtain ⟨hs,hc,hn⟩ := mem_private.mp ht
    have := card_le_card hs
    rw [card_board] at this
    exact hn ⟨board m,Subset.rfl,(ap_Icc (a := 1) (b := (m : ℤ)) (by omega)).ap,hs⟩
  have h := private_count (board m)
  rw [hempty, card_empty, zero_add, card_board] at h
  exact h

/-- Transfer a pointwise progression count comparison against the interval
to the totient-weighted deficit formula. -/
theorem deficit (X : Block) (A : ℕ → ℕ)
    (hboard : ∀ j ∈ Ico 2 X.card, (grids (board X.card) j).card = A j)
    (hbound : ∀ j ∈ Ico 2 X.card, (grids X j).card ≤ A j) :
    (privateSet X).card =
      ∑ j ∈ Ico 2 X.card, j.totient * (A j - (grids X j).card) := by
  suffices (privateSet X).card + (∑ j ∈ Ico 2 X.card, j.totient * (grids X j).card) =
      (∑ j ∈ Ico 2 X.card, j.totient * (A j - (grids X j).card)) +
        (∑ j ∈ Ico 2 X.card, j.totient * (grids X j).card) from Nat.add_right_cancel this
  rw [private_count, ← board_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [hboard j hj, ← Nat.mul_add, Nat.sub_add_cancel (hbound j hj)]

/-- Explicit lower bound from the longest progression. The only count
inputs are the upper bound by balanced blocks and equality on [m]. -/
theorem denominator (hl : Longest X P) (hp : 2 ≤ P.card)
    (hboard : ∀ j ∈ Ico 2 X.card, (grids (board X.card) j).card =
      j * (X.card / j).choose 2 + X.card % j * (X.card / j))
    (hbound : ∀ j ∈ Ico 2 X.card, (grids X j).card ≤
      j * (X.card / j).choose 2 + X.card % j * (X.card / j)) :
    (∑ j ∈ Ico P.card X.card, j.totient *
      (j * (X.card / j).choose 2 + X.card % j * (X.card / j))) ≤ (privateSet X).card := by
  let A (j : ℕ) := j * (X.card / j).choose 2 + X.card % j * (X.card / j)
  have hsub : Ico P.card X.card ⊆ Ico 2 X.card := by
    intro j hj
    exact mem_Ico.mpr ⟨hp.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩
  rw [deficit X A hboard hbound]
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro j hj
  have hnone : grids X j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hq
    obtain ⟨hqx,hqc,hqa⟩ := mem_grids.mp hq
    have := hl.longest hqx hqa
    have := (mem_Ico.mp hj).1
    omega
  rw [hnone, card_empty, Nat.sub_zero]

end
end Conjectures.Erdos272.Middle.TotientTail
