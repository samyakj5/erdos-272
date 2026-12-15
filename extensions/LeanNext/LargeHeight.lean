module

public import LeanNext.Twelve
public import LeanNext.HighAvoid
public import LeanNext.HighTariff

/-!
Proposition lg:high and Lemma lg:denominator in paper/tex/large.tex.
All sufficiently long progressions inside a crooked row lie in a single
longest progression. Counting the missing grids for every such length
gives a uniform lower bound for the private triples of the row.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeight
open Finset WorstPoint CoverGraph TriplePrice
open TotientTail (grids mem_grids)
open GapCount (A)
open scoped BigOperators Classical
noncomputable section

variable {X P Q W Y : Block} {F : Family} {m j n h q : ℕ} {c u : ℤ}

theorem one_step (lo : j ≤ m) (hi : m < 2*j) : A m j = m-j := by
  have pos : 0 < j := by omega
  have h₁ : 1 ≤ m/j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have h₂ : m/j < 2 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  rw [← GapCount.step_sum,show m/j = 1 by omega]
  simp

theorem included (hp : Longest X P) (hq : Q ∈ grids X j)
    (dense : 2*X.card ≤ 2*j+P.card) : Q ⊆ P := by
  obtain ⟨sub,sz,ap⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have both := card_union_add_card_inter P Q
  have large := hp.longest sub ap
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have grid := (hp.ap.inter ap ne).line
  have ep := Twelve.step_of_dense hp.ap.line grid inter_subset_left (by omega)
  have eq := Twelve.step_of_dense ap.line grid inter_subset_right (by omega)
  have same : step Q = step P := eq.symm.trans ep
  have line := ap.line
  rw [same] at line
  obtain ⟨x,hx⟩ := ne
  obtain ⟨left,right⟩ := mem_inter.mp hx
  exact hp.no_extend hp.ap.line line sub left right

theorem deficit (hp : Longest X P) (half : X.card < 2*j) (lt : j < X.card)
    (dense : 2*X.card ≤ 3*j ∨ 2*X.card ≤ 2*j+P.card) :
    min (X.card-P.card) (X.card-j) ≤ A X.card j - (grids X j).card := by
  rw [one_step lt.le half]
  by_cases ne : (grids X j).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.sub_zero]
    exact min_le_right _ _
  obtain ⟨Q,hq⟩ := ne
  obtain ⟨sub,size,ap⟩ := mem_grids.mp hq
  have large := hp.longest sub ap
  have same : grids X j ⊆ grids P j := by
    intro S hs
    exact mem_grids.mpr ⟨included hp hs (by omega),(mem_grids.mp hs).2⟩
  have slots := (card_le_card same).trans
    (Denominator.count_le P j (show 0 < j by omega))
  have room := card_le_card hp.sub
  rw [one_step (by omega : j ≤ P.card) (by omega)] at slots
  omega

def single (m : ℕ) :=
  ∑ j ∈ Ico ((m+2)/2) m, j.totient

def multiple (m : ℕ) :=
  ∑ j ∈ Ico ((2*m+2)/3) m, j.totient * min 2 (m-j)

def tariff (m : ℕ) := min (single m) (multiple m)

theorem private_price (bad : ¬ AP X) (size : 4 ≤ X.card) :
    tariff X.card ≤ (privateSet X).card := by
  obtain ⟨P,hp⟩ := exists_longest (card_pos.mp (by omega : 0 < X.card))
  have gap : P.card < X.card := by
    by_contra! h
    exact bad ((eq_of_subset_of_card_le hp.sub h) ▸ hp.ap)
  let debit := fun j : ℕ => j.totient * (A X.card j - (grids X j).card)
  rw [Denominator.private_eq,tariff]
  by_cases one : X.card = P.card+1
  · have sub : Ico ((X.card+2)/2) X.card ⊆ Ico 2 X.card := by
      intro i hi
      obtain ⟨l,h⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨by omega,h⟩
    refine (min_le_left _ _).trans (le_trans ?_
      (sum_le_sum_of_subset (f := debit) sub))
    unfold single
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,top⟩ := mem_Ico.mp hi
    have d := deficit hp (by omega : X.card < 2*i) top (.inr (by omega))
    unfold debit
    exact (Nat.mul_one i.totient).symm.le.trans (Nat.mul_le_mul_left _ (by omega))
  have sub : Ico ((2*X.card+2)/3) X.card ⊆ Ico 2 X.card := by
    intro i hi
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨by omega,h⟩
  refine (min_le_right _ _).trans (le_trans ?_
    (sum_le_sum_of_subset (f := debit) sub))
  unfold multiple
  apply sum_le_sum
  intro i hi
  obtain ⟨lo,top⟩ := mem_Ico.mp hi
  have d := deficit hp (by omega : X.card < 2*i) top (.inl (by omega))
  unfold debit
  exact Nat.mul_le_mul_left _ (by omega)

def Rate (h q : ℕ) : Prop := ∀ m, h ≤ m → m ≤ 299 → q ≤ tariff m

theorem avoid_sum (w : Witness F n c W) (hu : n ≤ 299)
    (hm : 4 ≤ W.card) (paid : Rate W.card q) :
    q*(avoidRows F c).card ≤ ∑ X ∈ avoidRows F c, (privateSet X).card := by
  have one (X : Block) (hx : X ∈ avoidRows F c) : q ≤ (privateSet X).card := by
    obtain ⟨crook,off⟩ := mem_avoids.mp hx
    obtain ⟨inside,bad⟩ := mem_crooked.mp crook
    have high := card_le_card (w.inside inside)
    rw [card_board] at high
    have lo := w.lower X (mem_avoids.mpr ⟨inside,off⟩)
    exact (paid X.card lo (high.trans hu)).trans (private_price bad (hm.trans lo))
  have total := sum_le_sum one
  rwa [sum_const,smul_eq_mul,mul_comm] at total

theorem first (w : Witness F n c W) (hu : n ≤ 299)
    (hm : 4 ≤ W.card) (paid : Rate W.card q) :
    q*(avoidRows F c).card ≤ (n-1).choose 3 := by
  let U := avoidRows F c
  have sub : U ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  have dis : Set.PairwiseDisjoint (↑U : Set Block) privateSet := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro T ht hy'
    exact ne (TriplePrice.unique w.good (sub hx) (sub hy) ht (mem_private.mp hy').1)
  have blocked : U.biUnion privateSet ⊆ powersetCard 3 ((board n).erase c) := by
    intro T ht
    obtain ⟨X,hx,htX⟩ := mem_biUnion.mp ht
    obtain ⟨inner,three,_⟩ := mem_private.mp htX
    refine mem_powersetCard.mpr ⟨?_,three⟩
    intro z hz
    have hit := inner hz
    exact mem_erase.mpr ⟨fun eq => (mem_avoids.mp hx).2 (eq ▸ hit),w.inside (sub hx) hit⟩
  have bound := card_le_card blocked
  rw [card_biUnion dis,card_powersetCard,card_erase_of_mem w.point,card_board] at bound
  exact (avoid_sum w hu hm paid).trans bound

theorem refine_price (w : Witness F n c W) (hu : n ≤ 299)
    (hm : 4 ≤ W.card) (paid : Rate W.card q)
    {a : ℕ} (ha : 2 ≤ a) (low : a ≤ (ordinary F).card) :
    q*(avoidRows F c).card ≤
       n.choose 3 - (HighTariff.w0 a).choose 3 +
        (HighTariff.w0 a-3)*(HighTariff.m0 (HighTariff.w0 a)-a) + 1 := by
  have sub : avoidRows F c ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  exact (avoid_sum w hu hm paid).trans
    ((sum_le_sum_of_subset sub).trans (HighTariff.high w.good w.inside ha low))

end
end Conjectures.Erdos272.Middle.LargeHeight
