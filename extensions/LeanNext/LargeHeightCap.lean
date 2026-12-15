module

public import LeanNext.LargeHeightRate
public import LeanNext.ADFinal
public import LeanNext.LargeLabel
public import LeanNext.LargeLabels

/-!
Proposition lg:high in paper/tex/large.tex. Use the lower charge on
the near integral labels only. The position count pays for these
exceptions. All private triples of the avoiders omit the root, and
all avoid the regular intervals even after restricting to one side.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightCap
open Finset TriplePrice WorstPoint CoverGraph LargeHeightRate
open UnequalHigh (pairCount pair_eq)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h m a b i : ℕ} {W Y X : Block} {c u : ℤ}

def nearCount (n h : ℕ) :=
  2 * ADFinal.total (fun d => (n-1)/d + 1 - h) ((n-1)/h)

def correction (n h : ℕ) := nearCount n h * (high h - low h)

theorem local_estimate (bad : ¬ AP X) (size : 30 ≤ h)
    (lo : h ≤ X.card) (top : X.card ≤ 299) :
    high h ≤ (privateSet X).card +
      (if LargeClose.Near h X then high h - low h else 0) := by
  obtain ⟨P,hp⟩ := exists_longest (card_pos.mp (by omega : 0 < X.card))
  have gap : P.card < X.card := by
    by_contra! h
    exact bad ((eq_of_subset_of_card_le hp.sub h) ▸ hp.ap)
  by_cases dense : X.card = P.card+1
  · split
    next _ => have := LargeHeightRate.one hp dense size lo top; omega
    next miss =>
      have paid := (rates size (lo.trans top)).2.2.2
      exact (paid.trans (LargeLabel.individual hp dense (by omega) lo miss)).trans
        (Nat.le_add_right ..)
  exact (more hp (by omega) size lo top).trans (Nat.le_add_right ..)

theorem avoid_sum (w : Witness F n c W) (hu : n ≤ 299) (hm : 30 ≤ W.card) :
    high W.card * (avoidRows F c).card ≤
      (∑ X ∈ avoidRows F c, (privateSet X).card) + correction n W.card := by
  let U := avoidRows F c
  have sub : U ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  have bound (X : Block) (hx : X ∈ U) :
      high W.card ≤ (privateSet X).card +
        (if LargeClose.Near W.card X then high W.card - low W.card else 0) := by
    have top := card_le_card (w.inside (sub hx))
    rw [card_board] at top
    obtain ⟨crook,off⟩ := mem_avoids.mp hx
    exact local_estimate (mem_crooked.mp crook).2 hm
      (w.lower X (mem_avoids.mpr ⟨sub hx,off⟩)) (top.trans hu)
  have label : (U.filter (LargeClose.Near W.card)).card ≤ nearCount n W.card := by
    rw [nearCount,ADFinal.total_eq]
    exact LargeLabels.multiplicity (w.good.sub sub) (w.inside.sub sub) (by omega)
  have total := sum_le_sum bound
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul] at total
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ label) _)

theorem external (w : Witness F n c W) :
    (∑ X ∈ avoidRows F c, (privateSet X).card) ≤ (n-1).choose 3 := by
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
  exact bound

/-- Total capacity of long nonordinary progressions, keeping the
floor separately for each difference. -/
def other (n : ℕ) :=
  ADFinal.total (fun i => UnequalEnd.costStep (n-1) (i+1)) ((n-1)/3-1)

theorem reg (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    (regular F).card ≤ (ordinary F).card + 3 + other n := by
  have eq (j : ℕ) : ADFinal.total (fun i => UnequalEnd.costStep (n-1) (i+1)) (j-1) =
      ∑ d ∈ Icc 2 j, UnequalEnd.costStep (n-1) d := by
    induction j with
    | zero => simp [ADFinal.total]
    | succ j ih =>
      by_cases zero : j = 0
      · subst j; simp [ADFinal.total]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      rw [Nat.succ_sub_one,ADFinal.total,sum_Icc_succ_top (by omega)]
      rw [Nat.succ_sub_one] at ih
      rw [ih]
  rw [other,eq]
  refine (regular_split w (by decide : 2 ≤ 4)).trans (Nat.add_le_add
    (Nat.add_le_add_left (HighAvoid.regular_three w r hk) _) ?_)
  apply sum_le_sum
  intro d hd
  have hl := (mem_Icc.mp hd).1
  have upper := step_capacity w (by decide : 2 ≤ 4) (show 0 < d by omega)
  unfold UnequalEnd.costStep
  omega

def saving (n h : ℕ) :=
  max (2*pairCount (n-1-h)) (pairCount (n-1)-(n-2)-UnequalHigh.exceptional n)

def required (n h b : ℕ) := n+(n-1)/4+(saving n h+1)/2-b-other n-3

theorem ordinary_needed (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (big : szabo n < F.card) (upper : (avoidRows F c).card ≤ b) :
    required n W.card b ≤ (ordinary F).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have room := reg w r hk
  have root := ADWideGraph.saved w (HighAvoid.crooked_three w r hk)
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  simp only [required,saving,pair_eq]
  unfold szabo at big
  omega

def triples (m : ℕ) := (m*pairCount m-2*pairCount m)/3

theorem triples_eq (m : ℕ) : triples m = m.choose 3 := by
  have eq (x : ℕ) : 3*x.choose 3 + 2*x.choose 2 = x*x.choose 2 := by
    induction x with
    | zero => decide
    | succ x ih =>
      have k : 2*x.choose 2+x=x*x := by
        have z := pairs_card (board x)
        rw [card_pairs,card_board] at z
        omega
      rw [show (x+1).choose 3 = x.choose 2+x.choose 3 from Nat.choose_succ_succ x 2,
        show (x+1).choose 2 = x.choose 1+x.choose 2 from Nat.choose_succ_succ x 1,
        Nat.choose_one_right]
      nlinarith only [k,ih]
  rw [triples,pair_eq]
  have := eq m
  omega

def allowance (n a : ℕ) :=
  if 2 ≤ a then triples n - triples (HighTariff.w0 a) +
    (HighTariff.w0 a-3)*(HighTariff.m0 (HighTariff.w0 a)-a) + 1
  else triples n

theorem tariff (w : Witness F n c W) (ha : a ≤ (ordinary F).card) :
    (∑ X ∈ avoidRows F c, (privateSet X).card) ≤ allowance n a := by
  have sub : avoidRows F c ⊆ F := fun _ hi => (mem_crooked.mp (mem_avoids.mp hi).1).1
  refine le_trans (sum_le_sum_of_subset sub) ?_
  simp only [allowance,triples_eq]
  split
  next lower => exact HighTariff.high w.good w.inside lower ha
  exact HighTariff.fallback w.good w.inside

def iterate (n h : ℕ) : ℕ → ℕ
  | 0 => (triples (n-1) + correction n h) / high h
  | j+1 => let U := iterate n h j
           min U ((allowance n (required n h U) + correction n h) / high h)

theorem upper (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (hu : n ≤ 299) (hm : 30 ≤ W.card) (big : szabo n < F.card) (i : ℕ) :
    (avoidRows F c).card ≤ iterate n W.card i := by
  have cost := avoid_sum w hu hm
  have pos : 0 < high W.card := by
    unfold high
    have h := Nat.mul_le_mul (by omega : 28 ≤ W.card-2) (by omega : 28 ≤ W.card-2)
    omega
  induction i with
  | zero =>
    rw [iterate,triples_eq,Nat.le_div_iff_mul_le pos,mul_comm]
    exact cost.trans (Nat.add_le_add_right (external w) _)
  | succ j ih =>
    rw [iterate]
    refine le_min ih ?_
    rw [Nat.le_div_iff_mul_le pos,mul_comm]
    exact cost.trans (Nat.add_le_add_right (tariff w (ordinary_needed w r hk big ih)) _)

end
end Conjectures.Erdos272.Middle.LargeHeightCap
