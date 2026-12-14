module

public import LeanNext.PairWindow

/-!
paper/tex/pairs.tex, the primitive-pair subtraction in (eq:pairs-window).
Lower bounds using only widths. At each odd prime p we omit the pairs
already lost at 2, including all pairs of multiples of 2p. This applies
also to pairs meeting a prescribed terminal segment, so that overlap
with the through reservation is deducted only once.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSieve
open Finset ReserveGrid PairWindow
open scoped Classical BigOperators
noncomputable section

variable {n d l r a b t : ℕ} {G : Pool} {X T : Block} {α p q β : ℤ}

def primes (n : ℕ) := (range (n+1)).filter Nat.Prime

def loss (n : ℕ) (U L : ℕ → ℕ) :=
  ∑ d ∈ primes n, if d = 2 then U d else U d - L (2*d)

private def selected (G : Pool) (d : ℕ) : Pool :=
  if d = 2 then lost G d else lost G d \ lost G (2*d)

private theorem cover (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) :
    (G \ sift G).card ≤ ∑ d ∈ primes n, (selected G d).card := by
  apply count_cover
  intro e he
  obtain ⟨he, hn⟩ := mem_sdiff.mp he
  have hne : Int.gcd e.1 e.2 ≠ 1 := fun hg => hn (mem_sift.mpr ⟨he, hg⟩)
  obtain ⟨d, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at hd
  have hx := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hy := dvd_trans hd (Nat.gcd_dvd_right _ _)
  obtain ⟨h1, h2⟩ := h e he
  have hle := (Nat.le_of_dvd (show 0 < e.1.natAbs by omega) hx).trans h2
  have hm : e ∈ lost G d :=
    mem_filter.mpr ⟨he, Int.natCast_dvd.mpr hx, Int.natCast_dvd.mpr hy⟩
  by_cases ht : e ∈ lost G 2
  · have := hp.two_le
    exact ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩,
      by simpa [selected] using ht⟩
  refine ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, ?_⟩
  have hne : d ≠ 2 := by rintro rfl; contradiction
  rw [selected, ite_eq_right hne]
  apply mem_sdiff.mpr
  refine ⟨hm, ?_⟩
  intro h'
  obtain ⟨_, h3, h4⟩ := mem_filter.mp h'
  have hv := Int.natCast_dvd_natCast.mpr (dvd_mul_right 2 d)
  exact ht (mem_filter.mpr ⟨he, dvd_trans hv h3, dvd_trans hv h4⟩)

/-- A lower bound at doubled primes can be subtracted before summing
the upper bounds. No disjointness among the odd primes is needed. -/
theorem sift_lower {U L : ℕ → ℕ} (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n)
    (hu : ∀ d, 0 < d → (lost G d).card ≤ U d)
    (hl : ∀ d, 0 < d → L d ≤ (lost G d).card) :
    G.card - loss n U L ≤ (sift G).card := by
  have hs : (G \ sift G).card ≤ loss n U L := by
    apply (cover h).trans
    apply sum_le_sum
    intro i hi
    have hp := (mem_filter.mp hi).2.pos
    have hu' := hu i hp
    by_cases hi2 : i = 2
    · rw [selected, ite_eq_left hi2, ite_eq_left hi2]
      exact hu'
    have hs : lost G (2*i) ⊆ lost G i := by
      intro e he
      obtain ⟨he, hx, hy⟩ := mem_filter.mp he
      have hv := Int.natCast_dvd_natCast.mpr (dvd_mul_left i 2)
      exact mem_filter.mpr ⟨he, dvd_trans hv hx, dvd_trans hv hy⟩
    rw [selected, ite_eq_right hi2, ite_eq_right hi2]
    have h2 := card_sdiff_add_card_eq_card hs
    have := hl (2*i) (by omega)
    omega
  have := card_sdiff_add_card_eq_card (show sift G ⊆ G from filter_subset ..)
  omega

/-- Number of unordered pairs among k positions meeting t selected ones. -/
def H (k t : ℕ) := k.choose 2 - (k-t).choose 2

theorem H_eq (hs : T ⊆ X) : (touching X T).card = H X.card T.card := by
  have h1 := card_sdiff_add_card_eq_card hs
  have h2 := card_sdiff_add_card_eq_card (pairs_mono (sdiff_subset (s := X) (t := T)))
  have he : X.card - T.card = (X \ T).card := by omega
  rw [card_pairs, card_pairs] at h2
  rw [touching, H, he]
  omega

theorem H_mono {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d)
    (hab : b ≤ a) (hcd : d ≤ c) : H a b ≤ H c d := by
  have sub {i j : ℕ} (h : i ≤ j) : board i ⊆ board j := by
    intro x hx
    rw [mem_board] at hx ⊢
    omega
  have hs : touching (board a) (board b) ⊆ touching (board c) (board d) := by
    intro e he
    obtain ⟨hp, hx⟩ := mem_touching.mp he
    exact mem_touching.mpr ⟨pairs_mono (sub h) hp, hx.imp (fun h => sub h' h) (fun h => sub h' h)⟩
  have hm := card_le_card hs
  rw [H_eq (sub hab), H_eq (sub hcd), card_board, card_board, card_board, card_board] at hm
  exact hm

private theorem multiples (hd : 0 < d) :
    l / d + r / d ≤ (divisible (marks l r) d).card := by
  rw [← marks_card]
  apply count_inj (fun x : ℤ => (d : ℤ) * x)
  · intro x hx
    obtain ⟨hx, hlo, hhi⟩ := mem_marks.mp hx
    have hl : (d : ℤ) * ↑(l / d) ≤ l := by exact_mod_cast Nat.mul_div_le l d
    have hr : (d : ℤ) * ↑(r / d) ≤ r := by exact_mod_cast Nat.mul_div_le r d
    have h1 := mul_le_mul_of_nonneg_left hlo (Int.natCast_nonneg d)
    have h2 := mul_le_mul_of_nonneg_left hhi (Int.natCast_nonneg d)
    rw [mul_neg] at h1
    exact mem_filter.mpr ⟨mem_marks.mpr ⟨mul_ne_zero (by omega) hx, by omega, by omega⟩,
      dvd_mul_right _ _⟩
  intro x _ y _ he
  exact mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega) he

private theorem pred_le {x y : ℕ} (h : x < y + 2) : x - 1 ≤ y := by omega

private theorem floor_sum (hd : 0 < d) :
    (l+r)/d - 1 ≤ l/d + r/d := by
  have h : l+r < (l/d+r/d+2)*d := by
    have h1 := Nat.lt_mul_div_succ l hd
    have h2 := Nat.lt_mul_div_succ r hd
    rw [Nat.mul_comm, show l/d+r/d+2 = l/d+1 + (r/d+1) by omega, Nat.mul_add]
    omega
  exact pred_le ((Nat.div_lt_iff_lt_mul hd).mpr h)

def rootPrice (s : ℕ) :=
  s.choose 2 - loss s (fun i => (s/i).choose 2) (fun i => (s/i-1).choose 2)

theorem root_lower (l r : ℕ) : rootPrice (l+r) ≤ (prim l r).card := by
  have hm (i : ℕ) :
      (lost (pairs (marks l r)) i).card = (divisible (marks l r) i).card.choose 2 := by
    rw [← card_pairs]
    congr 1
    ext e
    simp only [lost, divisible, mem_filter, mem_pairs]
    tauto
  have hr : ∀ e ∈ pairs (marks l r), e.1 ≠ 0 ∧ e.1.natAbs ≤ l+r := fun e he =>
    ⟨(mem_marks.mp (mem_pairs.mp he).1).1, (marks_bounds (mem_pairs.mp he).1).2⟩
  unfold rootPrice
  have ht := sift_lower (U := fun i => ((l+r)/i).choose 2)
    (L := fun i => ((l+r)/i-1).choose 2) hr
    (fun i hi => by rw [hm]; exact Nat.choose_le_choose 2 (mults_le' hi))
    (fun i hi => by rw [hm]; exact Nat.choose_le_choose 2 ((floor_sum hi).trans (multiples hi)))
  rw [card_pairs, marks_card] at ht
  exact ht

private theorem interval_card (a b : ℕ) (hd : 0 < d) :
    (divisible (Ioc (a:ℤ) (b:ℤ)) d).card = b/d - a/d := by
  let f : ℕ → ℤ := fun i => ((i*d : ℕ):ℤ)
  have hf : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_right hd (Int.ofNat_inj.mp he)
  have he : divisible (Ioc (a:ℤ) (b:ℤ)) d = (Ioc (a/d) (b/d)).image f := by
    ext x
    rw [divisible, mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨hl, hu⟩, hv⟩
      obtain ⟨k, hk⟩ := Int.natCast_dvd.mp hv
      rw [Nat.mul_comm] at hk
      refine ⟨k, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by omega),
        (Nat.le_div_iff_mul_le hd).mpr (by omega)⟩, ?_⟩
      unfold f
      omega
    rintro ⟨i, hi, rfl⟩
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have h1 := (Nat.div_lt_iff_lt_mul hd).mp hl
    have h2 := (Nat.le_div_iff_mul_le hd).mp hu
    unfold f
    exact ⟨by omega, Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)⟩
  rw [he, card_image_of_injective _ hf, Nat.card_Ioc]

def ceiling (a d : ℕ) := (a+d-1)/d

private theorem interval_bounds {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) :
    (y-x).toNat / d ≤ (divisible (Ioc x y) d).card ∧
    (divisible (Ioc x y) d).card ≤ ceiling (y-x).toNat d := by
  have h := interval_card x.toNat y.toNat hd
  rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy] at h
  rw [h, show (y-x).toNat = y.toNat-x.toNat by omega]
  constructor
  · by_cases he : x.toNat ≤ y.toNat
    · have h1 : x.toNat/d + (y.toNat-x.toNat)/d ≤
          (x.toNat+(y.toNat-x.toNat))/d := Nat.div_add_div_le_add_div
      rw [Nat.add_sub_of_le he] at h1
      omega
    rw [Nat.sub_eq_zero_of_le (by omega : y.toNat ≤ x.toNat), Nat.zero_div]
    exact Nat.zero_le _
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Nat.sub_mul]
  have h1 := Nat.div_mul_le_self y.toNat d
  have h2 := Nat.lt_mul_div_succ x.toNat hd
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h2
  omega

def cap (n a b d : ℕ) := min (n/d) (ceiling a d + ceiling b d)

private theorem board_cap (hs : X ⊆ board n) (hd : 0 < d) :
    (divisible X d).card ≤ n/d := by
  have h : divisible X d ⊆ divisible (board n) d := filter_subset_filter _ hs
  have he : board n = Ioc ((0:ℕ):ℤ) (n:ℤ) := by
    ext x
    rw [mem_board, mem_Ioc]
    omega
  have h1 := card_le_card h
  rw [he, interval_card _ _ hd, Nat.zero_div, Nat.sub_zero] at h1
  exact h1

theorem active_bounds (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hn : β ≤ n) (hd : 0 < d) :
    (p-α).toNat/d + (β-q).toNat/d ≤ (divisible (active α p q β) d).card ∧
    (divisible (active α p q β) d).card ≤ cap n (p-α).toNat (β-q).toNat d := by
  have hl : Ico α p = Ioc (α-1) (p-1) := by
    ext x
    rw [mem_Ico, mem_Ioc]
    omega
  have h1 := interval_bounds (x := α-1) (y := p-1) (by omega) (by omega) hd
  rw [show p-1-(α-1) = p-α by omega, ← hl] at h1
  have h2 := interval_bounds (x := q) (y := β) (by omega) (by omega) hd
  have hs : active α p q β ⊆ board n := by
    intro x hx
    simp only [active, mem_union, mem_Ico, mem_Ioc] at hx
    exact mem_board.mpr (by omega)
  have hdis : Disjoint (divisible (Ico α p) d) (divisible (Ioc q β) d) := by
    apply disjoint_left.mpr
    intro x h h'
    have hx := mem_Ico.mp (mem_filter.mp h).1
    have hy := mem_Ioc.mp (mem_filter.mp h').1
    omega
  have he : divisible (active α p q β) d =
      divisible (Ico α p) d ∪ divisible (Ioc q β) d := by
    simp only [active, divisible, filter_union]
  refine ⟨?_, le_min (board_cap hs hd) ?_⟩
  · rw [he, card_union_of_disjoint hdis]
    exact Nat.add_le_add h1.1 h2.1
  rw [he, card_union_of_disjoint hdis]
  exact Nat.add_le_add h1.2 h2.2

def emptyPrice (n a b : ℕ) :=
  (a+b).choose 2 - loss n (fun i => (cap n a b i).choose 2)
    (fun i => (a/i+b/i).choose 2)

private theorem active_size (hq : p ≤ q) :
    (active α p q β).card = (p-α).toNat + (β-q).toNat := by
  have hs : Disjoint (Ico α p) (Ioc q β) := by
    apply disjoint_left.mpr
    intro x hx hy
    rw [mem_Ico] at hx
    rw [mem_Ioc] at hy
    omega
  rw [active, card_union_of_disjoint hs, Int.card_Ico, Int.card_Ioc]

private theorem active_range (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q)
    (hb : q ≤ β) (hn : β ≤ n) {x : ℤ} (hx : x ∈ active α p q β) :
    x ≠ 0 ∧ x.natAbs ≤ n := by
  simp only [active, mem_union, mem_Ico, mem_Ioc] at hx
  omega

/-- Empty through grid. Both components of X enter the count. -/
theorem empty_lower (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hn : β ≤ n) :
    emptyPrice n (p-α).toNat (β-q).toNat ≤ primitiveCount (active α p q β) := by
  have hm (i : ℕ) : (lost (pairs (active α p q β)) i).card =
      (divisible (active α p q β) i).card.choose 2 := by
    rw [← card_pairs]
    congr 1
    ext e
    simp only [lost, divisible, mem_filter, mem_pairs]
    tauto
  unfold emptyPrice
  rw [← active_size hq, ← card_pairs]
  apply sift_lower
  · exact fun e he => active_range ha hp hq hb hn (mem_pairs.mp he).1
  · intro i hi
    rw [hm]
    exact Nat.choose_le_choose 2 (active_bounds ha hp hq hb hn hi).2
  intro i hi
  rw [hm]
  exact Nat.choose_le_choose 2 (active_bounds ha hp hq hb hn hi).1

def visitorPrice (n a b t : ℕ) :=
  H (a+b) t - loss n
    (fun i => H (cap n a b i) (min (n/i) (ceiling t i)))
    (fun i => H (a/i+b/i) (t/i))

private theorem touch_difference (X T : Block) :
    (sift (touching X T)).card + primitiveCount (X \ T) = primitiveCount X := by
  have he : sift (touching X T) = sift (pairs X) \ sift (pairs (X \ T)) := by
    ext e
    simp only [sift, touching, mem_filter, mem_sdiff]
    tauto
  have hs : sift (pairs (X \ T)) ⊆ sift (pairs X) :=
    filter_subset_filter _ (pairs_mono sdiff_subset)
  rw [he]
  exact card_sdiff_add_card_eq_card hs

set_option maxHeartbeats 600000 in
theorem visitor_lower (ha : 1 ≤ α) (hp : α ≤ p) (hq : p ≤ q) (hb : q ≤ β)
    (hn : β ≤ n) (hr : p ≤ (r : ℤ)) :
    visitorPrice n (p-α).toNat (β-q).toNat (β-max q (r:ℤ)).toNat +
        primitiveCount (active α p q β ∩ Icc 1 (r:ℤ)) ≤ primitiveCount (active α p q β) := by
  let X := active α p q β
  let T := ReserveGrid.far q β r
  have hs : T ⊆ X := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx
    exact mem_union.mpr (.inr (mem_Ioc.mpr ⟨by omega, h2⟩))
  have hb' : T ⊆ board n := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx
    exact mem_board.mpr (by omega)
  have he : X \ T = X ∩ Icc 1 (r:ℤ) := by
    ext x
    simp only [X, T, ReserveGrid.far, mem_sdiff, mem_inter, mem_Icc, active, mem_union, mem_Ico, mem_Ioc]
    omega
  have hd := touch_difference X T
  rw [he] at hd
  have hc : (touching X T).card =
      H ((p-α).toNat + (β-q).toNat) (β-max q (r:ℤ)).toNat := by
    rw [H_eq hs]
    unfold X T ReserveGrid.far
    rw [active_size hq, Int.card_Ioc]
  have hm (i : ℕ) : (lost (touching X T) i).card =
      H (divisible X i).card (divisible T i).card := by
    rw [lost_touch]
    exact H_eq (show divisible T i ⊆ divisible X i from filter_subset_filter _ hs)
  have ht (i : ℕ) : (divisible T i).card ≤ (divisible X i).card :=
    card_le_card (filter_subset_filter _ hs)
  refine le_trans (Nat.add_le_add_right ?_ _) hd.le
  unfold visitorPrice
  rw [← hc]
  apply sift_lower
  · exact fun e he => active_range ha hp hq hb hn
      (mem_pairs.mp (mem_touching.mp he).1).1
  · intro i hi
    rw [hm]
    have h1 := (active_bounds ha hp hq hb hn hi).2
    have h2 := (interval_bounds (x := max q (r:ℤ)) (y := β) (by omega) (by omega) hi).2
    have h3 : ceiling (β-max q (r:ℤ)).toNat i ≤ ceiling (β-q).toNat i :=
      Nat.div_le_div_right (by omega)
    exact H_mono h1 (le_min (board_cap hb' hi) h2) (ht i)
      (by unfold cap; omega)
  intro i hi
  rw [hm]
  have h1 := (active_bounds ha hp hq hb hn hi).1
  have h2 := (interval_bounds (x := max q (r:ℤ)) (y := β) (by omega) (by omega) hi).1
  have h3 : (β-max q (r:ℤ)).toNat / i ≤ (β-q).toNat / i :=
    Nat.div_le_div_right (by omega)
  exact H_mono h1 h2 (h3.trans (Nat.le_add_left _ _)) (ht i)

end
end Conjectures.Erdos272.Middle.StarSieve
