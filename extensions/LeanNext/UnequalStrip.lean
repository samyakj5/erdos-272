module

public import LeanNext.UnequalOpenings
public import LeanNext.OpeningStrip

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, specifically
the small-graph case of (eq:pairs-two). Using the latest ordinary
start for all steps, the short corner gives an additional charge
on progressions through c. The loss at any step is maximized at
the narrowest or the widest possible positive strip. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalStrip
open Finset WorstPoint CoverGraph UnequalHigh UnequalGap UnequalOpenings GatePay
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y S H K : Block} {n h p b d k a e q v z t : ℕ} {c u : ℤ}

/-- The cut uses all ordinary intervals, including intervals
starting at c+1 or ending at n. -/
theorem frame_cut (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hp : 2 ≤ p) (high : 3 ≤ B.card) : Cut F n c (c+p-1) := by
  have start := f.start
  have hh := ordinary_sub _ _ f.last
  have hn := (ordinary_line f.last).ne
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    have left := open_start hi
    have hm := open_mem hi
    obtain ⟨x,hx,ho⟩ := w.good.hits hh hm hn
    have low := lo_le hx
    have mid := mem_Ioo.mp ho
    have off : Ioo i.1 i.2 ∈ avoids F c :=
      mem_avoids.mpr ⟨hm,fun h => lt_asymm left (mem_Ioo.mp h).1⟩
    have size := w.lower _ off
    have line : Line (Ioo i.1 i.2) 1 := by
      rw [show Ioo i.1 i.2 = Icc (i.1+1) (i.2-1) by
        ext y
        rw [mem_Ioo,mem_Icc]
        omega]
      exact ap_Icc (by omega)
    have reg : Ioo i.1 i.2 ∈ regular F := mem_regular.mpr ⟨hm,line.ap,by omega⟩
    have mem : Ioo i.1 i.2 ∈ avoids (ordinary F) c := mem_avoids.mpr
      ⟨mem_byStep.mpr ⟨reg,line.step_eq (by omega)⟩,(mem_avoids.mp off).2⟩
    have := f.bounds _ mem
    have := mem_Ioo.mp (lo_mem line.ne)
    omega
  intro T ht
  obtain ⟨x,hx,hx'⟩ := w.good.hits hh (through_sub _ _ ht) hn
  have := (lo_le hx).trans (le_hi hx')
  omega

/-- k times the rectangle width after the through rows are counted.
Only v is unknown once q,e and the two outside limits are fixed. -/
def loss (k q e t : ℕ) :=
  min (k*t) (max (k + 11 - (q + 10*(min q e)*(min 1 e)))
    (k*t + 11 - (q*t + 10*(min q e)*(min t e))))

theorem slope (hk : k ≤ q) (h : v ≤ t) : k*t + q*v ≤ q*t + k*v := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  nlinarith only [Nat.mul_le_mul_left a h]

theorem excess (upper : v ≤ t) :
    k*v ≤ (q*v + 10*(min q e)*(min v e) - 11) + loss k q e t := by
  let a := 10*(min q e)
  have hd : k*v ≤ k*t := Nat.mul_le_mul_left _ upper
  unfold loss
  rcases Nat.eq_zero_or_pos v with hv|hv
  · simp [hv]
  have front : 1 ≤ v := hv
  have top := Nat.mul_le_mul_left a (show min t e ≤ t from min_le_left ..)
  have bottom := Nat.mul_le_mul_left a (show min 1 e ≤ min v e by omega)
  have lf := Nat.mul_le_mul_left a (show min 1 e ≤ 1 from min_le_left ..)
  have h : k*v + 11 ≤ q*v + a*(min v e) +
      max (k + 11 - (q + a*(min 1 e))) (k*t + 11 - (q*t + a*(min t e))) := by
    by_cases hk : k ≤ q
    · have h₁ := slope hk front
      rw [mul_one,mul_one] at h₁
      omega
    by_cases he : e ≤ v
    · have h₂ := slope (le_of_not_ge hk) upper
      rw [min_eq_right he,min_eq_right (he.trans upper)]
      omega
    rw [min_eq_left (le_of_not_ge he)]
    by_cases h₃ : k ≤ q+a
    · have h₄ := slope h₃ front
      rw [mul_one,mul_one,add_mul] at h₄
      omega
    have h₄ := slope (le_of_not_ge h₃) upper
    rw [add_mul,add_mul] at h₄
    omega
  unfold a at h
  omega

/-- A common upper envelope can be used on an entire box of board
sizes and cut positions. -/
theorem envelope {k' q' e' : ℕ} (upper : v ≤ t) (cost : k' ≤ k)
    (reach : q ≤ q') (height : e ≤ e') :
    k'*v ≤ (q'*v + 10*(min q' e')*(min v e') - 11) + loss k q e t := by
  have h₁ := Nat.mul_le_mul_right v cost
  have h₂ := Nat.mul_le_mul_right v reach
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (min_le_min reach height))
    (min_le_min (le_refl v) height)
  have h₄ := excess (k := k) (q := q) (e := e) upper
  omega

def stripLoss (d : ℕ) :=
  loss (7*(10/d+1)) (64/d) (122/(2*d)) (298/d-64/d)

set_option maxRecDepth 5000 in
theorem totalLoss : weightSum stripLoss 149 ≤ 3000 := by decide +kernel

theorem step_rate (w : Witness F n c B) (cut : Cut F n c (c+p-1))
    (hu : n ≤ 299) (near : (c-1).toNat ≤ 10) (far : 65 ≤ p) (high : 122 ≤ B.card)
    (hd : d ∈ Icc 1 n) :
    18*(byStep (regular (through F c)) d).card ≤
       10*(spent F n c d).card + OpeningCharge.rate n d + if d ≤ 149 then stripLoss d else 0 := by
  let A := byStep (regular (through F c)) d
  have sub : A ⊆ through F c := (byStep_sub ..).trans (regular_sub _)
  by_cases ne : A.Nonempty
  · obtain ⟨S,hS⟩ := ne
    have sl := regular_slice (star_through F c) d
    have line := sl.line hS
    have width := (line.bounds (w.inside (through_sub _ _ (sub hS)))).2.2
    have size := sl.size hS
    have shrink := Nat.mul_le_mul_right d (show 2 ≤ S.card-1 by omega)
    rw [ite_eq_left (show d ≤ 149 by omega)]
    obtain ⟨v,hv,ha,hs⟩ := OpeningStrip.slice (p := p) cut w sl sub (mem_Icc.mp hd).1
    have hq : 64/d ≤ (p-1)/d := Nat.div_le_div_right (by omega)
    have he : 122/(2*d) ≤ B.card/(2*d) := Nat.div_le_div_right high
    have ht : v ≤ 298/d - 64/d := by
      have := mem_board.mp w.point
      have upper : (n-c.toNat)/d ≤ 298/d := Nat.div_le_div_right (by omega)
      omega
    have hk : 7*((c-1).toNat/d+1) ≤ 7*(10/d+1) :=
      Nat.mul_le_mul_left 7 (Nat.add_le_add_right (Nat.div_le_div_right near) 1)
    have h := envelope ht hk hq he
    have card := Nat.mul_le_mul_left 7 ha
    rw [← mul_assoc] at card
    have lift := card_le_card (spent_subset (d := d) (regular_sub_pool F n c d))
    unfold stripLoss
    omega
  change 18*A.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact Nat.zero_le _

theorem strip_charge (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hu : n ≤ 299) (near : (c-1).toNat ≤ 10)
    (far : 65 ≤ p) (high : 122 ≤ B.card) :
    18*F.card + 8*(n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      18*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*n + 3000 := by
  have cut := frame_cut w f (by omega) (by omega)
  have sum := sum_le_sum (s := Icc 1 n) (fun d hd => step_rate w cut hu near far high hd)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← steps_count (w.inside.sub (through_sub F c)),← sum_filter] at sum
  have upper : (∑ d ∈ (Icc 1 n).filter (fun d => d ≤ 149), stripLoss d) ≤ 3000 := by
    have h := totalLoss
    rw [UnequalGap.prefix_eq] at h
    refine le_trans ?_ h
    apply sum_le_sum_of_subset
    intro d hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,ht⟩
  have apart : (∑ d ∈ Icc 1 n, (spent F n c d).card) ≤
      (covered (poolRows F n c) c \ openings F n c).card := by
    apply count_disjoint
    · intro d _ i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_tokens.mp hm).1,hn⟩
    intro d _ e _ i hi hj
    exact (mem_tokens.mp (mem_sdiff.mp hi).1).2.symm.trans (mem_tokens.mp (mem_sdiff.mp hj).1).2
  have rates := OpeningCharge.total_rate n
  have trap := OpeningCharge.trapped_cost w.good w.inside w.point
  have loose := loose_pay w.good w.inside c
  have all := card_sdiff_add_card_eq_card (openings_sub F n c)
  rw [links_card w.point,card_board] at all
  have diff := card_sdiff_add_card_eq_card (sdiff_subset_sdiff
    (covered_sub c (w.inside.sub ((pool_sub F n c).trans (through_sub F c))))
    (Subset.rfl : openings F n c ⊆ openings F n c))
  have rows := card_sdiff_add_card_eq_card
    (show locked F n c ⊆ crooked (through F c) from filter_subset ..)
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have hs := root_split F c
  have hd := partition w r hk
  omega

def roomMin (n : ℕ) := n-2-n/2
def widthMax (n : ℕ) := 17*n/25
def cornerMin (n : ℕ) := widthMax n - roomMin n - 2

theorem score {m M s S o j : ℕ} (wide : s ≤ S) (deep : M ≤ m)
    (front : 4*j ≤ S+s) (back : 4*j+2 ≤ 2*(M+m))
    (diag : s ≤ t+m+2) (corner : S = j+M+2)
    (short : 4*o + 2*t^2 ≤ s*s) :
    4*o + 2*(M*M) + 2*(j*j) ≤ 4*m.choose 2 + 2*M + S*S := by
  have h₁ := slope front wide
  have h₂ := slope back deep
  have h₃ := Nat.mul_le_mul_left (4*j) diag
  have h₄ := congrArg (fun x => (4*j)*x) corner
  nlinarith only [h₁,h₂,h₃,h₄,short,choose_eq m,basic_square t j]

theorem ordinary_score (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (hn : 260 ≤ n) (hu : n ≤ 299) (far : 65 ≤ p)
    (cap : B.card ≤ 1+n/2) (width : 25*(p+b) ≤ 17*n) :
    4*(avoids (ordinary F) c).card + 2*(roomMin n * roomMin n) +
      2*(cornerMin n * cornerMin n) ≤
      4*(n-1-B.card).choose 2 + 2*roomMin n + widthMax n * widthMax n := by
  obtain ⟨_,_,hp,hb,_⟩ := f.room w
  have hs := OpeningRectangle.bound w f.bounds hp hb
  have hc := mem_board.mp w.point
  refine score (s := p+b) (t := p+b+B.card-(n-c.toNat)-2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold widthMax
    omega
  · unfold roomMin
    omega
  · unfold cornerMin widthMax roomMin
    omega
  · unfold cornerMin widthMax roomMin
    omega
  · omega
  · unfold cornerMin widthMax roomMin
    omega
  nlinarith only [hs,basic_square p b]

def stripTest (n : ℕ) :=
  decide (18*(1+lowBound n+55) + 8*n + 3000 + 10*widthMax n +
      4*roomMin n + 2*(widthMax n * widthMax n) ≤
    18*(n+(n-1)/4) + 10 + 4*(roomMin n * roomMin n) + 4*(cornerMin n * cornerMin n))

def stripTests : ℕ → Bool
  | 0 => true
  | j+1 => stripTest (260+j) && stripTests j

theorem strip_checked {j : ℕ} (hs : stripTests j = true) (hl : 260 ≤ n)
    (hu : n < 260+j) : stripTest n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [stripTests,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ 260+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

set_option maxRecDepth 4000 in
theorem strip_ok : stripTests 40 = true := by decide +kernel

theorem second_step (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 47*n ≤ 100*h) :
    evenAllowance n h ≤ 55 := by
  unfold evenAllowance capacity
  split
  · omega
  split
  · omega
  have bound := Nat.mul_le_mul (show (n-1)/2+2-h ≤ 10 by omega)
    (show (n-1)/2+3-h ≤ 11 by omega)
  rw [mul_assoc]
  omega

/-- An additional range with no restriction on the triple graph or
on the number of ordinary avoiding intervals. -/
theorem bound (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 47*n ≤ 100*B.card) (near : (c-1).toNat ≤ 10)
    (far : 65 ≤ p) (width : 25*(p+b) ≤ 17*n) : F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact large_graph w r hk (by omega) hu (by omega) large
  by_contra! big
  have cap := HeightConclusion.height w big
  have ho := ordinary_score w f hn hu far cap width
  have hs := strip_charge w f r hk hu near far (by omega)
  have hv := directed w (by omega)
  have he := second_step hn hu tall
  have hop := f.openings w
  have h := strip_checked strip_ok hn (by omega)
  unfold stripTest at h
  have ht := of_decide_eq_true h
  have hw : p+b ≤ widthMax n := by unfold widthMax; omega
  have hbase := base_decomp w.point
  rw [links_card w.point,card_board] at hbase
  unfold szabo at big
  omega

end
end Conjectures.Erdos272.Middle.UnequalStrip
