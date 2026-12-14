module

public import LeanNext.UnequalSlope
public import LeanNext.AdaptiveStart

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. Adapt the ratio
of the through charge to the position of the ordinary intervals.
At step d write x for the board extent on the left of c and q for
the last start minus one, both in grid units. The new cost per
occupied column is at most k(x+1)-q, while the total number of
columns is bounded by the remaining board width. Optimizing their
product before summation avoids separating these two correlated
quantities. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalAdaptive
open Finset WorstPoint CoverGraph GatePay UnequalHigh UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K : Block} {n d p b j h k a g D w s v t : ℕ} {c u : ℤ}

def quadratic (k D s : ℕ) :=
  if 2*D ≤ s then D*(s-D)/k else (s*s)/(4*k)

theorem quadratic_bound (hk : 0 < k) (bound : t ≤ D) (cap : t+k*v ≤ s) :
    t*v ≤ quadratic k D s := by
  unfold quadratic
  split
  next h =>
    apply (Nat.le_div_iff_mul_le hk).mpr
    have h₁ := Nat.mul_le_mul_left t cap
    have h₂ := UnequalStrip.slope bound (show t+D ≤ s by omega)
    have h₃ := congrArg (fun x => D*x) (Nat.sub_add_cancel (show D ≤ s by omega))
    nlinarith only [h₁,h₂,h₃]
  apply (Nat.le_div_iff_mul_le (show 0 < 4*k by omega)).mpr
  nlinarith only [Nat.mul_le_mul cap cap,UnequalGap.basic_square t (k*v)]

def loss (k D q e w : ℕ) :=
  let a := min q e
  let s := k*(w+1)-(k+1)*q
  min (k*((w+1)*(w+1)/4)) (max (D+11-10*a)
    (max (D*e) (quadratic k D s) + 11 - 10*a*e))

theorem positive {e z q r : ℕ} (hk : 0 < k)
    (bound : t ≤ D) (cap : t+k*v ≤ s) (hv : 0 < v) (he : e ≤ z) (hq : q ≤ r) :
    t*v + 11 ≤ 10*(min r z)*(min v z) +
      max (D+11-10*(min q e)) (max (D*e) (quadratic k D s) + 11 - 10*(min q e)*e) := by
  let a := 10*(min q e)
  have rebate : a ≤ 10*(min r z) := Nat.mul_le_mul_left _ (min_le_min hq he)
  by_cases short : v ≤ e
  · have save := Nat.mul_le_mul rebate (show v ≤ min v z by omega)
    have pay := Nat.mul_le_mul_right v bound
    by_cases low : D ≤ a
    · have h₁ := UnequalStrip.slope low (show 1 ≤ v by omega)
      rw [mul_one,mul_one] at h₁
      unfold a at *
      omega
    have h₁ := UnequalStrip.slope (show a ≤ D by omega) short
    unfold a at *
    omega
  have save := Nat.mul_le_mul rebate (show e ≤ min v z by omega)
  have pay := quadratic_bound hk bound cap
  unfold a at *
  omega

theorem column {q r x e z A : ℕ} (hk : 0 < k)
    (rows : A ≤ (x+1)*v) (diff : k*(x+1) ≤ r+D)
    (room : x+r+v ≤ w) (height : e ≤ z) (cut : q ≤ r) :
    k*A ≤ (r*v+10*(min r z)*(min v z)-11) + loss k D q e w := by
  have gross : k*A ≤ k*((w+1)*(w+1)/4) := by
    have h := product_bound (x+1) v
    have small : x+1+v ≤ w+1 := by omega
    exact Nat.mul_le_mul_left _ (rows.trans (h.trans
      (Nat.div_le_div_right (Nat.mul_le_mul small small))))
  rcases Nat.eq_zero_or_pos v with hv|hv
  · rw [hv,mul_zero] at rows
    rw [show A = 0 by omega,mul_zero]
    exact Nat.zero_le _
  have pay := Nat.mul_le_mul_left k rows
  rw [← mul_assoc] at pay
  have large : r ≤ k*(x+1) ∨ k*(x+1) < r := le_or_gt _ _
  rcases large with hr|hr
  · let t := k*(x+1)-r
    have eq : k*(x+1) = r+t := by unfold t; omega
    have bd : t ≤ D := by omega
    have cap : t+k*v ≤ k*(w+1)-(k+1)*q := by
      have h₁ := Nat.mul_le_mul_left k room
      have h₂ := Nat.mul_le_mul_left (k+1) cut
      have h₃ : t+k*v+(k+1)*q ≤ k*(w+1) := by nlinarith only [h₁,h₂,eq]
      omega
    have delta := positive hk bd cap hv height cut
    rw [eq,add_mul] at pay
    dsimp only [loss]
    omega
  have h : k*(x+1)+1 ≤ r := hr
  have room' := Nat.mul_le_mul_right v h
  rw [add_mul,one_mul] at room'
  have credit : 10*(min q e) ≤ 10*(min r z)*(min v z) := by
    by_cases no : min q e = 0
    · simp [no]
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (min_le_min cut height))
      (show 1 ≤ min v z by omega)
    rwa [mul_one] at h
  dsimp only [loss]
  omega

def stepLoss (n k g a d : ℕ) :=
  loss k ((g+d-1)/d + k) (a/d) (UnequalGap.floorHeight n/(2*d)) ((n-1)/d)

def budget (n k g a : ℕ) := UnequalGap.weightSum (stepLoss n k g a) ((n-1)/2)

theorem positions {L R : ℕ}
    (len : L+R = n-1) (slack : k*L < p+g) (room : p ≤ R)
    (hd : 0 < d) (top : v ≤ R/d-(p-1)/d) :
    k*(L/d+1) ≤ (p-1)/d + ((g+d-1)/d + k) ∧
    L/d+(p-1)/d+v ≤ (n-1)/d := by
  have h₁ := Nat.lt_div_mul_add (a := p-1) hd
  have h₂ := Nat.lt_div_mul_add (a := g+d-1) hd
  have h₃ := Nat.mul_le_mul_left k (Nat.div_mul_le_self L d)
  rw [← mul_assoc] at h₃
  have gap : k*(L/d) ≤ (p-1)/d + (g+d-1)/d := by
    by_contra! bad
    have h := Nat.mul_le_mul_right d (show
      (p-1)/d + (g+d-1)/d + 1 ≤ k*(L/d) by omega)
    rw [add_mul,add_mul,one_mul] at h
    omega
  constructor
  · rw [mul_add,mul_one]
    omega
  have hi : (p-1)/d ≤ R/d := Nat.div_le_div_right (by omega)
  have pair : L/d+R/d ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [add_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self L d) (Nat.div_mul_le_self R d)).trans_eq len
  omega

theorem grid_rate (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (tall : 2*n ≤ 5*B.card) (hk : 0 < k) (ha : 1 ≤ a) (far : a < p)
    (slack : k*(c-1).toNat < p+g) (high : 3 ≤ B.card) (hd : d ∈ Icc 1 n) :
    (11+k)*(byStep (regular (through F c)) d).card ≤
      10*(spent F n c d).card + OpeningCharge.rate n d +
      if d ≤ (n-1)/2 then stepLoss n k g a d else 0 := by
  let A := byStep (regular (through F c)) d
  have sub : A ⊆ through F c := (byStep_sub ..).trans (regular_sub _)
  by_cases ne : A.Nonempty
  · obtain ⟨S,hS⟩ := ne
    have sl := regular_slice (star_through F c) d
    have line := sl.line hS
    have span := (line.bounds (w.inside (through_sub _ _ (sub hS)))).2.2
    have size := sl.size hS
    have shrink := Nat.mul_le_mul_right d (show 2 ≤ S.card-1 by omega)
    rw [ite_eq_left (show d ≤ (n-1)/2 by omega)]
    have pos : 0 < d := (mem_Icc.mp hd).1
    have cut := UnequalStrip.frame_cut w f (by omega) high
    obtain ⟨v,hv,hA,hs⟩ := OpeningStrip.slice (p := p) cut w sl sub pos
    have length : (c-1).toNat+(n-c.toNat) = n-1 := by
      have := mem_board.mp w.point
      omega
    have hR : p ≤ n-c.toNat := by
      have := mem_board.mp w.point
      have := f.room w
      omega
    obtain ⟨gap,room⟩ := positions length slack hR pos hv
    have he : UnequalGap.floorHeight n/(2*d) ≤ B.card/(2*d) :=
      Nat.div_le_div_right (by unfold UnequalGap.floorHeight; omega)
    have hq : a/d ≤ (p-1)/d := Nat.div_le_div_right (by omega)
    have extra := column hk hA gap room he hq
    have lift := card_le_card (spent_subset (d := d) (regular_sub_pool F n c d))
    rw [add_mul,stepLoss]
    omega
  change (11+k)*A.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact Nat.zero_le _

theorem adaptive_roots (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (tall : 2*n ≤ 5*B.card) (hk : 0 < k) (ha : 1 ≤ a) (far : a < p)
    (slack : k*(c-1).toNat < p+g) (high : 3 ≤ B.card) :
    (11+k)*(regular (through F c)).card +
      10*((crooked (through F c)).card + (openings F n c).card) ≤
      10*(n-1).choose 2 + 8*(n-1) + budget n k g a := by
  have sum := sum_le_sum (s := Icc 1 n)
    (fun d hd => grid_rate w f tall hk ha far slack high hd)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← steps_count (w.inside.sub (through_sub F c)),← sum_filter] at sum
  have upper : (∑ d ∈ (Icc 1 n).filter (fun d => d ≤ (n-1)/2), stepLoss n k g a d) ≤
      budget n k g a := by
    rw [budget,UnequalGap.prefix_eq]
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
  omega

/-- An arbitrary positive integer k increases the ratio to (11+k):10.
All remaining terms are explicit functions of the board, height,
position ranges, and the counts of the two kinds of avoiding rows. -/
theorem adaptive (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hy : Y.card = 3)
    (tall : 2*n ≤ 5*B.card) (hk : 0 < k) (ha : 1 ≤ a) (far : a < p)
    (slack : k*(c-1).toNat < p+g) (high : 3 ≤ B.card) :
    (11+k)*F.card + (k+1)*(n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      (11+k)*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*(n-1) + budget n k g a := by
  have charge := adaptive_roots w f tall hk ha far slack high
  have first := Nat.mul_le_mul_left (k+1) (PairRay.rooted w.good w.inside w.point w.misses)
  have hp : F.card ≤ 1 + (avoidRows F c).card + (regular (through F c)).card +
      (avoids (regular F) c).card + (crooked (through F c)).card := by
    have := root_split F c
    have := partition w r hy
    omega
  nlinarith only [charge,first,Nat.mul_le_mul_left (11+k) hp]

/-- Compare after cancelling the common off-centre pair count. -/
def Pay (n h k err o s : ℕ) : Prop :=
  (11+k)*(1+lowBound n+evenAllowance n h) + (k+1)*o + 10*s + 8*(n-1) + err ≤
    (11+k)*(n+(n-1)/4) + (k+1)*pairCount (n-1-h)

instance (n h k err o s : ℕ) : Decidable (Pay n h k err o s) := by
  unfold Pay
  infer_instance

variable {err o : ℕ}

theorem settled (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hy : Y.card = 3)
    (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (hk : 0 < k) (ha : 1 ≤ a) (far : a < p)
    (slack : k*(c-1).toNat < p+g) (cost : budget n k g a ≤ err)
    (ho : (avoids (ordinary F) c).card ≤ o) (hs : p+b-1 ≤ s)
    (test : Pay n B.card k err o s) : F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact UnequalGap.large_graph w r hy hn hu tall large
  have price := adaptive w f r hy tall hk ha far slack (by omega)
  have even := directed w (by omega)
  have used := f.openings w
  have first : (avoids (ordinary F) c).card ≤ (openings F n c).card + s := by omega
  have count : 1+(avoidRows F c).card + (avoids (regular F) c).card ≤
      1+lowBound n+evenAllowance n B.card + (avoids (ordinary F) c).card := by omega
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold Pay at test
  rw [pair_eq] at test
  by_contra! big
  unfold szabo at big
  have lower : (n-1).choose 2 + (n+(n-1)/4) + 1 ≤ F.card := by omega
  nlinarith only [price,cost,test,Nat.mul_le_mul_left (11+k) count,
    Nat.mul_le_mul_left (k+1) ho,Nat.mul_le_mul_left (11+k) lower,first,Nat.zero_le k]

def earlyCost (n h a : ℕ) := (a*(2*n+1)-2*a*h-a*a)/2
def areaCost (n h j g : ℕ) := (j*(2*(n-h)+1)-2*g)^2 / (8*j*(j+2))
def endCost (n h j g : ℕ) := (2*j*(n-1-h)+j-1-2*g)/(j+1)

/-- The next stage either has to pay for a short list of starts
or a short diagonal in the endpoint rectangle. -/
def stage (n h k err j a g : ℕ) :=
  decide (a+h ≤ n ∧
    Pay n h k err (earlyCost n h a) (n-1-h+a) ∧
    Pay n h k err (areaCost n h j g) (endCost n h j g))

theorem advance {a' g' : ℕ}
    (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hy : Y.card = 3)
    (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (hk : 0 < k) (ha : 1 ≤ a) (far : a < p)
    (slack : k*(c-1).toNat < p+g) (cost : budget n k g a ≤ err)
    (hj : 0 < j) (test : stage n B.card k err j a' g' = true) (big : szabo n < F.card) :
    a' < p ∧ j*(c-1).toNat < p+g' := by
  unfold stage at test
  obtain ⟨room,early,diag⟩ := of_decide_eq_true test
  constructor
  · by_contra! failure
    obtain ⟨intervals,boundary⟩ := AdaptiveStart.early w f failure room
    exact big.not_ge (settled w f r hy hn hu tall hk ha far slack cost
      (show (avoids (ordinary F) c).card ≤ earlyCost n B.card a' by unfold earlyCost; omega)
      boundary early)
  by_contra! failure
  obtain ⟨intervals,boundary⟩ := AdaptiveStart.diagonal w f hj failure
  have area : (avoids (ordinary F) c).card ≤ areaCost n B.card j g' := by
    unfold areaCost
    have denom : 0 < 8*j*(j+2) := Nat.mul_pos (Nat.mul_pos (by decide) hj) (by omega)
    apply (Nat.le_div_iff_mul_le denom).mpr
    rw [mul_comm]
    exact intervals
  have ends : p+b-1 ≤ endCost n B.card j g' := by
    unfold endCost
    apply (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr
    rw [mul_comm]
    omega
  exact big.not_ge (settled w f r hy hn hu tall hk ha far slack cost area ends diag)

end
end Conjectures.Erdos272.Middle.UnequalAdaptive
