module

public import Conjectures.Erdos272.ReduceSecond
public import Conjectures.Erdos272.TriplePrice

/-!
The last comparison in the height-ten estimate (ten.tex). The fixed-pair
estimate for crooked rows and the two anchor indices of a progression give
a slightly stronger short-row bound. The grid inequality, the two shape
packings and the finite comparison remain separate inputs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TenTerminal
open Finset WorstPoint TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n : ℕ} {x y : ℤ} {B Y : Block}

/-- Recover the two indices and the length from their unordered certificate. -/
private theorem recover {i j k u v w : ℕ}
    (ij : i < j) (jk : j < k) (uv : u < v) (vw : v < w)
    (e : ({i,j,k} : Finset ℕ) = {u,v,w}) : i = u ∧ j = v ∧ k = w := by
  have h (t : ℕ) : t = i ∨ t = j ∨ t = k ↔ t = u ∨ t = v ∨ t = w := by
    simpa only [mem_insert, mem_singleton] using
      (show t ∈ ({i,j,k} : Finset ℕ) ↔ t ∈ ({u,v,w} : Finset ℕ) by rw [e])
  have hi := (h i).mp (Or.inl rfl)
  have hu := (h u).mpr (Or.inl rfl)
  have a : i = u := by omega
  have hk := (h k).mp (Or.inr (Or.inr rfl))
  have hw := (h w).mpr (Or.inr (Or.inr rfl))
  have b : k = w := by omega
  have hj := (h j).mp (Or.inr (Or.inl rfl))
  exact ⟨a, by omega, b⟩

/-- With two fixed points, every progression of length at most m is
specified by three increasing integers in [0,m]. -/
theorem count_progressions {m : ℕ} (xy : x < y) (hx : Star F x) (hy : Star F y)
    (hap : ∀ S ∈ F, AP S) (hlen : ∀ S ∈ F, S.card ≤ m) :
    F.card ≤ (m+1).choose 3 := by
  let R (S : Block) (t : Finset ℕ) : Prop :=
    ∃ (a : ℤ) (d i j k : ℕ), i < j ∧ j < k ∧ t = {i,j,k} ∧
      S = seqAP a d k ∧ a + i * (d : ℤ) = x ∧ a + j * (d : ℤ) = y
  have bound : F.card ≤ (powersetCard 3 (range (m+1))).card := by
    apply count_cert R
    · intro S hs
      obtain ⟨a,d,k,hd,_,he⟩ := (ap_iff S).mp (hap S hs)
      have hk := hlen S hs
      have ax := hx hs
      have ay := hy hs
      rw [he, seqAP_card a hd] at hk
      rw [he] at ax ay
      obtain ⟨i,_,hi⟩ := mem_seqAP.mp ax
      obtain ⟨j,hj,hj'⟩ := mem_seqAP.mp ay
      have ij : i < j := by
        have hl : (i : ℤ) * d < (j : ℤ) * d := by omega
        have := (mul_lt_mul_iff_left₀ (by omega : (0 : ℤ) < d)).mp hl
        omega
      refine ⟨{i,j,k}, mem_powersetCard.mpr ⟨?_,?_⟩, a,d,i,j,k,ij,hj,rfl,he,hi,hj'⟩
      · intro t ht
        simp only [mem_insert, mem_singleton] at ht
        exact mem_range.mpr (by omega)
      · rw [card_insert_of_notMem (by simp [ij.ne, (ij.trans hj).ne]), card_pair hj.ne]
    · intro S _ T _ t _ h h'
      obtain ⟨a,d,i,j,k,ij,jk,ht,hs,hi,hj⟩ := h
      obtain ⟨b,e,u,v,w,uv,vw,ht',hts,hu,hv⟩ := h'
      obtain ⟨hiu,hjv,hkw⟩ := recover ij jk uv vw (ht.symm.trans ht')
      subst u v w
      have hmul : ((j : ℤ) - i) * d = ((j : ℤ) - i) * e := by
        rw [sub_mul, sub_mul]
        omega
      have de : d = e := by
        have := mul_left_cancel₀ (by omega : (j : ℤ) - i ≠ 0) hmul
        omega
      subst e
      have ab : a = b := by omega
      rw [hs, hts, ab]
  rwa [card_powersetCard, card_range] at bound

def shortRows (F : Family) : Family := F.filter fun S => S.card < 6

/-- The two successive minimum avoider sizes force both anchors on
every short row. PairRay.fixed_pair then charges at most n-2 crooked
rows. There are at most 20 possible progression certificates. -/
theorem short_bound (w : Witness F n x B) (s : Second F x y Y)
    (hk : 6 ≤ Y.card) (hh : 10 ≤ B.card) (hn : 2 ≤ n) :
    (shortRows F).card + 2 ≤ n + 20 := by
  have sub : shortRows F ⊆ F := filter_subset ..
  have hx : Star (shortRows F) x := by
    intro S hs
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨sub hs,h⟩)
    have := (mem_filter.mp hs).2
    omega
  have hy : Star (shortRows F) y := by
    intro S hs
    by_contra h
    have := s.lower S (mem_avoids.mpr ⟨sub hs,h⟩)
    have := (mem_filter.mp hs).2
    omega
  let A := (shortRows F).filter AP
  have pa : A ⊆ shortRows F := filter_subset ..
  have ap : ∀ S ∈ A, AP S := fun _ hs => (mem_filter.mp hs).2
  have lim : ∀ S ∈ A, S.card ≤ 5 := fun _ hs =>
    Nat.le_of_lt_succ (mem_filter.mp (pa hs)).2
  have ha : A.card ≤ Nat.choose 6 3 := by
    rcases lt_or_gt_of_ne s.diff with h|h
    · exact count_progressions h (hx.sub pa) (hy.sub pa) ap lim
    · exact count_progressions h (hy.sub pa) (hx.sub pa) ap lim
  have twenty : Nat.choose 6 3 = 20 := by decide
  rw [twenty] at ha
  let C := crooked (shortRows F)
  have pc : C ⊆ shortRows F := filter_subset ..
  have hc : C.card + 2 ≤ n := by
    by_cases h : C.Nonempty
    · exact PairRay.fixed_pair (w.good.sub (pc.trans sub)) (w.inside.sub (pc.trans sub))
        (hx.sub pc) (hy.sub pc) s.diff (fun _ hs => (mem_crooked.mp hs).2) h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact hn
  have split : (shortRows F).card ≤ A.card + C.card := by
    apply count_union
    intro S hs
    by_cases h : AP S
    · exact Or.inl (mem_filter.mpr ⟨hs,h⟩)
    · exact Or.inr (mem_crooked.mpr ⟨hs,h⟩)
  omega

theorem short_paper (w : Witness F n x B) (s : Second F x y Y)
    (hk : 6 ≤ Y.card) (hh : 10 ≤ B.card) (hn : 2 ≤ n) :
    (shortRows F).card ≤ n + 35 := by
  have := short_bound w s hk hh hn
  omega

def longAP (F : Family) : Family := F.filter fun S => 6 ≤ S.card ∧ AP S

def v (S : Block) : ℕ := (privateSet S).card

def rooted (x : ℤ) (S : Block) : ℕ :=
  ((privateSet S).filter fun T => x ∈ T).card

/-- Positive parts charged to the two independent packings. -/
def largeCost (S : Block) : ℕ :=
  if 10 ≤ S.card ∧ ¬ AP S then 144 - 4 * v S else 0

def middleCost (x : ℤ) (S : Block) : ℕ :=
  if 6 ≤ S.card ∧ S.card < 10 ∧ ¬ AP S then 144 - 4 * v S - 26 * rooted x S else 0

/-- The two truncations used in the list construction. -/
theorem positive_large {S : Block} (hp : 0 < largeCost S) :
    10 ≤ S.card ∧ ¬ AP S ∧ v S < 36 := by
  unfold largeCost at hp
  split at hp
  · rename_i h
    exact ⟨h.1, h.2, by omega⟩
  · omega

theorem positive_middle (w : Witness F n x B) (hh : 10 ≤ B.card)
    {S : Block} (hs : S ∈ F) (hp : 0 < middleCost x S) :
    x ∈ S ∧ 6 ≤ S.card ∧ S.card < 10 ∧ ¬ AP S ∧ (v S < 10 ∨ rooted x S ≤ 3) := by
  unfold middleCost at hp
  split at hp
  · rename_i h
    have hx : x ∈ S := by
      by_contra hnx
      have := w.lower S (mem_avoids.mpr ⟨hs,hnx⟩)
      exact (not_le_of_gt h.2.1) (hh.trans this)
    exact ⟨hx,h.1,h.2.1,h.2.2,by omega⟩
  · omega

/-- The per-member charge accounts for every member of F. On rows of
size at least ten, the omitted payment through x can only help. -/
theorem account (F : Family) (x : ℤ) :
    144 * F.card ≤
      144 * (longAP F).card + 4 * (∑ S ∈ F, v S) + 26 * (∑ S ∈ F, rooted x S) +
      144 * (shortRows F).card + (∑ S ∈ F, largeCost S) + (∑ S ∈ F, middleCost x S) := by
  have fold (A : Family) : 144 * A.card = ∑ _S ∈ A, (144 : ℕ) := by
    rw [sum_const, smul_eq_mul, mul_comm]
  rw [fold,fold,fold,longAP,shortRows,sum_filter,sum_filter]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases hs : S.card < 6
  · rw [ite_eq_left hs]
    omega
  have h6 : 6 ≤ S.card := by omega
  by_cases ha : AP S
  · rw [ite_eq_left (And.intro h6 ha)]
    omega
  by_cases h10 : 10 ≤ S.card
  · rw [largeCost, ite_eq_left (And.intro h10 ha)]
    omega
  rw [middleCost, ite_eq_left (And.intro h6 (And.intro (lt_of_not_ge h10) ha))]
  omega

/-- A certificate for either shape list. Class indices include the dilation.
Each cost is bounded by the first price of a class containing the row. The
classes may contain extra candidates and need not be disjoint. -/
structure Packing (F : Family) (cost : Block → ℕ) (cap : ℕ) where
  ids : Finset ℕ
  group : ℕ → Family
  price : ℕ → ℕ
  cover : ∀ S ∈ F, 0 < cost S →
    ∃ i ∈ ids, S ∈ group i ∧ cost S ≤ price i
  clash : ∀ i ∈ ids, ∀ S ∈ group i, ∀ T ∈ group i, S ≠ T → ¬ AP (S ∩ T)
  budget : (∑ i ∈ ids, price i) ≤ cap

theorem Packing.bound {cost : Block → ℕ} {cap : ℕ} (P : Packing F cost cap)
    (hf : Good F) : (∑ S ∈ F, cost S) ≤ cap := by
  have pay (S : Block) (hs : S ∈ F) :
      cost S ≤ ∑ i ∈ P.ids, if S ∈ P.group i then P.price i else 0 := by
    by_cases h : 0 < cost S
    · obtain ⟨i,hi,hm,hc⟩ := P.cover S hs h
      have hb := single_le_sum (f := fun j => if S ∈ P.group j then P.price j else 0)
        (fun _ _ => Nat.zero_le _) hi
      rw [ite_eq_left hm] at hb
      exact hc.trans hb
    omega
  refine (sum_le_sum pay).trans (le_trans ?_ P.budget)
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  have hcard : (F.filter fun S => S ∈ P.group i).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hS⟩ := mem_filter.mp hs
    obtain ⟨ht,hT⟩ := mem_filter.mp ht
    by_contra h
    exact P.clash i hi S hS T hT h (hf hs ht h)
  rw [← sum_filter, sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hcard).trans (Nat.one_mul _).le

/-- The number of nonprogression triples on a board. -/
def supply (n : ℕ) : ℕ := n.choose 3 - (n-1)^2 / 4

/-- Root coordinate c is zero-based after optional reflection. -/
def degree (n c : ℕ) : ℕ := (n-1).choose 2 - c/2 - (n-1-c)/2 - c

def center (n : ℕ) (x : ℤ) : ℕ := min (x-1).toNat ((n:ℤ)-x).toNat

theorem center_le (hx : x ∈ board n) : 2 * center n x ≤ n - 1 := by
  obtain ⟨_,_⟩ := mem_board.mp hx
  unfold center
  omega

def primes : Finset ℕ := (range 32).filter Nat.Prime

def overlap (n : ℕ) : ℕ :=
  ∑ a ∈ primes, ∑ b ∈ primes, if a < b then supply ((n + a*b - 1) / (a*b)) else 0

/-- G takes the reflected center, reflected hull pivot and step, in order. -/
def gridBudget (n c p : ℕ) (G : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  4 * (supply n + overlap n) + 26 * degree n c + ∑ b ∈ Icc 1 ((n-1)/5), G c p b

def envelope (n : ℕ) : ℕ := if n = 60 then 2888 else 3168

def margin (n : ℕ) : ℕ := if n = 60 then 13345 else if n = 61 then 10685 else 9821

/-- An integer lower bound for the difference, moved across the inequality
to avoid truncated subtraction. Only the lower bound on the minimum is needed. -/
def Comparison (n : ℕ) (G : ℕ → ℕ → ℕ → ℕ) (H : ℕ → ℕ) : Prop :=
  ∀ c p : ℕ, 2*c ≤ n-1 → p < n →
    gridBudget n c p G + 144 * (n+35) + envelope n + H c + margin n ≤
      144 * (szabo n + 1)

/-- Final transfer with an arbitrary budget. This also works with a weaker
positive margin than any of those printed in the table. -/
theorem terminal (w : Witness F n x B) (s : Second F x y Y)
    (hk : 6 ≤ Y.card) (hh : 10 ≤ B.card) (hn : 2 ≤ n)
    {A E H : ℕ}
    (grid : 144 * (longAP F).card + 4 * (∑ S ∈ F, v S) +
      26 * (∑ S ∈ F, rooted x S) ≤ A)
    (big : (∑ S ∈ F, largeCost S) ≤ E)
    (mid : (∑ S ∈ F, middleCost x S) ≤ H)
    (strict : A + 144 * (n+35) + E + H < 144 * (szabo n + 1)) :
    F.card ≤ szabo n := by
  have hs := short_paper w s hk hh hn
  have ha := account F x
  omega

/-- The three boards in Proposition ten-six. The grid lemma for the actual
family supplies one pivot. The numerical check must cover every allowed pivot. -/
theorem ten_six (w : Witness F n x B) (s : Second F x y Y)
    (hk : 6 ≤ Y.card) (hh : 10 ≤ B.card) (hn : 60 ≤ n ∧ n ≤ 62)
    {G : ℕ → ℕ → ℕ → ℕ} {H : ℕ → ℕ}
    (grid : ∃ p < n, 144 * (longAP F).card + 4 * (∑ S ∈ F, v S) +
      26 * (∑ S ∈ F, rooted x S) ≤ gridBudget n (center n x) p G)
    (big : (∑ S ∈ F, largeCost S) ≤ envelope n)
    (mid : (∑ S ∈ F, middleCost x S) ≤ H (center n x))
    (table : Comparison n G H) : F.card ≤ szabo n := by
  obtain ⟨p,hp,hg⟩ := grid
  have hc := table _ p (center_le w.point) hp
  have pos : 0 < margin n := by
    unfold margin
    split
    · omega
    split <;> omega
  exact terminal w s hk hh (by omega) hg big mid (by omega)

/-- In particular the 61:6101 case follows from the grid and packing
certificates and the finite 61-board row of the table. Neither the
alternative index nor equality in the two minima is needed. -/
theorem sixty_one (w : Witness F 61 x B) (s : Second F x y Y)
    (hk : 6 ≤ Y.card) (hh : 10 ≤ B.card)
    {G : ℕ → ℕ → ℕ → ℕ} {H : ℕ → ℕ}
    (grid : ∃ p < 61, 144 * (longAP F).card + 4 * (∑ S ∈ F, v S) +
      26 * (∑ S ∈ F, rooted x S) ≤ gridBudget 61 (center 61 x) p G)
    (big : Packing F largeCost 3168)
    (mid : Packing F (middleCost x) (H (center 61 x)))
    (table : ∀ c p : ℕ, 2*c ≤ 60 → p < 61 →
      gridBudget 61 c p G + 144 * 96 + 3168 + H c + 10685 ≤ 144 * (szabo 61 + 1)) :
    F.card ≤ szabo 61 :=
  ten_six (G := G) (H := H) w s hk hh (by decide) grid
    (big.bound w.good) (mid.bound w.good) table

end
end Conjectures.Erdos272.Middle.TenTerminal
