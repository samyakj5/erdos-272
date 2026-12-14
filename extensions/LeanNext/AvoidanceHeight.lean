module

public import LeanNext.ReducedPairs
public import Conjectures.Erdos272.WorstPoint

/-!
paper/tex/pairs.tex, equation pairs-large and the large-height branch of
Proposition pairs-pre. We charge each run separately. A board with an
interior point deleted has one fewer available adjacency than the
uniform estimate in the paper.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.AvoidanceHeight
open Finset WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {n m : ℕ} {F G : Family} {S T B A : Block} {x y c : ℤ}

/-- Left endpoints of unit edges. -/
def edges (S : Block) : Block := S.filter fun x => x+1 ∈ S

theorem edge_iff : x ∈ edges S ↔ x ∈ S ∧ x+1 ∈ S := mem_filter

theorem edges_mono (h : S ⊆ T) : edges S ⊆ edges T := by
  intro x hx
  obtain ⟨h1,h2⟩ := edge_iff.mp hx
  exact edge_iff.mpr ⟨h h1,h h2⟩

theorem edge_bound (S : Block) : (edges S).card ≤ S.card - 1 := by
  have h : edges S ⊆ S.erase (hi S) := by
    intro x hx
    obtain ⟨h1,h2⟩ := edge_iff.mp hx
    exact mem_erase.mpr ⟨by have := le_hi h2; omega, h1⟩
  by_cases he : S.Nonempty
  · exact (card_le_card h).trans_eq (card_erase_of_mem (hi_mem he))
  rw [not_nonempty_iff_eq_empty.mp he]
  simp [edges]

/-- A dense set has many adjacencies, by translating it one step. -/
theorem edge_lower (hs : S ⊆ board n) :
    2*S.card ≤ n + 1 + (edges S).card := by
  let T := S.image fun z => z-1
  have ht : T.card = S.card :=
    card_image_of_injective S (fun a b (h : a-1 = b-1) => by omega)
  have he : S ∩ T = edges S := by
    ext z
    rw [mem_inter,edge_iff]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro hz
      obtain ⟨w,hw,h⟩ := mem_image.mp hz
      rwa [show z+1=w by omega]
    · intro hz
      exact mem_image.mpr ⟨z+1,hz,by omega⟩
  have hu : S ∪ T ⊆ Icc (0 : ℤ) n := by
    intro z hz
    apply mem_Icc.mpr
    rcases mem_union.mp hz with h|h
    · have := mem_board.mp (hs h)
      omega
    obtain ⟨w,hw,h⟩ := mem_image.mp h
    have := mem_board.mp (hs hw)
    omega
  have h1 := card_le_card hu
  rw [Int.card_Icc] at h1
  have h2 := card_union_add_card_inter S T
  rw [he,ht] at h2
  omega

/-- For adjacent points the existing two-point reach is exactly their
maximal consecutive run. -/
def run (S : Block) (x : ℤ) : Block := PairRay.reach S x (x+1)

theorem run_sub (S : Block) (x : ℤ) : run S x ⊆ S := filter_subset ..

theorem sub_run (h : AP A) (hs : A ⊆ S) (hx : x ∈ edges A) : A ⊆ run S x := by
  obtain ⟨h1,h2⟩ := edge_iff.mp hx
  exact fun _ hz => mem_filter.mpr ⟨hs hz,(h.spans h1 h2 hz).mono hs⟩

theorem edge_run (hx : x ∈ edges S) : x ∈ edges (run S x) := by
  obtain ⟨h1,h2⟩ := edge_iff.mp hx
  exact edge_iff.mpr ⟨mem_filter.mpr ⟨h1,(span_repeat h2 h1).swap⟩,
    mem_filter.mpr ⟨h2,span_repeat h1 h2⟩⟩

theorem run_line (hx : x ∈ edges S) : Line (run S x) 1 := by
  apply line_of_centre (by decide) (edge_iff.mp (edge_run hx)).1
  intro z hz _
  obtain ⟨_,A,ha,⟨d,hd⟩,h1,h2,hz'⟩ := mem_filter.mp hz
  have hp := hd.pos
  have := hd.sep h1 h2 (by omega)
  have he : d = 1 := by omega
  exact ⟨A,sub_run hd.ap ha (edge_iff.mpr ⟨h1,h2⟩),he ▸ hd,h1,hz'⟩

theorem same_run (hx : x ∈ edges S) (hy : y ∈ edges (run S x)) :
    run S y = run S x := by
  have hx' := run_line hx
  have hy' := run_line (edges_mono (run_sub S x) hy)
  have hsub := sub_run hx'.ap (run_sub S x) hy
  exact Subset.antisymm (sub_run hy'.ap (run_sub S y) (edges_mono hsub (edge_run hx))) hsub

theorem run_edges (hx : x ∈ edges S) :
    (edges (run S x)).card = (run S x).card - 1 := by
  have hl := run_line hx
  have h : (run S x).erase (hi (run S x)) ⊆ edges (run S x) := by
    intro y hy
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    have hlt := lt_of_le_of_ne (le_hi hy') hne
    exact edge_iff.mpr ⟨hy',hl.fills hy' (hi_mem hl.ne) (by omega) (by omega) (by simp)⟩
  have h1 := card_le_card h
  rw [card_erase_of_mem (hi_mem hl.ne)] at h1
  exact le_antisymm (edge_bound _) h1

theorem run_short (hx : x ∈ edges S) (bad : ¬ AP S) :
    (run S x).card < S.card := by
  by_contra! h
  exact bad (eq_of_subset_of_card_le (run_sub S x) h ▸ (run_line hx).ap)

def weight (A S : Block) (x : ℤ) : ℚ :=
  ((S \ run S x).card : ℚ) / (A \ run S x).card

theorem weight_nonneg (A S : Block) (x : ℤ) : 0 ≤ weight A S x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem weight_formula (hs : S ⊆ A) (x : ℤ) : weight A S x =
    ((S.card - (run S x).card : ℕ) : ℚ) / (A.card - (run S x).card : ℕ) := by
  rw [weight,card_sdiff_of_subset (run_sub S x),card_sdiff_of_subset ((run_sub S x).trans hs)]

/-- At a fixed adjacency all the terms outside a run are private.
Even the largest run is disjoint from all of them. -/
theorem edge_space (hf : Good G) (hb : ∀ S ∈ G, S ⊆ A)
    (all : ∀ S ∈ G, x ∈ edges S) (ht : T ∈ G) :
    ∑ S ∈ G, (S \ run S x).card ≤ (A \ run T x).card := by
  have unique : ∀ S ∈ G, ∀ U ∈ G, ∀ z ∈ S \ run S x, z ∈ U → S = U := by
    intro S hs U hu z hz hzu
    obtain ⟨hzs,hn⟩ := mem_sdiff.mp hz
    obtain ⟨h1,h2⟩ := edge_iff.mp (all S hs)
    obtain ⟨h3,h4⟩ := edge_iff.mp (all U hu)
    exact hf.unique hs hu h1 h2 hzs h3 h4 hzu (fun h => hn (mem_filter.mpr ⟨hzs,h⟩))
  apply count_disjoint (fun S => S \ run S x)
  · intro S hs z hz
    refine mem_sdiff.mpr ⟨hb S hs (mem_sdiff.mp hz).1, ?_⟩
    intro hzt
    have he := unique S hs T ht z hz (run_sub T x hzt)
    exact (mem_sdiff.mp hz).2 (he.symm ▸ hzt)
  · exact fun S hs U hu z hz hz' => unique S hs U hu z hz (mem_sdiff.mp hz').1

theorem edge_weight (hf : Good G) (hb : ∀ S ∈ G, S ⊆ A)
    (bad : ∀ S ∈ G, ¬ AP S) (all : ∀ S ∈ G, x ∈ edges S) :
    ∑ S ∈ G, weight A S x ≤ 1 := by
  by_cases hne : G.Nonempty
  · obtain ⟨T,ht,hmax⟩ := exists_max_image G (fun S => (run S x).card) hne
    have hp (S) (hs : S ∈ G) : (0 : ℚ) < (A \ run S x).card := by
      rw [card_sdiff_of_subset ((run_sub S x).trans (hb S hs))]
      exact_mod_cast Nat.sub_pos_of_lt ((run_short (all S hs) (bad S hs)).trans_le
        (card_le_card (hb S hs)))
    apply le_of_mul_le_mul_right _ (hp T ht)
    rw [sum_mul,one_mul]
    refine le_trans (b := ∑ S ∈ G, ((S \ run S x).card : ℚ)) (sum_le_sum ?_) ?_
    · intro S hs
      have hle : ((A \ run T x).card : ℚ) ≤ (A \ run S x).card := by
        rw [card_sdiff_of_subset ((run_sub T x).trans (hb T ht)),
            card_sdiff_of_subset ((run_sub S x).trans (hb S hs))]
        exact_mod_cast Nat.sub_le_sub_left (hmax S hs) A.card
      exact (mul_le_mul_of_nonneg_left hle (weight_nonneg A S x)).trans_eq
        (div_mul_cancel₀ _ (hp S hs).ne')
    · exact_mod_cast edge_space hf hb all ht
  rw [not_nonempty_iff_eq_empty.mp hne]
  simp

/-- Put t = s-r, k = N-s. After clearing denominators the difference
for the long-run alternative is (t-1)((r-2)k-t) at m=s. Here t < k.
This avoids any continuous concavity argument. -/
private theorem long_arithmetic {N s r : ℕ} (hl : m ≤ s) (ht : N + 4 ≤ 2*s)
    (hr : r < s) (large : 2*s < N + r) :
    (m-2)*(N-r) ≤ (r-1)*(s-r)*(N+1-m) := by
  refine (Nat.mul_le_mul_right (N-r) (Nat.sub_le_sub_right hl 2)).trans ?_
  refine le_trans (b := (r-1)*(s-r)*(N+1-s)) ?_
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hl _))
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3 ≤ r by omega)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ s by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show s+b+2 ≤ N by omega)
  rw [show s-2=2+a+b by omega,show N-r=3+2*b+k by omega,show r-1=2+a by omega,
      show s-r=1+b by omega,show N+1-s=3+b+k by omega]
  ring_nf
  omega

/-- Lower cost per row for a board of size N inside [n]. -/
def rate (n N m : ℕ) : ℚ :=
  min (((2*m-n-1 : ℕ) : ℚ) / 2) (((m-2 : ℕ) : ℚ) / (N+1-m : ℕ))

theorem row_weight (hs : S ⊆ A) (hb : A ⊆ board n) (bad : ¬ AP S)
    (hm : m ≤ S.card) (ht : A.card+4 ≤ 2*m) :
    rate n A.card m ≤ ∑ x ∈ edges S, weight A S x := by
  have hsize := card_le_card hs
  by_cases h : ∀ x ∈ edges S, A.card + (run S x).card ≤ 2*S.card
  · refine le_trans (min_le_left ..) ?_
    have he : 2*m-n-1 ≤ (edges S).card := by
      have := edge_lower (hs.trans hb)
      omega
    calc
      _ ≤ ((edges S).card : ℚ) / 2 := by
        have he' : ((2*m-n-1 : ℕ) : ℚ) ≤ (edges S).card := by exact_mod_cast he
        linarith
      _ = ∑ _x ∈ edges S, (1 : ℚ)/2 := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rw [weight_formula hs]
        have h1 := run_short hx bad
        have h2 := h x hx
        have hp : (0:ℚ) < (A.card - (run S x).card : ℕ) := by
          exact_mod_cast (show 0 < A.card - (run S x).card by omega)
        apply (div_le_div_iff₀ (by norm_num) hp).mpr
        rw [one_mul]
        exact_mod_cast (show A.card - (run S x).card ≤ (S.card - (run S x).card)*2 by omega)
  push Not at h
  obtain ⟨x,hx,hlarge⟩ := h
  refine le_trans (min_le_right ..) ?_
  refine le_trans (b := ∑ y ∈ edges (run S x), weight A S y) ?_
    (sum_le_sum_of_subset_of_nonneg (edges_mono (run_sub S x))
      (fun y _ _ => weight_nonneg A S y))
  have he : (∑ y ∈ edges (run S x), weight A S y) =
      ∑ _y ∈ edges (run S x), weight A S x := by
    apply sum_congr rfl
    intro y hy
    rw [weight,weight,same_run hx hy]
  rw [he,sum_const,nsmul_eq_mul,run_edges hx,weight_formula hs,← mul_div_assoc]
  have hr := run_short hx bad
  have hp : (0:ℚ) < (A.card+1-m : ℕ) := by
    exact_mod_cast (show 0 < A.card+1-m by omega)
  have hq : (0:ℚ) < (A.card-(run S x).card : ℕ) := by
    exact_mod_cast (show 0 < A.card-(run S x).card by omega)
  apply (div_le_div_iff₀ hp hq).mpr
  exact_mod_cast long_arithmetic hm (by omega : A.card+4 ≤ 2*S.card) hr hlarge

/-- Double count charges on the actual set of available adjacencies. -/
theorem weighted (hf : Good G) (hb : A ⊆ board n) (sub : ∀ S ∈ G, S ⊆ A)
    (bad : ∀ S ∈ G, ¬ AP S) (hm : ∀ S ∈ G, m ≤ S.card) (ht : A.card+4 ≤ 2*m) :
    (G.card : ℚ) * rate n A.card m ≤ (edges A).card := by
  let f := fun S x => if x ∈ edges S then weight A S x else 0
  have h1 : (G.card : ℚ) * rate n A.card m ≤ ∑ S ∈ G, ∑ x ∈ edges A, f S x := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro S hs
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (edges_mono (sub S hs))]
    exact row_weight (sub S hs) hb (bad S hs) (hm S hs) ht
  have h2 : ∀ x ∈ edges A, ∑ S ∈ G, f S x ≤ 1 := by
    intro x _
    unfold f
    rw [← sum_filter]
    have hsub : G.filter (fun S => x ∈ edges S) ⊆ G := filter_subset ..
    exact edge_weight (hf.sub hsub) (fun S hs => sub S (hsub hs))
      (fun S hs => bad S (hsub hs)) (fun _ hs => (mem_filter.mp hs).2)
  rw [sum_comm] at h1
  have h3 := h1.trans (sum_le_sum h2)
  rwa [sum_const,nsmul_eq_mul,mul_one] at h3

/-- Equation pairs-large. The maximum of the two quotients can use
the number of actual edges instead of the uniform n-2. -/
theorem pairs_large (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hmin : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m) (hm : m < n) :
    let E := (edges ((board n).erase c)).card
    (gaps F c).card ≤ min E (max (2*E / (2*m-n-1)) (E*(n-m) / (m-2))) := by
  let A := (board n).erase c
  have ha : A.card = n-1 := by unfold A; rw [card_erase_of_mem hc,card_board]
  have hg : gaps F c ⊆ avoids F c := filter_subset ..
  have sub : ∀ S ∈ gaps F c, S ⊆ A := by
    intro S hs z hz
    refine mem_erase.mpr ⟨?_,hb (avoids_sub F c (hg hs)) hz⟩
    rintro rfl
    exact (mem_avoids.mp (hg hs)).2 hz
  have hw := weighted (hf.sub (hg.trans (avoids_sub F c))) (erase_subset c (board n)) sub
    (fun _ hs => (mem_crooked.mp hs).2) (fun S hs => hmin S (hg hs))
    (show A.card+4 ≤ 2*m by omega)
  have hpos : (0:ℚ) < (n-m : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hm)
  change ((gaps F c).card : ℚ) * rate n A.card m ≤ (edges A).card at hw
  rw [rate,show A.card+1-m=n-m by omega] at hw
  apply le_min
  · have h₁ : (1:ℚ) ≤ ((2*m-n-1 : ℕ) : ℚ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2),one_mul]
      exact_mod_cast (show 2 ≤ 2*m-n-1 by omega)
    have h₂ : (1:ℚ) ≤ ((m-2 : ℕ) : ℚ) / (n-m : ℕ) := by
      rw [le_div_iff₀ hpos,one_mul]
      exact_mod_cast (show n-m ≤ m-2 by omega)
    have hu := (mul_le_mul_of_nonneg_left (le_min h₁ h₂)
      (Nat.cast_nonneg (α := ℚ) (gaps F c).card)).trans hw
    rw [mul_one] at hu
    exact_mod_cast hu
  · rcases le_total (((2*m-n-1 : ℕ) : ℚ) / 2) (((m-2 : ℕ) : ℚ) / (n-m : ℕ)) with h|h
    · rw [min_eq_left h,← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ) < 2),mul_comm _ 2] at hw
      apply le_trans _ (le_max_left ..)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*m-n-1)).mpr
      exact_mod_cast hw
    · rw [min_eq_right h,← mul_div_assoc,div_le_iff₀ hpos] at hw
      apply le_trans _ (le_max_right ..)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < m-2)).mpr
      exact_mod_cast hw

theorem unit_rate (ht : n+3 ≤ 2*m) (hm : m < n) :
    1 ≤ rate n (n-1) m := by
  rw [rate,show n-1+1-m=n-m by omega]
  apply le_min
  · rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2),one_mul]
    exact_mod_cast (show 2 ≤ 2*m-n-1 by omega)
  · have hp : (0:ℚ) < (n-m : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hm)
    rw [le_div_iff₀ hp,one_mul]
    exact_mod_cast (show n-m ≤ m-2 by omega)

theorem off (hb : Inside n F) (hs : S ∈ avoids F c) : S ⊆ (board n).erase c := by
  intro z hz
  refine mem_erase.mpr ⟨?_,hb (avoids_sub F c hs) hz⟩
  rintro rfl
  exact (mem_avoids.mp hs).2 hz

theorem interval_edges (line : Line A 1) :
    (edges A).card + 1 = A.card := by
  have sub : A.erase (hi A) ⊆ edges A := by
    intro z hz
    obtain ⟨hn,hz'⟩ := mem_erase.mp hz
    have := lt_of_le_of_ne (le_hi hz') hn
    exact edge_iff.mpr ⟨hz',line.fills hz' (hi_mem line.ne) (by omega) (by omega) (by simp)⟩
  have h1 := card_le_card sub
  rw [card_erase_of_mem (hi_mem line.ne)] at h1
  have := card_pos.mpr line.ne
  have := edge_bound A
  omega

/-- An arbitrary pool of edges pays for the rows using only these edges. -/
theorem pool_count (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m)
    (sub : G ⊆ gaps F c) (pool : ∀ S ∈ G, edges S ⊆ B) : G.card ≤ B.card := by
  by_cases he : G.Nonempty
  · let D := (board n).erase c
    have hd : D.card = n-1 := by unfold D; rw [card_erase_of_mem hc,card_board]
    have hg : G ⊆ avoids F c := sub.trans (filter_subset ..)
    have size : ∀ S ∈ G, S ⊆ D := fun _ hs => off hb (hg hs)
    have bad : ∀ S ∈ G, ¬ AP S := fun _ hs => (mem_crooked.mp (sub hs)).2
    have hn : m < n := by
      obtain ⟨S,hs⟩ := he
      have h₁ := hm S (hg hs)
      have h₂ := card_le_card (size S hs)
      have h₃ := mem_board.mp hc
      omega
    let f := fun S x => if x ∈ edges S then weight D S x else 0
    have h1 : ∑ _S ∈ G, (1 : ℚ) ≤ ∑ S ∈ G, ∑ x ∈ B, f S x := by
      apply sum_le_sum
      intro S hs
      unfold f
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (pool S hs)]
      have hlow : 1 ≤ rate n D.card m := hd.symm ▸ unit_rate ht hn
      exact hlow.trans (row_weight (size S hs) (erase_subset c (board n)) (bad S hs)
        (hm S (hg hs)) (by omega))
    have h2 : ∀ x ∈ B, ∑ S ∈ G, f S x ≤ 1 := by
      intro x _
      unfold f
      rw [← sum_filter]
      have hsub : G.filter (fun S => x ∈ edges S) ⊆ G := filter_subset ..
      exact edge_weight ((hf.sub (hg.trans (avoids_sub F c))).sub hsub)
        (fun S hs => size S (hsub hs)) (fun S hs => bad S (hsub hs))
        (fun _ hs => (mem_filter.mp hs).2)
    rw [sum_comm] at h1
    have h3 := h1.trans (sum_le_sum h2)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h3
    exact_mod_cast h3
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

/-- The part of the family with no adjacency inside a specified interval
is paid outside the interval, without any restriction on its traces. -/
theorem no_edge_count (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m)
    (sub : G ⊆ gaps F c) (hA : A ⊆ (board n).erase c) (line : Line A 1)
    (miss : ∀ S ∈ G, ∀ x ∈ edges S, x ∉ edges A) : G.card + A.card ≤ n-1 := by
  have bound : G.card ≤ (edges ((board n).erase c) \ edges A).card := by
    apply pool_count hf hb hc hm ht sub
    intro S hs x hx
    exact mem_sdiff.mpr
      ⟨edges_mono (off hb (mem_crooked.mp (sub hs)).1) hx,miss S hs x hx⟩
  have h1 := card_sdiff_add_card_eq_card (edges_mono hA)
  have h2 := interval_edges line
  have h3 := edge_bound ((board n).erase c)
  rw [card_erase_of_mem hc,card_board] at h3
  have h4 := card_le_card hA
  rw [card_erase_of_mem hc,card_board] at h4
  omega
