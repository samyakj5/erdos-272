module

public import Conjectures.Erdos272.PlushLone

/-! Price a second avoider on the shorter boards. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy)
open ShortBound.CoveCheck
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


theorem Witness.acorn_tiny (h : Witness F n c B) (hn : 632 ≤ n) (hs : 50*B.card ≤ 3*n) :
    50*(tiny F).card ≤ 3*n := by
  by_cases he : 2 < B.card
  · have := h.tiny_large he
    omega
  have hv : (tiny F).card ≤ 2*B.card := by
    by_cases ht : (tiny F).Nonempty
    · obtain ⟨S,hS⟩ := ht
      obtain ⟨hS,hS'⟩ := mem_tiny.mp hS
      apply le_trans _ (Nat.mul_le_mul_right _ hS')
      apply count_cover_le (fun c => tiny (through F c))
      · intro T hT
        obtain ⟨hT,hT'⟩ := mem_tiny.mp hT
        obtain ⟨x,hx,hy⟩ := h.good.hits hS hT (h.good.ne h.many hS)
        exact ⟨x,hx,mem_tiny.mpr ⟨mem_through.mpr ⟨hT,hy⟩,hT'⟩⟩
      intro x _
      obtain ⟨T,hT,hx,hL⟩ := h.others x
      have hu : available F x n ⊆ T :=
        fun _ hz => (mem_available.mp hz).2 T (mem_avoids.mpr ⟨hT,hx⟩)
      exact (tiny_count h.good h.inside (through_sub F x) (star_through F x)).trans
        ((card_le_card hu).trans hL)
    simp [not_nonempty_iff_eq_empty.mp ht]
  omega

theorem Second.acorn_cell (h : Witness F n c B) (r : Second F c u Y) (hn : 632 ≤ n)
    (hu : n ≤ 999) (hk : Y.card*b₀.ep < B.card*b₀.high) (hs : 50*B.card ≤ 3*n)
    (tab : ∃ k H, k ≤ B.card ∧ B.card ≤ H ∧ CoveCheck.Covers b₀ k H) (ho : b₀.lone = true) (hlo : 150 ≤ b₀.N)
    (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M) (hp : hitToll b₀ K) (hK : B.card ≤ K)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : 60000 ≤ b₀.cap ∧ b₀.cap ≤ 83500) : F.card ≤ szabo n := by
  have hp' : 0 < b₀.ep := by omega
  have hw := Nat.mul_le_mul_left B.card hr.1
  have hlt : Y.card < B.card := Nat.lt_of_mul_lt_mul_right (hk.trans_le hw)
  have hy : Y.card-1 ≤ width b₀ B.card :=
    Nat.sub_le_sub_right ((Nat.le_div_iff_mul_le hp').mpr (by omega)) _
  have hv : width b₀ B.card ≤ B.card := by
    unfold width
    apply le_trans (Nat.sub_le ..)
    apply Nat.le_of_mul_le_mul_right _ hp'
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le ..).trans hw)
  obtain ⟨a,l⟩ := h.data
  have g : Inputs b₀ n B.card (ordinary F) (gaps F c) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      have he := PairRay.DescentArm.rest1319 pay h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hlt
        hy (by omega) (by omega : 0 < b₀.N) hlo' (by omega) (width_mono b₀ hi)
      simpa only [slotsPrice,price,ho,ite_true] using he
    · intro hb
      simp [ho] at hb
    · intro _ k H t Δ hi hH hwi ht ht' hk' hΔ
      have hk₀ : Data n k (ordinary F) (gaps F c) a :=
        { l with big := fun _ hs => hi.trans (l.big hs) }
      have hsub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      exact Cedar.lone_count_upper h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hk₀ hlt hy
        (by omega) hwi (width_mono b₀ hi) (width_mono b₀ hH)
        hlo hlo' hhi (by omega) ht ht' hk' hΔ
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hq := lone_cell g tab hs hc.1
  rw [ite_eq_left ho] at hq
  have ha := h.regular632 hn hu
  have hd := h.divide
  have ht := h.acorn_tiny hn hs
  have hr' := h.rooted_bound
  have he := sq_base n
  have hc' := Nat.mul_le_mul_right (n^2) hc.2
  unfold unit at hq
  rw [mul_assoc 4 b₀.cap] at hq
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

theorem Second.acorn_plus {v N p j : ℕ} (h : Witness F n c B) (r : Second F c u Y) (hn : 632 ≤ n)
    (hu : n ≤ 1319) (hk : Y.card*b₀.ep < B.card*b₀.high) (hs : 50*B.card ≤ 3*n)
    (tab : ∃ k H, k ≤ B.card ∧ B.card ≤ H ∧ CoveCheck.Covers b₀ k H) (ho : b₀.lone = true) (hlo : 150 ≤ b₀.N)
    (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M) (hp : hitToll b₀ K) (hK : B.card ≤ K)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hsv : savedWidth v N p j = true) (hc : 60000 ≤ b₀.cap ∧ b₀.cap ≤ p)
    (hLB : N ≤ n) (hUB : n < N+j) (hvv : 3 ≤ v) (hvy : v ≤ Y.card) : F.card ≤ szabo n := by
  have hp' : 0 < b₀.ep := by omega
  have hw := Nat.mul_le_mul_left B.card hr.1
  have hlt : Y.card < B.card := Nat.lt_of_mul_lt_mul_right (hk.trans_le hw)
  have hy : Y.card-1 ≤ width b₀ B.card :=
    Nat.sub_le_sub_right ((Nat.le_div_iff_mul_le hp').mpr (by omega)) _
  have hv : width b₀ B.card ≤ B.card := by
    unfold width
    apply le_trans (Nat.sub_le ..)
    apply Nat.le_of_mul_le_mul_right _ hp'
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le ..).trans hw)
  obtain ⟨a,l⟩ := h.data
  have g : Inputs b₀ n B.card (ordinary F) (gaps F c) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      have he := PairRay.DescentArm.rest1319 pay h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hlt
        hy (by omega) (by omega : 0 < b₀.N) hlo' hu (width_mono b₀ hi)
      simpa only [slotsPrice,price,ho,ite_true] using he
    · intro hb
      simp [ho] at hb
    · intro _ k H t Δ hi hH hwi ht ht' hk' hΔ
      have hk₀ : Data n k (ordinary F) (gaps F c) a :=
        { l with big := fun _ hs => hi.trans (l.big hs) }
      have hsub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      exact Cedar.lone_count_upper h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hk₀ hlt hy
        (by omega) hwi (width_mono b₀ hi) (width_mono b₀ hH)
        hlo hlo' hhi hu ht ht' hk' hΔ
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hq := lone_cell g tab hs hc.1
  rw [ite_eq_left ho] at hq
  have ha := r.regular_cap h (by omega : 2 ≤ v) hvy hlt.le
  have hd := h.divide
  have ht := r.hit_pair_tiny h hlt.le (hvv.trans hvy)
  have hr' := h.rooted_bound
  have hv' := savedWidth_sound hsv hLB hUB
  have hc' := Nat.mul_le_mul_right (n^2) hc.2
  unfold unit at hq
  rw [mul_assoc 4 b₀.cap] at hq
  rw [mul_assoc 4 p] at hv'
  omega

end WorstPoint
end
end Conjectures.Erdos272


