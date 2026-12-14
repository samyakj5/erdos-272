module

public import Conjectures.Erdos272.CoveSolo

/-! An intermediate-size second avoider saves an entire layer of short regular progressions. -/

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


def savedWidth (v N p : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let m := N+j
      decide (4*p*m^2 + 1000000*regularCap m v + 4000000 ≤ 4000000*szabo m) &&
      savedWidth v N p j

theorem savedWidth_sound {v N p j : ℕ} (ht : savedWidth v N p j = true)
    (hl : N ≤ n) (hu : n < N+j) :
    4*p*n^2 + 1000000*regularCap n v + 4000000 ≤ 4000000*szabo n := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [savedWidth,Bool.and_eq_true] at ht
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true ht.1
    exact ih ht.2 he

set_option maxRecDepth 36000 in
set_option maxHeartbeats 36000000 in
theorem saved850 : savedWidth 14 850 94400 50 = true := by decide +kernel

theorem Second.plush_cell {v N p j : ℕ} (h : Witness F n c B) (r : Second F c u Y) (hn : 740 ≤ n)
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

