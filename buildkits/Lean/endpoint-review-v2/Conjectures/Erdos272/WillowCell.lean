module

public import Conjectures.Erdos272.WillowWidth

/-! Keep the discrete cost of the first missed set when charging the second one. -/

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


theorem Second.willow {v N p j W : ℕ} (h : Witness F n c B) (r : Second F c u Y)
    (hu : n ≤ 1319) (hs : 2*B.card ≤ n) (hk : Y.card*b₀.ep < B.card*b₀.high)
    (tab : CoveCheck.Covers b₀ K K) (ho : b₀.lone = true) (hlo : 150 ≤ b₀.N)
    (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M) (hp : hitToll b₀ K) (hK : B.card = K)
    (hr : b₀.high ≤ b₀.ep ∧ 0 < b₀.high)
    (hsv : orbitCheck v N p K W j = true) (hc : b₀.cap ≤ p+reserveRoot b₀ K)
    (hLB : N = n) (hUB : n ≤ W*j) (hvv : 3 ≤ v) (hvy : v ≤ Y.card) : F.card ≤ szabo n := by
  subst K N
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
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi hk' hp
  obtain ⟨rs,hr₀⟩ := tab
  obtain ⟨i,hi,hi'⟩ := rows g (ceiling (hlo.trans hlo') (ordinary F)) le_rfl le_rfl hr₀
  have hq : room b₀ B.card i ≤ p+i := by unfold room; omega
  have hau := hi.trans (Nat.mul_le_mul_right (n^2) hq)
  rw [add_mul] at hau
  rw [mul_assoc 4 i] at hi'

  have hd := h.divide
  have ht := r.hit_pair_tiny h hlt.le (hvv.trans hvy)
  have hr' := PairRay.rooted h.good h.inside h.point h.misses
  have hv' := orbitCheck_sound h r (by omega : 2 ≤ v) hvy hlt.le hsv (by have := mem_board.mp h.point; omega)
  unfold unit at hau hi'
  rw [mul_assoc 4 p] at hv'
  omega

end WorstPoint
end
end Conjectures.Erdos272


