module

public import Conjectures.Erdos272.HitApply
public import Conjectures.Erdos272.CoveCheck

/-! A separate rank estimate for each interval of witness sizes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.CoveCheck
open Holes
open Mid (Policy Step)
variable {a : ℤ} {H r Δ X low τ : ℕ} {C : ℕ → ℕ} {b₀ : Policy}

theorem lone_cell (l : Inputs b₀ n h A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b₀ k H)
    (hs : 50*h ≤ 3*n) (hp : 60000 ≤ b₀.cap) :
    4*G.card*unit + 4*(if b₀.lone then h*n else 0)*unit ≤
      4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,hc⟩ := ht
  obtain ⟨rs,hr⟩ := hc
  obtain ⟨j,hj,hj'⟩ := rows l (ceiling (l.start.trans l.boardLo) A) hk hH hr
  have h₁ : reserveRoot b₀ H ≤ 60000 := by
    unfold reserveRoot
    split
    · exact min_le_left ..
    omega
  have hn : 0 < b₀.N := by have := l.start; omega
  have h₂ : (if b₀.lone then h*n else 0)*unit ≤ reserveRoot b₀ H*n^2 := by
    unfold reserveRoot
    split
    · have h0 : h*unit ≤ 60000*n := by unfold unit; omega
      have hv := (Nat.mul_le_mul_right unit hH).trans
        ((up_ge hn).trans (Nat.mul_le_mul_left _ l.boardLo))
      have hw : h*unit ≤ min 60000 (up (H*unit) b₀.N)*n := by
        rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
        exact le_min h0 hv
      nlinarith only [Nat.mul_le_mul_right n hw]
    simp
  have h₃ : room b₀ H j + reserveRoot b₀ H = b₀.cap + j := by unfold room; omega
  nlinarith only [hj,hj',h₂,congrArg (fun m => m*n^2) h₃]


end ShortBound.CoveCheck

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy)
open ShortBound.CoveCheck
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


theorem Second.cove_cell (h : Witness F n c B) (r : Second F c u Y) (hn : 740 ≤ n)
    (hu : n ≤ 1319) (hk : Y.card*b₀.ep < B.card*b₀.high) (hs : 50*B.card ≤ 3*n)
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
  have ha := h.hit_regular hn hu
  have hd := h.divide
  have ht := h.hit_tiny hn hs
  have hr' := h.rooted_bound
  have he := sq_base n
  have hc' := Nat.mul_le_mul_right (n^2) hc.2
  unfold unit at hq
  rw [mul_assoc 4 b₀.cap] at hq
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

end WorstPoint
end
end Conjectures.Erdos272


