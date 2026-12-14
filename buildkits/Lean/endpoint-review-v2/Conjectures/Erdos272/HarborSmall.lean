module

public import Conjectures.Erdos272.HitApply
public import Conjectures.Erdos272.DescentReg

/-! The smallest witness sizes use a single pair bound. -/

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
open ShortBound.HitCheck
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


def harborCheckBase (k c N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 =>
      let n := N+j
      decide (1000*regularCap n k + c*n ≤ 1672*n^2) && harborCheckBase k c N j

theorem harborBase_sound {j k c N n : ℕ} (hc : harborCheckBase k c N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    1000*regularCap n k + c*n ≤ 1672*n^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [harborCheckBase,Bool.and_eq_true] at hc
    rcases eq_or_lt_of_le (by omega : n ≤ N+j) with he|he
    · subst n
      exact of_decide_eq_true hc.1
    exact ih hc.2 he

set_option maxRecDepth 80000 in
set_option maxHeartbeats 42000000 in
theorem harbor_regular_check : harborCheckBase 3 0 400 50 = true := by decide +kernel



theorem Witness.harbor_regular (w : Witness F n c B) (hn : 400 ≤ n) (hu : n ≤ 449) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1672*n^2 := by
  have hs := w.bare_mill_cap
  have hv := harborBase_sound harbor_regular_check hn (by omega)
  omega


theorem Witness.harbor_tiny (h : Witness F n c B) (hn : 400 ≤ n) (hs : 10000*B.card ≤ 640*n) :
    10000*(tiny F).card ≤ 640*n := by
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

theorem Second.harbor_tight_small (h : Witness F n c B) (r : Second F c u Y) (hn : 400 ≤ n)
    (hM : n ≤ 449) (hk : Y.card ≤ B.card) (hl : B.card*b₀.high ≤ Y.card*b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ HitCheck.Covers b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : hitToll b₀ K) (hK : Y.card ≤ K)
    (hs : 10000*B.card ≤ 640*n)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : b₀.cap ≤ 74000) :
    F.card ≤ szabo n := by
  have hw : B.card ≤ 2*Y.card := by
    apply Nat.le_of_mul_le_mul_right _ hr.2.2
    exact hl.trans ((Nat.mul_le_mul_left _ hr.2.1).trans_eq (by ring))
  have hw' : B.card ≤ Y.card*b₀.ep/b₀.high := (Nat.le_div_iff_mul_le hr.2.2).mpr hl
  have hy := card_pos.mpr (h.good.ne h.many (mem_avoids.mp r.misses).1)
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have g : Inputs b₀ n Y.card (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have he := PairRay.DescentArm.all1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) hi
      have ht := PairRay.DescentArm.twins1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) (by omega : i-1 < Y.card)
      simp only [slotsPrice,price,ho,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ (Nat.zero_le n)]
      exact le_min he (ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw' _))))
    · intro _ k H t Δ hi hH ht ht' hk' hu
      have hk₀ : Data n k (ordinary F) (mainRows F Y.card) a :=
        { l with big := fun _ hs => hi.trans (l.big hs) }
      have hsub : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact PairRay.Hit.twin_count h r hsub hk₀ hi hH hk hw (by omega)
        hlo hlo' hhi (by omega) hr.2.2 hl ht ht' hk' hu
    · intro hb
      simp [ho] at hb
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hw := HitCheck.finish g tab ho
  have hd := r.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo

  have ht := h.harbor_tiny hn hs
  have ha := h.harbor_regular hn (by omega)
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  have hc' := Nat.mul_le_mul_right (n^2) hc
  rw [mul_assoc 4 b₀.cap] at hw
  omega

def harborSmallPolicy : Mid.Policy := ⟨400,449,2,1,20000,74000,false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem harborSmallCover : HitCheck.Covers harborSmallPolicy 2 5 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem harborSmallToll : hitToll harborSmallPolicy 5 := by
  unfold hitToll
  decide +kernel

theorem Second.harbor_small {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : Witness F n c B) (r : Second F c x Y)
    (hn : 400 ≤ n) (hM : n ≤ 449) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (hs : 10000*B.card ≤ 640*n) (hY : 2 ≤ Y.card) (hY' : Y.card ≤ 5) : F.card ≤ szabo n :=
  r.harbor_tight_small (b₀:=harborSmallPolicy) h (by omega) (by omega) hk (by omega : B.card * 1 ≤ Y.card * 2) ⟨2,5,hY,hY',harborSmallCover⟩
    rfl (by decide) hn hM harborSmallToll hY' hs (by decide) (by decide)
end WorstPoint

end
end Conjectures.Erdos272
