module

public import Conjectures.Erdos272.HitCheck
public import Conjectures.Erdos272.DescentReg

/-! Apply the two-witness bound with the optional core surcharge and rank-restricted moments. -/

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


def hitToll (b : Policy) (K : ℕ) : Prop :=
  PairRay.RankPrime.toll b.N b.M K b.M ≤ b.pt*b.N

theorem Witness.hit_regular (h : Witness F n c B) (hn : 740 ≤ n) (hu : n ≤ 1319) :
    4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1664*n^2 := by
  by_cases h' : n ≤ 999
  · exact h.regular632 (by omega) h'
  exact h.regular1000 (by omega) (by omega)

theorem Witness.hit_tiny (h : Witness F n c B) (hn : 740 ≤ n) (hs : 50*B.card ≤ 3*n) :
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

theorem Second.hit_pair_tiny (h : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (hl : 3 ≤ Y.card) : (tiny F).card ≤ 1 := by
  have hu : tiny F ⊆ ({({c,u} : Block)} : Family) := by
    intro S hg
    obtain ⟨hs,hc⟩ := mem_tiny.mp hg
    have hc' : c ∈ S := by
      by_contra hin
      have := h.lower _ (mem_avoids.mpr ⟨hs,hin⟩)
      omega
    have hu' : u ∈ S := by
      by_contra hin
      have := r.lower _ (mem_avoids.mpr ⟨hs,hin⟩)
      omega
    have he : ({c,u} : Block) ⊆ S := insert_subset hc' (singleton_subset_iff.mpr hu')
    exact mem_singleton.mpr (eq_of_subset_of_card_le he (by simpa [r.diff] using hc)).symm
  exact (card_le_card hu).trans_eq (card_singleton _)

theorem Second.hit_lone (h : Witness F n c B) (r : Second F c u Y) (hn : 740 ≤ n)
    (hu : n ≤ 1319) (hk : Y.card*b₀.ep < B.card*b₀.high) (hs : 50*B.card ≤ 3*n)
    (tab : Table b₀ 2 (3*b₀.M/50)) (ho : b₀.lone = true) (hlo : 150 ≤ b₀.N)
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
      exact PairRay.Hit.lone_count_upper h r hsub
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) hk₀ hlt hy
        (by omega) hwi (width_mono b₀ hi) (width_mono b₀ hH)
        hlo hlo' hhi hu ht ht' hk' hΔ
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hq := lone_finish g tab hs h.two hc.1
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

theorem Second.hit_tight (h : Witness F n c B) (r : Second F c u Y) (hn : 740 ≤ n)
    (hM : n ≤ 1319) (hk : Y.card ≤ B.card) (hl : B.card*b₀.high ≤ Y.card*b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ HitCheck.Covers b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : hitToll b₀ K) (hK : Y.card ≤ K)
    (hs : 50*B.card ≤ 3*n)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : b₀.cap ≤ 82200 ∨ ∃ P k, 3 ≤ k ∧ k ≤ Y.card ∧
       checkGains k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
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
        (by omega : 0 < b₀.N) hlo' hM hi
      have ht := PairRay.DescentArm.twins1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' hM (by omega : i-1 < Y.card)
      simp only [slotsPrice,price,ho,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ (Nat.zero_le n)]
      exact le_min he (ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw' _))))
    · intro _ k H t Δ hi hH ht ht' hk' hu
      have hk₀ : Data n k (ordinary F) (mainRows F Y.card) a :=
        { l with big := fun _ hs => hi.trans (l.big hs) }
      have hsub : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact PairRay.Hit.twin_count h r hsub hk₀ hi hH hk hw (by omega)
        hlo hlo' hhi hM hr.2.2 hl ht ht' hk' hu
    · intro hb
      simp [ho] at hb
    exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
  have hw := HitCheck.finish g tab ho
  have hd := r.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  rcases hc with hc | ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩
  · have ht := h.hit_tiny hn hs
    have ha := h.hit_regular hn hM
    have h₃ := Nat.mul_le_mul_right n hn
    rw [← sq] at h₃
    have hc' := Nat.mul_le_mul_right (n^2) hc
    rw [mul_assoc 4 b₀.cap] at hw
    omega
  have ht := r.hit_pair_tiny h hk (h₃.trans h₄)
  have ha := r.regular_gain h h₅ hlo' (by omega) (by omega) h₄ hk
  have hc : 4*b₀.cap*n + 5200000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint

end
end Conjectures.Erdos272
