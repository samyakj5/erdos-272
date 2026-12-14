module

public import Conjectures.Erdos272.ProbeBudget
public import Conjectures.Erdos272.ProbeTableSolo

/-! Apply the multiplicity bounds to a family without a common point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy slots)
open ShortBound.Probe
variable {a c u : ℤ} {Y : Block} {b₀ : Policy}

set_option maxRecDepth 36000 in
set_option maxHeartbeats 12000000 in
theorem solo_toll : toll policySolo := by unfold toll; decide +kernel

theorem Second.probe_separate (h : Witness F n c B) (r : Second F c u Y) (hn : 1500 ≤ n)
    (hM : n ≤ 1759) (hs : 25*B.card ≤ n) (hk : 2*Y.card < B.card) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.data
  have g : Inputs policySolo n B.card (ordinary F) (gaps F c) a := by
    refine ⟨l,by decide,hn,hM,?_,?_⟩
    · intro t
      have hw := probe_pair (b:=policySolo) (by decide) hn hM t
      have hc : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
      have he := hw.rest h r hc
        (fun _ hs => (mem_avoids.mp (mem_crooked.mp hs).1).2) (by omega)
      have hb : Y.card-1 ≤ B.card/2 := by omega
      have ht := Nat.mul_le_mul_right ((Probe.fee policySolo t)*n) (Nat.pow_le_pow_left hb 2)
      apply he.trans
      simpa [slots,policySolo,mul_assoc] using ht
    exact probe_budget (by decide) hn hM hM solo_toll
  have hw := lone_finish g tableSolo hs h.two (by decide)
  change 4*(gaps F c).card*unit+4*(B.card*n)*unit ≤
    4*84000*n^2 + deficit n (ordinary F)*unit at hw
  have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1656*n^2 :=
    h.regular1500 hn hM
  have hd := h.divide
  have ht := h.tiny_small
  have hr := h.rooted_bound
  have he := sq_base n
  unfold unit at hw
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

theorem Second.probe_tight (h : Witness F n c B) (r : Second F c u Y) (hn : 1500 ≤ n)
    (hM : n ≤ 1759) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ Probe.Covers b₀ k H)
    (ho : b₀.lone = false) (hlo : 1500 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : toll b₀)
    (hs : 25*B.card ≤ n)
    (hc : b₀.cap = 84000 ∨ ∃ P k, 3 ≤ k ∧ k ≤ Y.card ∧
       checkGains k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have g : Inputs b₀ n Y.card (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_⟩
    · intro t
      have pay := probe_pair hlo hlo' hM t
      have he := pay.all h r hk hl (G:=mainRows F Y.card)
        ((filter_subset ..).trans (filter_subset ..))
      simpa only [slots,ho,Bool.false_eq_true,ite_false,mul_assoc] using he
    exact probe_budget hlo hlo' hhi hM hp
  have hw := Probe.finish g tab ho
  have hd := r.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  rcases hc with hc | ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩
  · have ht := h.tiny_small
    have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1656*n^2 := h.regular1500 hn hM
    have h₃ := Nat.mul_le_mul_right n hn
    rw [← sq] at h₃
    rw [hc] at hw
    by_cases hy : 2 < B.card
    · have hey := h.tiny_large hy
      omega
    have hf' : F ⊆ tiny F ∪ regular F ∪ mainRows F Y.card := by
      intro S hs
      by_cases hu : S.card ≤ 2
      · exact mem_union_left _ (mem_union_left _ (mem_tiny.mpr ⟨hs,hu⟩))
      by_cases hp : AP S
      · exact mem_union_left _ (mem_union_right _ (mem_regular.mpr ⟨hs,hp,by omega⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_crooked.mpr ⟨hs,hp⟩,by omega⟩)
    have he' := (card_le_card hf').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
    omega
  have ht := h.tiny_large (by omega)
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

