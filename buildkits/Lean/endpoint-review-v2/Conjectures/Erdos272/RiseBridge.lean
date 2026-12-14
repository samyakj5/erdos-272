module

public import Conjectures.Erdos272.RiseTree
public import Conjectures.Erdos272.GramApply

/-! Application of a table with the refined close-row estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

section
open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid (Policy)
open ShortBound.GramCheck (level level_mono hitPrice)
open ShortBound.RiseCheck
open ShortBound.HitCheck (price slotsPrice)
variable {K : ℕ} {a c u : ℤ} {Y : Block} {b₀ : Policy}


variable {lift : Bool}
theorem Second.rise_extended (h : Witness F n c B) (r : Second F c u Y) (hcase : Gram.Case lift F n Y.card)
    (hn : 150 ≤ n) (hN : 625 ≤ b₀.N)
    (hM : n ≤ 899) (hk : Y.card ≤ B.card) (hl : B.card*b₀.high ≤ Y.card*b₀.ep)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ RiseCheck.Covers lift b₀ k H)
    (ho : b₀.lone = false) (hlo : 150 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : hitToll b₀ K) (hK : level lift Y.card ≤ K)
    (hs : 10000*B.card ≤ 640*n)
    (hr : b₀.high ≤ b₀.ep ∧ b₀.ep ≤ 2*b₀.high ∧ 0 < b₀.high)
    (hc : ∃ P k, 4 ≤ k ∧ k ≤ Y.card ∧
       Gram.checkGain lift k P b₀.N (b₀.M+1-b₀.N) = true ∧ 4*b₀.cap*b₀.M+5200000 ≤ 344000*b₀.M+P*1000 ∧
       86000 ≤ b₀.cap) :
    F.card ≤ szabo n := by
  have hw : B.card ≤ 2*Y.card := by
    apply Nat.le_of_mul_le_mul_right _ hr.2.2
    exact hl.trans ((Nat.mul_le_mul_left _ hr.2.1).trans_eq (by ring))
  have hw' : B.card ≤ Y.card*b₀.ep/b₀.high := (Nat.le_div_iff_mul_le hr.2.2).mpr hl
  have hy := card_pos.mpr (h.good.ne h.many (mem_avoids.mp r.misses).1)
  obtain ⟨a,l⟩ := h.main_data (k:=level lift Y.card)
  have g : Inputs lift b₀ n Y.card (ordinary F) (mainRows F (level lift Y.card)) a := by
    refine ⟨⟨l,hlo,hlo',hhi,?_,?_,?_⟩,hN,?_,?_⟩
    · intro t i hi
      have pay := reach_pair hlo hlo' (by omega) t
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      have he := PairRay.DescentArm.all1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) hi
      have ht := PairRay.DescentArm.twins1319 pay h r hsub hk hw (by omega)
        (by omega : 0 < b₀.N) hlo' (by omega) (by omega : i-1 < Y.card)
      simp only [slotsPrice,price,ho,Bool.false_eq_true,ite_false,min_mul_of_nonneg _ _ (Nat.zero_le n)]
      exact le_min he (ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.add_le_add_left hw' _))))
    · intro k H t Δ hi hH hk₀ ht ht' hk' hu
      have hdata : Data n (level lift k) (ordinary F) (mainRows F (level lift Y.card)) a :=
        { l with big := fun _ hs => (level_mono lift hi).trans (l.big hs) }
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact Maple.gram_count hcase h r hsub hdata hi hH hk₀ hk hw (by omega)
        hlo hlo' hhi hM hr.2.2 hl ht ht' hk' hu
    · exact fun _ hk' => PairRay.RankPrime.budget (by omega : 0 < b₀.N) hlo' hhi (hk'.trans hK) hp
    · intro k H t hH hK ht ht'
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ⟨c,fun _ hx he => ShortBound.Dawn.limit_point h r hsub hx he
        (fun _ hs => l.crooked hs) ht ht' hH hK (by omega) hlo' hhi hM⟩
    · intro k H t Δ α β σ hR hband hi hH hk₀ hk₆ ht ht' hk' hu
      have hdata : Data n (level lift k) (ordinary F) (mainRows F (level lift Y.card)) a :=
        { l with big := fun _ hs => (level_mono lift hi).trans (l.big hs) }
      have hsub : mainRows F (level lift Y.card) ⊆ F := (filter_subset ..).trans (filter_subset ..)
      exact ShortBound.Rise.gram_count hR hN hband hcase h r hsub hdata hi hH hk₀ hk₆ hk hw (by omega)
        hlo hlo' hhi hM hr.2.2 hl ht ht' hk' hu
  have hw := RiseCheck.finish g tab ho
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  obtain ⟨P,k,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have ha := r.gram_large h hcase hk h₃ h₄ h₅ hlo' (by omega)
  have hc : 4*b₀.cap*n + 5200000 ≤ 344000*n + P*1000 := by
    nlinarith only [h₆,Nat.mul_le_mul h₇ hhi,hhi,h₇,Nat.mul_le_mul_left b₀.cap hhi,
      Nat.mul_le_mul_left (b₀.M-n) h₇,Nat.sub_add_cancel hhi,congrArg (fun x => b₀.cap*x) (Nat.sub_add_cancel hhi)]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*b₀.cap),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end WorstPoint
end

namespace ShortBound.RiseBridgeCheck
open RiseCheck (Covers entry ChainAt)
open Mid (Policy Step)
open GramCheck (level)
open WorstPoint
variable {lift : Bool} {b : Policy} {k H d l t r N M u p P : ℕ}

def Section (lift : Bool) (N M k H : ℕ) :=
  ∀ {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}, Witness F n c B → Second F c x Y →
    Gram.Case lift F n Y.card → Y.card ≤ B.card → B.card*5 ≤ Y.card*8 →
    10000*B.card ≤ 640*n → N ≤ n → n ≤ M → k ≤ Y.card → Y.card ≤ H → F.card ≤ szabo n

theorem section_of (hv : Covers lift ⟨N,M,8,5,p,u,false⟩ k H)
    (hp : hitToll ⟨N,M,8,5,p,u,false⟩ (level lift H))
    (hg : Gram.checkGain lift k P N (M+1-N) = true)
    (hc : 4*u*M+5200000 ≤ 344000*M+P*1000 ∧ 86000 ≤ u)
    (hj : 4 ≤ k ∧ 625 ≤ N ∧ M ≤ 899) : Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  exact r.rise_extended (b₀:=⟨N,M,8,5,p,u,false⟩) h hcase (by omega) hj.2.1 (by omega) hk hl
    ⟨k,H,hy,hY,hv⟩ rfl (show 150 ≤ N by omega) hlo hhi hp (GramCheck.level_mono lift hY) hs (by decide : (5:ℕ) ≤ 8 ∧ 8 ≤ 2*5 ∧ 0 < (5:ℕ))
    ⟨P,k,hj.1,hy,hg,hc⟩

theorem joinN (hp : Section lift N d k H) (hq : Section lift (d+1) M k H) :
    Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  by_cases he : n ≤ d
  · exact hp h r hcase hk hl hs hlo he hy hY
  exact hq h r hcase hk hl hs (by omega) hhi hy hY

theorem joinK (hp : Section lift N M k d) (hq : Section lift N M (d+1) H) :
    Section lift N M k H := by
  intro n F c x B Y h r hcase hk hl hs hlo hhi hy hY
  by_cases he : Y.card ≤ d
  · exact hp h r hcase hk hl hs hlo hhi hy he
  exact hq h r hcase hk hl hs hlo hhi (by omega) hY

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k24h26 : Mid.Policy := ⟨632, 689, 8, 5, 12682, 101124, false⟩

private theorem gainW632k24h26 : WorstPoint.Gram.checkGain false 24 46884 632 58 = true := by
  decide +kernel

private theorem tollW632k24h26 : WorstPoint.hitToll policyW632k24h26 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k24h26_0 : entry false policyW632k24h26 24 26 254000 171773 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_1 : entry false policyW632k24h26 24 26 171773 155085 5 1661022 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_2 : entry false policyW632k24h26 24 26 155085 138525 5 1578434 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_3 : entry false policyW632k24h26 24 26 138525 120919 5 1491958 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_4 : entry false policyW632k24h26 24 26 120919 96136 5 1394138 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_5 : entry false policyW632k24h26 24 26 96136 62648 5 1243434 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_6 : entry false policyW632k24h26 24 26 62648 23354 5 1004384 0 1000000 = true := by
  decide +kernel

private theorem partW632k24h26_7 : entry false policyW632k24h26 24 26 23354 0 2 614482 0 1000000 = true := by
  decide +kernel

private theorem coverW632k24h26 : Covers false policyW632k24h26 24 26 :=
  ChainAt.cons partW632k24h26_0 (ChainAt.cons partW632k24h26_1 (ChainAt.cons partW632k24h26_2 (ChainAt.cons partW632k24h26_3 (ChainAt.cons partW632k24h26_4 (ChainAt.cons partW632k24h26_5 (ChainAt.cons partW632k24h26_6 (ChainAt.endAt partW632k24h26_7)))))))

theorem rangeW632k24h26 : Section false 632 689 24 26 :=
  section_of (p:=12682) (u:=101124) (P:=46884) coverW632k24h26 tollW632k24h26 gainW632k24h26
    (by decide) (by decide)



set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k27h31 : Mid.Policy := ⟨632, 689, 8, 5, 13845, 101974, false⟩

private theorem gainW632k27h31 : WorstPoint.Gram.checkGain false 27 49227 632 58 = true := by
  decide +kernel

private theorem tollW632k27h31 : WorstPoint.hitToll policyW632k27h31 31 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k27h31_0 : entry false policyW632k27h31 27 31 254000 135372 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_1 : entry false policyW632k27h31 27 31 135372 95192 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_2 : entry false policyW632k27h31 27 31 95192 49739 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_3 : entry false policyW632k27h31 27 31 49739 1973 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_4 : entry false policyW632k27h31 27 31 1973 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverW632k27h31 : Covers false policyW632k27h31 27 31 :=
  ChainAt.cons partW632k27h31_0 (ChainAt.cons partW632k27h31_1 (ChainAt.cons partW632k27h31_2 (ChainAt.cons partW632k27h31_3 (ChainAt.endAt partW632k27h31_4))))

theorem rangeW632k27h31 : Section false 632 689 27 31 :=
  section_of (p:=13845) (u:=101974) (P:=49227) coverW632k27h31 tollW632k27h31 gainW632k27h31
    (by decide) (by decide)



set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k32h44 : Mid.Policy := ⟨632, 689, 8, 5, 15974, 102046, false⟩

private theorem gainW632k32h44 : WorstPoint.Gram.checkGain false 32 49424 632 58 = true := by
  decide +kernel

private theorem tollW632k32h44 : WorstPoint.hitToll policyW632k32h44 44 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k32h44_0 : entry false policyW632k32h44 32 44 254000 93971 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k32h44_1 : entry false policyW632k32h44 32 44 93971 22976 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k32h44_2 : entry false policyW632k32h44 32 44 22976 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW632k32h44 : Covers false policyW632k32h44 32 44 :=
  ChainAt.cons partW632k32h44_0 (ChainAt.cons partW632k32h44_1 (ChainAt.endAt partW632k32h44_2))

theorem rangeW632k32h44 : Section false 632 689 32 44 :=
  section_of (p:=15974) (u:=102046) (P:=49424) coverW632k32h44 tollW632k32h44 gainW632k32h44
    (by decide) (by decide)



set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k23h26 : Mid.Policy := ⟨632, 689, 8, 5, 12997, 105616, false⟩

private theorem gainS632k23h26 : WorstPoint.Gram.checkGain true 23 59263 632 58 = true := by
  decide +kernel

private theorem tollS632k23h26 : WorstPoint.hitToll policyS632k23h26 27 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k23h26_0 : entry true policyS632k23h26 23 26 254000 167767 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_1 : entry true policyS632k23h26 23 26 167767 147309 5 1641576 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_2 : entry true policyS632k23h26 23 26 147309 126261 5 1538436 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_3 : entry true policyS632k23h26 23 26 126261 103681 5 1424530 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_4 : entry true policyS632k23h26 23 26 103681 67218 5 1291182 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_5 : entry true policyS632k23h26 23 26 67218 24819 5 1040258 0 1000000 = true := by
  decide +kernel

private theorem partS632k23h26_6 : entry true policyS632k23h26 23 26 24819 0 2 633362 0 1000000 = true := by
  decide +kernel

private theorem coverS632k23h26 : Covers true policyS632k23h26 23 26 :=
  ChainAt.cons partS632k23h26_0 (ChainAt.cons partS632k23h26_1 (ChainAt.cons partS632k23h26_2 (ChainAt.cons partS632k23h26_3 (ChainAt.cons partS632k23h26_4 (ChainAt.cons partS632k23h26_5 (ChainAt.endAt partS632k23h26_6))))))

theorem rangeS632k23h26 : Section true 632 689 23 26 :=
  section_of (p:=12997) (u:=105616) (P:=59263) coverS632k23h26 tollS632k23h26 gainS632k23h26
    (by decide) (by decide)



set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k27h31 : Mid.Policy := ⟨632, 689, 8, 5, 13988, 109488, false⟩

private theorem gainS632k27h31 : WorstPoint.Gram.checkGain true 27 69933 632 58 = true := by
  decide +kernel

private theorem tollS632k27h31 : WorstPoint.hitToll policyS632k27h31 32 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k27h31_0 : entry true policyS632k27h31 27 31 254000 117600 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k27h31_1 : entry true policyS632k27h31 27 31 117600 57337 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k27h31_2 : entry true policyS632k27h31 27 31 57337 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverS632k27h31 : Covers true policyS632k27h31 27 31 :=
  ChainAt.cons partS632k27h31_0 (ChainAt.cons partS632k27h31_1 (ChainAt.endAt partS632k27h31_2))

theorem rangeS632k27h31 : Section true 632 689 27 31 :=
  section_of (p:=13988) (u:=109488) (P:=69933) coverS632k27h31 tollS632k27h31 gainS632k27h31
    (by decide) (by decide)



set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k32h44 : Mid.Policy := ⟨632, 689, 8, 5, 16189, 114222, false⟩

private theorem gainS632k32h44 : WorstPoint.Gram.checkGain true 32 82982 632 58 = true := by
  decide +kernel

private theorem tollS632k32h44 : WorstPoint.hitToll policyS632k32h44 45 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k32h44_0 : entry true policyS632k32h44 32 44 254000 75560 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS632k32h44_1 : entry true policyS632k32h44 32 44 75560 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverS632k32h44 : Covers true policyS632k32h44 32 44 :=
  ChainAt.cons partS632k32h44_0 (ChainAt.endAt partS632k32h44_1)

theorem rangeS632k32h44 : Section true 632 689 32 44 :=
  section_of (p:=16189) (u:=114222) (P:=82982) coverS632k32h44 tollS632k32h44 gainS632k32h44
    (by decide) (by decide)


theorem extendedWide : Section false 632 689 24 44 :=
  joinK (d:=26) rangeW632k24h26 (joinK (d:=31) rangeW632k27h31 rangeW632k32h44)

theorem extendedSparse : Section true 632 689 23 44 :=
  joinK (d:=26) rangeS632k23h26 (joinK (d:=31) rangeS632k27h31 rangeS632k32h44)

end ShortBound.RiseBridgeCheck

theorem WorstPoint.Second.rise_bridge {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (r : WorstPoint.Second F c x Y)
    (hn : 632 ≤ n) (hM : n ≤ 689) (hk : Y.card ≤ B.card) (hl : B.card*5 ≤ Y.card*8)
    (hs : 10000*B.card ≤ 640*n) (hout : 3*n < 50*B.card) : F.card ≤ szabo n := by
  rcases WorstPoint.Gram.split h r (by omega) (by omega) with ha|ha
  · exact ShortBound.RiseBridgeCheck.extendedWide h r ha hk hl hs hn hM (by omega) (by omega)
  exact ShortBound.RiseBridgeCheck.extendedSparse h r ha hk hl hs hn hM (by omega) (by omega)
end
end Conjectures.Erdos272
