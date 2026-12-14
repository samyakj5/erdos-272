module

public import Conjectures.Erdos272.RiseJoint

/-! Expand interval endpoints to the boundary of the ordinary region. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Rise
open Holes
open Pine (inset inset_iff expand Gap)
set_option maxRecDepth 15000
variable {n r Δ u : ℕ} {a : ℤ} {A : Family} {p q : Pair}

private theorem strips (ha : a ∈ board n) (hr : 2*r ≤ n) :
    (inset n 0 a).card + r*r ≤ (inset n r a).card + r*(n+1) := by
  let L := (a:ℤ).toNat
  let R := ((n:ℤ)-a+1).toNat
  obtain ⟨h₁,h₂⟩ := mem_board.mp ha
  have hh : L+R=n+1 := by unfold L R; omega
  have size (i : ℕ) : (inset n i a).card = (L-i)*(R-i) := by
    have he : inset n i a = (Icc (1+(i:ℤ)) a) ×ˢ (Icc a (n-i:ℤ)) := by
      ext x
      rw [inset_iff,mem_product,mem_Icc,mem_Icc]
      omega
    rw [he,card_product,Int.card_Icc,Int.card_Icc]
    congr 1
    · unfold L
      omega
    unfold R
    omega
  rw [size,size,Nat.sub_zero,Nat.sub_zero,← hh]
  by_cases hl : L < r
  · have hr' : r ≤ R := by omega
    nlinarith only [Nat.mul_le_mul_left (R-r) hl.le,
      congrArg (fun v => v*L) (Nat.sub_add_cancel hr'),
      congrArg (fun v => v*r) (Nat.sub_add_cancel hr'),Nat.zero_le ((L-r)*(R-r))]
  by_cases hu : R < r
  · have hl' : r ≤ L := by omega
    nlinarith only [Nat.mul_le_mul_left (L-r) hu.le,
      congrArg (fun v => v*R) (Nat.sub_add_cancel hl'),
      congrArg (fun v => v*r) (Nat.sub_add_cancel hl'),Nat.zero_le ((L-r)*(R-r))]
  have h₃ := Nat.sub_add_cancel (le_of_not_gt hl)
  have h₄ := Nat.sub_add_cancel (le_of_not_gt hu)
  nlinarith only [congrArg (fun v => v*(R-r)) h₃,congrArg (fun v => v*L) h₄,
    congrArg (fun v => v*r) h₄]



open ShortBound.Dawn (shifts moved)

theorem active (h : Atlas n A a) (hr : 2*r ≤ (region A).card)
    (hs : r*((region A).card+1) < A.card+r*r) :
    ∃ s, r ≤ s ∧ 2*s ≤ n ∧ Gap A s := by
  let N := (region A).card
  let b := lo (region A)-1
  have hN : N ≤ n := h.size
  change 2*r ≤ N at hr
  change r*(N+1) < A.card+r*r at hs
  have hne : A.Nonempty := card_pos.mp (by
    have hv : r*r ≤ r*(N+1) := Nat.mul_le_mul_left _ (by omega)
    omega)
  obtain ⟨I,hI⟩ := hne
  have hv : (region A).Nonempty := ⟨a,mem_region.mpr ⟨I,hI,h.centre hI⟩⟩
  have he : region A = Icc (lo (region A)) (hi (region A)) := by
    ext p
    rw [mem_Icc]
    exact ⟨fun hp => ⟨lo_le hp,le_hi hp⟩,
      fun hp => h.between (lo_mem hv) (hi_mem hv) hp.1 hp.2⟩
  have hsize : N = (hi (region A)+1-lo (region A)).toNat :=
    (congrArg Finset.card he).trans (Int.card_Icc ..)
  have hall {S : Block} (hS : S ∈ A) {x : ℤ} (hx : x ∈ S) :
      1 ≤ x-b ∧ x-b ≤ N := by
    have h₁ : x ∈ region A := mem_region.mpr ⟨S,hS,hx⟩
    have h₂ := lo_le h₁
    have h₃ := le_hi h₁
    unfold b
    omega
  have ha : a-b ∈ board N := mem_board.mpr (hall hI (h.centre hI))
  by_cases hr' : r = 0
  · subst r
    exact ⟨0,le_rfl,by omega,I,hI,I,hI,by simp,by simp⟩
  let ends := fun S : Block => (lo S-b,hi S-b)
  let tip := fun S : Block => expand (shifts N r (ends S)*r) (ends S)
  have hs₁ {S : Block} (he : S ∈ A) : ends S ∈ inset N 0 (a-b) := by
    have h₁ := hall he (lo_mem (h.line he).ne)
    have h₂ := hall he (hi_mem (h.line he).ne)
    have h₃ := lo_le (h.centre he)
    have h₄ := le_hi (h.centre he)
    apply inset_iff.mpr
    unfold ends
    omega
  by_contra hno
  have aux {S T : Block} (hS : S ∈ A) (hT : T ∈ A) (he : tip S = tip T)
      (hw : shifts N r (ends T) < shifts N r (ends S)) : False := by
    let s := shifts N r (ends S)*r-shifts N r (ends T)*r
    have h₁ := Nat.mul_le_mul_right r (show shifts N r (ends T)+1 ≤ shifts N r (ends S) from hw)
    rw [add_mul,one_mul] at h₁
    have hv : r ≤ s := by unfold s; omega
    have h₂ := congrArg Prod.fst he
    have h₃ := congrArg Prod.snd he
    simp only [tip,expand] at h₂ h₃
    have hq : lo T = lo S-(s:ℤ) ∧ hi T = hi S+(s:ℤ) := by
      change (lo S:ℤ)-b-↑(shifts N r (ends S)*r) = lo T-b-↑(shifts N r (ends T)*r) at h₂
      change (hi S:ℤ)-b+↑(shifts N r (ends S)*r) = hi T-b+↑(shifts N r (ends T)*r) at h₃
      unfold s
      omega
    have h₄ := inset_iff.mp (hs₁ hT)
    have h₅ := inset_iff.mp (hs₁ hS)
    simp only [ends] at h₄ h₅
    exact hno ⟨s,hv,by omega,S,hS,T,hT,hq⟩
  have hh : A.card ≤ (inset N 0 (a-b) \ inset N r (a-b)).card := by
    apply count_inj tip
    · exact fun _ hS => moved (hs₁ hS) (Nat.pos_of_ne_zero hr')
    intro S hS T hT he
    rcases lt_trichotomy (shifts N r (ends T)) (shifts N r (ends S)) with hw|hw|hw
    · exact (aux hS hT he hw).elim
    · simp only [tip,hw,expand,Prod.mk.injEq] at he
      apply (h.line hS).ext (h.line hT)
      · have hv := sub_left_injective he.1
        simp only [ends] at hv
        omega
      have hv := add_right_cancel he.2
      simp only [ends] at hv
      omega
    exact (aux hT hS he.symm hw).elim
  have hsub : inset N r (a-b) ⊆ inset N 0 (a-b) := by
    intro p hp
    rw [inset_iff] at hp ⊢
    omega
  have h₁ := card_sdiff_add_card_eq_card hsub
  have h₂ := strips ha hr
  omega

end ShortBound.Rise
end
end Conjectures.Erdos272
