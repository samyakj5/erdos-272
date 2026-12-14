module

public import Conjectures.Erdos272.DawnMoment

/-! Map intervals with a fixed midpoint to the boundary by expansions in multiples of r. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Dawn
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



def shifts (n r : ℕ) (p : Pair) :=
  min (p.1-1).toNat ((n:ℤ)-p.2).toNat / r

theorem moved (hp : p ∈ inset n 0 a) (hr : 0 < r) :
    expand (shifts n r p*r) p ∈ inset n 0 a \ inset n r a := by
  let x := min (p.1-1).toNat ((n:ℤ)-p.2).toNat
  have hm : shifts n r p*r ≤ x := Nat.div_mul_le_self x r
  have hm' : x < (shifts n r p+1)*r :=
    (Nat.div_lt_iff_lt_mul hr).mp (show x/r < shifts n r p+1 from Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hm'
  unfold x at hm hm'
  rw [mem_sdiff,inset_iff,inset_iff]
  rw [inset_iff] at hp
  simp only [expand]
  omega

theorem more (h : Atlas n A a) (hr : 2*r ≤ n)
    (hs : deficit n A < (n+1-2*r)^2) : ∃ s, r ≤ s ∧ 2*s ≤ n ∧ Gap A s := by
  have hne : A.Nonempty := by
    have hq := h.eq
    have hh := Nat.pow_le_pow_left (Nat.sub_le (n+1) (2*r)) 2
    apply card_pos.mp
    omega
  obtain ⟨I,hI⟩ := hne
  have ha := h.inside hI (h.centre hI)
  by_cases hr' : r = 0
  · subst r
    exact ⟨0,le_rfl,by omega,I,hI,I,hI,by simp,by simp⟩
  let ends := fun S : Block => (lo S,hi S)
  let tip := fun S : Block => expand (shifts n r (ends S)*r) (ends S)
  have hs₁ {S : Block} (he : S ∈ A) : ends S ∈ inset n 0 a := by
    have h₁ := mem_board.mp (h.inside he (lo_mem (h.line he).ne))
    have h₂ := mem_board.mp (h.inside he (hi_mem (h.line he).ne))
    exact inset_iff.mpr ⟨by simp [ends,h₁.1],lo_le (h.centre he),le_hi (h.centre he),by simp [ends,h₂.2]⟩
  by_contra hno
  have aux {S T : Block} (hS : S ∈ A) (hT : T ∈ A) (he : tip S = tip T)
      (hw : shifts n r (ends T) < shifts n r (ends S)) : False := by
    let s := shifts n r (ends S)*r-shifts n r (ends T)*r
    have h₁ := Nat.mul_le_mul_right r (show shifts n r (ends T)+1 ≤ shifts n r (ends S) from hw)
    rw [add_mul,one_mul] at h₁
    have hv : r ≤ s := by unfold s; omega
    have h₂ := congrArg Prod.fst he
    have h₃ := congrArg Prod.snd he
    simp only [tip,expand] at h₂ h₃
    have hq : lo T = lo S-(s:ℤ) ∧ hi T = hi S+(s:ℤ) := by
      change (lo S:ℤ)-↑(shifts n r (ends S)*r) = lo T-↑(shifts n r (ends T)*r) at h₂
      change (hi S:ℤ)+↑(shifts n r (ends S)*r) = hi T+↑(shifts n r (ends T)*r) at h₃
      unfold s
      omega
    have h₄ := inset_iff.mp (hs₁ hT)
    have h₅ := inset_iff.mp (hs₁ hS)
    simp only [ends] at h₄ h₅
    exact hno ⟨s,hv,by omega,S,hS,T,hT,hq⟩
  have hh : A.card ≤ (inset n 0 a \ inset n r a).card := by
    apply count_inj tip
    · exact fun _ hS => moved (hs₁ hS) (Nat.pos_of_ne_zero hr')
    intro S hS T hT he
    rcases lt_trichotomy (shifts n r (ends T)) (shifts n r (ends S)) with hw|hw|hw
    · exact (aux hS hT he hw).elim
    · simp only [tip,hw,expand,Prod.mk.injEq] at he
      apply (h.line hS).ext (h.line hT)
      · exact sub_left_injective he.1
      exact add_right_cancel he.2
    exact (aux hT hS he.symm hw).elim
  have hsub : inset n r a ⊆ inset n 0 a := by
    intro p hp
    rw [inset_iff] at hp ⊢
    omega
  have h₁ := card_sdiff_add_card_eq_card hsub
  have h₂ := strips ha hr
  have h₃ : (n+1-2*r)^2+4*r*(n+1) = (n+1)^2 + 4*r*r := by
    have hv := Nat.sub_add_cancel (show 2*r ≤ n+1 by omega)
    nlinarith only [congrArg (fun v => v*(n+1-2*r)) hv,congrArg (fun v => v*(2*r)) hv,
      congrArg (fun v => v*(n+1)) hv]
  linarith only [hh,h₁,h₂,h₃,hs,h.eq]

def Room (Δ u : ℕ) : Prop :=
  1600 ≤ u ∧ u ≤ unit ∧ 4*Δ*unit < (u-1600)^2

theorem push (h : Atlas n A a) (hn : 625 ≤ n) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hc : Room Δ u) :
    ∃ r, 2*r ≤ n ∧ n*unit ≤ u*n + 2*r*unit ∧ Gap A r := by
  obtain ⟨h₀,h₁,h₂⟩ := hc
  let q := u*n/unit
  let r := (n-q+1)/2
  have hh : q*unit ≤ u*n := Nat.div_mul_le_self .. 
  have hh' : u*n < (q+1)*unit := by
    exact (Nat.div_lt_iff_lt_mul unit_pos).mp (Nat.lt_succ_self q)
  have hq : 1 ≤ q ∧ q ≤ n := by
    have hv : u*n ≤ unit*n := Nat.mul_le_mul_right n h₁
    have hw : 1600*n ≤ u*n := Nat.mul_le_mul_right n h₀
    unfold unit at *
    omega
  have hr : 2*r ≤ n := by unfold r; omega
  have hr₀ : n ≤ 2*r+q := by unfold r; omega
  have hr₁ : q ≤ n+1-2*r := by unfold r; omega
  have hq' : n*unit ≤ u*n+2*r*unit := by
    have hv := Nat.mul_le_mul_right unit hr₀
    rw [add_mul,mul_comm n] at hv
    nlinarith only [hv,hh]
  have hc : deficit n A < (n+1-2*r)^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=unit^2)
    have hv : (u-1600)*n ≤ (n+1-2*r)*unit := by
      rw [Nat.sub_mul]
      unfold unit at *
      omega
    nlinarith only [Nat.mul_le_mul_right unit hu,Nat.pow_le_pow_left hv 2,
      Nat.mul_lt_mul_of_pos_right h₂ (show 0 < n^2 by positivity)]
  obtain ⟨s,hs,hs',he⟩ := more h hr hc
  exact ⟨s,hs',hq'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) _),he⟩

end ShortBound.Dawn
end
end Conjectures.Erdos272
