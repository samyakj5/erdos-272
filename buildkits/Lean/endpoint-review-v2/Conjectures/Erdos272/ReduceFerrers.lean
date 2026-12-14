module

public import Conjectures.Erdos272.ReduceRectangles

/-! Two simultaneous bounds on positions with many missing partners. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes
variable {a : ℤ} {L D M o j : ℕ}

private theorem edge_arith (ho : o ≤ n) (hn : 2*L ≤ n) (he : e = j+o)
    (hs : 4*M + o*(2*n-o) ≤ D) (hc : D + L^2 < 2*L*n)
    (h₁ : j*(L-o) ≤ M+(L-o)^2) (h₂ : 4*j*(L-o) ≤ 4*M+j^2)
    (h₃ : j*(L-o) ≤ 2*M) :
    4*L*e ≤ D+4*L^2 ∧ (D < 2*L^2 → e < L ∧ 4*L*e ≤ D+2*e^2) := by
  have hlo : o < L := by
    by_contra! hh
    have hnon := Nat.mul_le_mul_right (2*n-o-L) hh
    have ht : 2*n-o-L+L=2*n-o := by omega
    have ht' : 2*n-o+o=2*n := by omega
    nlinarith only [hs,hc,hnon,congrArg (fun x => o*x) ht,congrArg (fun x => L*x) ht,
      congrArg (fun x => o*x) ht',congrArg (fun x => L*x) ht',Nat.zero_le M]
  subst e
  zify [show o ≤ 2*n by omega,hlo.le] at hs hn hc h₁ h₂ h₃ hlo ⊢
  have ho' : (0:ℤ) ≤ o := by positivity
  constructor
  · have ht : 4*((j:ℤ)+o-L) < 2*n-o-L := by
      by_contra! h
      nlinarith only [hs,hc,h₁,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hlo.le)]
    nlinarith only [hs,h₁,mul_le_mul_of_nonneg_right ht.le ho',
      mul_nonneg ho' (sub_nonneg.mpr hlo.le)]
  intro h
  constructor
  · by_contra! hv
    nlinarith only [h,h₃,hs,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hlo.le),
      mul_le_mul_of_nonneg_right hn ho',sq_nonneg (o:ℤ)]
  nlinarith only [h₂,hs,mul_le_mul_of_nonneg_right hn ho',
    sq_nonneg (o:ℤ),sq_nonneg (j:ℤ)]

theorem Atlas.edges (h : Atlas n A a) (hn : 2*L ≤ n)
    (hc : deficit n A + L^2 < 2*L*n) :
    4*L*(allowed n A L).card ≤ deficit n A+4*L^2 ∧
    (deficit n A < 2*L^2 → (allowed n A L).card < L ∧
    4*L*(allowed n A L).card ≤ deficit n A+2*(allowed n A L).card^2) := by
  let S := allowed n A L ∩ region A
  let o := (exterior n A).card
  have ht (x : ℤ) (ha : x ∈ S) : L-o ≤ (degreeSet A x).card := by
    have hh := (mem_allowed.mp (mem_inter.mp ha).1).2.trans (miss n A x)
    exact Nat.sub_le_iff_le_add.mpr hh
  have he : allowed n A L \ region A = exterior n A := by
    ext x
    rw [mem_sdiff,exterior,mem_sdiff,mem_allowed]
    refine ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,?_⟩,hh.2⟩⟩
    have hw : board n ⊆ away n A x :=
      fun _ hy => mem_away.mpr ⟨hy,fun I hI hx => (hh.2 (mem_region.mpr ⟨I,hI,hx⟩)).elim⟩
    have hy := card_le_card hw
    rw [card_board] at hy
    omega
  have hq : (allowed n A L).card = S.card+o :=
    by
      have hw := card_inter_add_card_sdiff (allowed n A L) (region A)
      rw [he] at hw
      exact hw.symm
  obtain ⟨h₁,h₂⟩ := h.rectangles inter_subset_right ht
  have ho := h.cut
  refine edge_arith (by unfold o; omega) hn hq h.space hc h₁ h₂ ?_
  have hw := links n A L
  rw [hq,Nat.add_sub_cancel] at hw
  exact hw

end Holes

end
end Conjectures.Erdos272
