module

public import Conjectures.Erdos272.Bay
public import Conjectures.Erdos272.DawnPress

/-! Two short witnesses reduce the number of point pairs needed away from the center. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Bar
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

def Short (F : Family) (k r : ℕ) :=
  (∃ S ∈ F, S.card ≤ k-r) ∨
    ∃ S ∈ F, ∃ T ∈ F, S.card = k-r+1 ∧ T.card = k-r+1 ∧
      (S ∩ T).card ≤ k-r ∧ 3 ≤ (S ∩ T).card+r

def slots (k r : ℕ) := (k-1)*(k-r-1)+1

theorem slot_mono (h : k ≤ H) : slots k r ≤ slots H r :=
  Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right h _)
    (Nat.sub_le_sub_right (Nat.sub_le_sub_right h _) _)) _

theorem size_le (hk : 4 ≤ k) (hr : r=1 ∨ r=2) (hi : i+1 ≤ k-r)
    (hi' : 2 ≤ i+r) (hx : i+j = k-r) : i*(k-1)+j*j ≤ slots k r := by
  rcases hr with rfl|rfl
  · have ht : (i-1)+1=i := by omega
    have hu : (j-1)+1=j := by omega
    have hv : k-1=i+j := by omega
    have hw : k-1-1=(i-1)+j := by omega
    unfold slots
    rw [hv,show i+j-1=(i-1)+j by omega]
    nlinarith only [Nat.zero_le ((i-1)*(j-1)),congrArg (fun n => n*j) ht,
      congrArg (fun n => n*(i-1)) hu,ht]
  have hv : k-1=i+j+1 := by omega
  have hw : k-2-1=i+(j-1) := by omega
  have hj : j=1+(j-1) := by omega
  unfold slots
  rw [hv,hw]
  nlinarith only [Nat.zero_le (i*(j-1)),hj,congrArg (fun n => n*j) hj]

structure Frame (n k r : ℕ) (c : ℤ) (G : Family) (I X T : Block) : Prop where
  left : I ⊆ (board n).erase c
  right : X ⊆ (board n).erase c \ I
  cap : I.card+X.card ≤ k-1
  short : T.card ≤ k-1
  side : X.card = 0 ∨ k-1 ≤ 2*I.card+X.card+T.card
  price : I.card*(k-1)+X.card*T.card ≤ slots k r
  cover : ∀ S ∈ G, ¬Hits I S → Hits X S ∧ Hits T S
  sep : ∀ x ∈ X, x ∉ T

theorem frame (w : Witness F n c B) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S)
    (hs : Short F k r) (hk : 4 ≤ k) (hr : r=1 ∨ r=2) (hh : k < B.card) :
    ∃ I X T, Frame n k r c G I X T := by
  have hit (U) (hU : U ∈ F) (S) (hS : S ∈ G) : Hits (U.erase c) S := by
    obtain ⟨z,hz,hz'⟩ := w.good.hits hU (hg hS) (w.good.ne w.many hU)
    exact ⟨z,mem_erase.mpr ⟨by rintro rfl; exact hp S hS hz',hz⟩,hz'⟩
  have mid (U) (hU : U ∈ F) (hs : U.card ≤ k) : c ∈ U := by
    by_contra hc
    exact hh.not_ge ((w.lower U (mem_avoids.mpr ⟨hU,hc⟩)).trans hs)
  rcases hs with ⟨S,hS,h₁⟩|⟨S,hS,T,hT,h₁,h₂,h₃,h₄⟩
  · have he := card_erase_of_mem (mid S hS (by omega))
    refine ⟨S.erase c,∅,∅,erase_subset_erase _ (w.inside hS),empty_subset _,?_,?_,
      .inl rfl,?_,fun U hU hno => (hno (hit S hS U hU)).elim,by simp⟩
    · simp; omega
    · simp
    simp only [card_empty,zero_mul,add_zero,slots,mul_comm _ (k-1)]
    exact (Nat.mul_le_mul_left (k-1) (show (S.erase c).card ≤ k-r-1 by omega)).trans
      (Nat.le_add_right ..)
  let P := S.erase c
  let V := T.erase c
  let I := P ∩ V
  let X := P \ I
  let U := V \ I
  have hS' := mid S hS (by omega)
  have hT' := mid T hT (by omega)
  have hc : I=(S ∩ T).erase c := by
    ext z; simp [I,P,V]; tauto
  have hi : I ⊆ P := inter_subset_left
  have hi' : I ⊆ V := inter_subset_right
  have hi₀ : I.card+1=(S ∩ T).card := hc ▸ card_erase_add_one (mem_inter.mpr ⟨hS',hT'⟩)
  have hP : P.card=k-r := by rw [show P=S.erase c from rfl,card_erase_of_mem hS',h₁]; omega
  have hV : V.card=k-r := by rw [show V=T.erase c from rfl,card_erase_of_mem hT',h₂]; omega
  have hx : X.card + I.card = k-r := (card_sdiff_add_card_eq_card hi).trans hP
  have hu : U.card + I.card = k-r := (card_sdiff_add_card_eq_card hi').trans hV
  have hl : P ⊆ (board n).erase c := erase_subset_erase _ (w.inside hS)
  refine ⟨I,X,U,hi.trans hl,sdiff_subset_sdiff hl Subset.rfl,by omega,by omega,
    .inr (by omega),?_,fun S' hS' hn => ⟨hit_diff (hit S hS S' hS') hn,hit_diff (hit T hT S' hS') hn⟩,?_⟩
  · rw [show U.card=X.card by omega]
    exact size_le hk hr (by omega) (by omega) (by omega)
  exact fun _ he hu => (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1,(mem_sdiff.mp hu).1⟩)

end ShortBound.Bar

end
end Conjectures.Erdos272
