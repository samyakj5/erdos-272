module

public import Conjectures.Erdos272.TrestlePairs

/-! Widths of contiguous projections of an interval family. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Trestle
open Holes CloseRows Atoll
open scoped Classical
set_option maxHeartbeats 1200000
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a b c r : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {p l m r' v g : ℕ} {I J K : Block}

structure Gap (n v e g : ℕ) : Prop where
  small : g ≤ n
  low : e ≤ g
  base : 4*v ≤ (n+1-e)^2
  coarse : g*(n+1) + 4*v ≤ (n+1)^2
  fine : (n+1-e)^2 < 8*v → 2*g < n+1+e ∧
    4*v ≤ (n+1-g)^2+(g-e)^2

theorem gap_of_spans {f h : Block → ℕ} (hj : Inject A f h) (hf : ∀ S ∈ A, f S < p)
    (hh : ∀ S ∈ A, h S < q) (hl : 0 < l) (he : l ≤ p) (hs : Span A f h l)
    (hr : r' ≤ q) (ht : Span A h f r') (hn : p+q+e=n+1) (hn' : l+r'+g=n+1) :
    Gap n A.card e g := by
  have ha : A.card ≤ p*r' := block_size hj hf ht
  have hb : A.card ≤ q*l := block_size
    (fun S hS T hT h₁ h₂ => hj S hS T hT h₂ h₁) hh hs
  have hq : 4*(p*q) ≤ (p+q)^2 := by nlinarith [sq_nonneg ((p:ℤ)-q)]
  have hq' : 4*A.card ≤ (p+q)^2 := by
    have := Nat.mul_le_mul_left p hr
    omega
  have hu : 4*A.card ≤ (l+r')*(p+q) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p+q by omega)
    nlinarith only [Nat.mul_le_mul_right (4*q) ha,Nat.mul_le_mul_right (4*p) hb,
      Nat.mul_le_mul_right (l+r') hq]
  refine ⟨by omega,by omega,by rwa [show n+1-e=p+q by omega],?_,?_⟩
  · have hv := hu.trans (Nat.mul_le_mul_left (l+r') (show p+q≤n+1 by omega))
    nlinarith only [hv,congrArg (· * (n+1)) hn']
  rw [show n+1-e=p+q by omega, show n+1-g=l+r' by omega]
  intro hC
  have hx : p < 2*l := by
    by_contra! hx
    nlinarith only [hC,hq,Nat.mul_le_mul_left q hx,hb]
  have hy : q < 2*r' := by
    by_contra! hy
    nlinarith only [hC,hq,Nat.mul_le_mul_left p hy,ha]
  refine ⟨by omega,?_⟩
  have hw := paired hj hf hh hl he hs ht hx.le
  have h₁ : 4*(l*r') ≤ (l+r')^2 := by nlinarith [sq_nonneg ((l:ℤ)-r')]
  have h₂ : 4*((p-l)*(q-r')) ≤ (g-e)^2 := by
    rw [show g-e=(p-l)+(q-r') by omega]
    nlinarith [sq_nonneg (((p-l:ℕ):ℤ)-(q-r':ℕ))]
  zify [he,hr,hx.le,show e ≤ g by omega] at hw h₁ h₂ ⊢
  nlinarith only [hw,h₁,h₂]


structure Gates (n : ℕ) (A : Family) (I J K U : Block) (g : ℕ) : Prop where
  memI : I ∈ A
  memJ : J ∈ A
  memK : K ∈ A
  memU : U ∈ A
  upper : hi I=hi J
  lower : lo K=lo U
  left : lo I ≤ lo J
  right : hi K ≤ hi U
  size : (n:ℤ)+1 = (lo J+1-lo I)+(hi U+1-hi K)+g

theorem gates (h : Atlas n A a) (ha : A.Nonempty) :
    ∃ I J K U g, Gates n A I J K U g ∧ Gap n A.card (exterior n A).card g := by
  let B := region A
  have hb : a ∈ B := let ⟨S,hS⟩ := ha; mem_region.mpr ⟨S,hS,h.centre hS⟩
  have hn : B.Nonempty := ⟨a,hb⟩
  have he : B=Icc (lo B) (hi B) := by
    ext x
    rw [mem_Icc]
    refine ⟨fun hx => ⟨lo_le hx,le_hi hx⟩,fun ⟨hl,hr⟩ => ?_⟩
    rcases le_total x a with hu|hu
    · obtain ⟨I,hI,hi⟩ := mem_region.mp (lo_mem hn)
      exact mem_region.mpr ⟨I,hI,segment (h.line hI) hi (h.centre hI) hl hu⟩
    obtain ⟨I,hI,hi⟩ := mem_region.mp (hi_mem hn)
    exact mem_region.mpr ⟨I,hI,segment (h.line hI) (h.centre hI) hi hu hr⟩
  let p := (a+1-lo B).toNat
  let q := (hi B+1-a).toNat
  have hw : p+q+(exterior n A).card=n+1 := by
    have hc : (exterior n A).card+B.card=n := h.cut
    rw [he,Int.card_Icc] at hc
    dsimp [p,q]
    have := lo_le hb
    have := le_hi hb
    omega
  let f (S : Block) := (lo S-lo B).toNat
  let g (S : Block) := (hi S-a).toNat
  have hl (S) (hs : S ∈ A) : lo B ≤ lo S := lo_le
    (show lo S ∈ B from mem_region.mpr ⟨S,hs,lo_mem (h.line hs).ne⟩)
  have hu (S) (hs : S ∈ A) : hi S ≤ hi B := le_hi
    (show hi S ∈ B from mem_region.mpr ⟨S,hs,hi_mem (h.line hs).ne⟩)
  have hr (S) (hs : S ∈ A) := le_hi (h.centre hs)
  have hf (S) (hs : S ∈ A) : f S < p := by
    have := hl S hs
    have := lo_le (h.centre hs)
    dsimp [f,p]
    omega
  have hg (S) (hs : S ∈ A) : g S < q := by
    have := hu S hs
    have := hr S hs
    dsimp [g,q]
    omega
  have hj : Inject A f g := by
    intro S hs T ht he he'
    have := hl S hs
    have := hl T ht
    have := hr S hs
    have := hr T ht
    dsimp [f,g] at he he'
    exact (h.line hs).ext (h.line ht) (by omega) (by omega)
  obtain ⟨I,hI,J,hJ,he,hu,l,hl',hpl,hel,hs⟩ := get_span ha hf g
  obtain ⟨K,hK,U,hU,he',hu',r',_,hqr,her,ht⟩ := get_span ha hg f
  refine ⟨I,J,K,U,n+1-(l+r'),?_,gap_of_spans hj hf hg hl' hpl hs hqr ht hw (by omega)⟩
  have := hl I hI
  have := hl J hJ
  have := hl K hK
  have := hl U hU
  have := hr I hI
  have := hr J hJ
  have := hr K hK
  have := hr U hU
  dsimp [f,g] at he hu he' hu' hel her
  exact ⟨hI,hJ,hK,hU,by omega,by omega,by omega,by omega,by omega⟩

end ShortBound.Trestle
end
end Conjectures.Erdos272
