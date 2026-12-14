module

public import Conjectures.Erdos272.TerraceTriangle

/-! Translate cell counting into two independently extended ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Terrace
open Holes CloseRows
open scoped Classical
set_option maxHeartbeats 1500000
variable {n d e s k t p q i j N M Δ H u α β r x y z w : ℕ} {a : ℤ}
    {A F G : Family} {I J K S T Z V U P Q : Block}
    {f g : Block → ℕ} {b c : ℕ → ℕ}

def Widen (A : Family) (f g : Block → ℕ) (w t r : ℕ) : Prop :=
  ∃ I ∈ A, ∃ J ∈ A, ∃ K ∈ A,
    f I+r ≤ f J ∧ g I+r ≤ g J ∧ f I+r ≤ f K ∧ g I+r ≤ g K ∧
    f I+g I+w ≤ f K+g J+1+t

theorem expose (ht : 2*t < p+q) (hq : t ≤ q)
    (hj : Trestle.Inject A f g)
    (hf : ∀ I ∈ A, f I < p+r) (hg : ∀ I ∈ A, g I < q+r)
    (hs : (p+q+2*r)^2 < 2*t^2+4*A.card) :
    Widen A f g (p+q+2*r) t r := by
  let b := miss A f g q r
  let c := miss A g f p r
  have h : Border p q b c := border hf hg
  have h₂ (I) (hi : I ∈ A) (v) (hv : v+r ≤ f I) : b v+g I < q+r := by
    by_cases hw : r ≤ g I
    · have hh : b v+(g I-r)<q := (corner hg).mpr ⟨I,hi,hv,by omega⟩
      omega
    have := h.lb v
    omega
  obtain ⟨I,hi,he⟩ : ∃ I ∈ A, f I+b (f I)+g I+c (g I)<t := by
    by_contra! hh
    exact (not_le.mpr hs) (h.absent ht hq hj hf hg hh h₂)
  have hc : c (g I)+f I<p := (h.link (f I) (g I)).mp (by omega)
  obtain ⟨J,hJ,h₁,h₃⟩ : ∃ J ∈ A, f I+r ≤ f J ∧ q-1-b (f I)+r ≤ g J :=
    (corner hg).mp (show b (f I)+(q-1-b (f I))<q by omega)
  obtain ⟨K,hK,h₄,h₅⟩ : ∃ K ∈ A, g I+r ≤ g K ∧ p-1-c (g I)+r ≤ f K :=
    (corner hf).mp (show c (g I)+(p-1-c (g I))<p by omega)
  exact ⟨I,hi,J,hJ,K,hK,h₁,by omega,by omega,h₄,by omega⟩

theorem aperture (ht : 2*t+2*r < p+q)
    (hj : Trestle.Inject A f g)
    (hf : ∀ I ∈ A, f I < p) (hg : ∀ I ∈ A, g I < q)
    (hs : (p+q)^2 < 2*t^2+4*A.card) :
    Widen A f g (p+q) t r := by
  have hC : A.card ≤ p*q := Trestle.block_size hj hf
    (fun _ _ J hJ _ => (hg J hJ).trans_le (Nat.le_add_left ..))
  have hp : r ≤ p := by
    by_contra! h
    zify at ht hC hs h
    nlinarith only [hs,hC,mul_nonneg (show 0 ≤ (q:ℤ)-p-2*t by omega)
      (show 0 ≤ (q:ℤ)-p+2*t by omega),sq_nonneg (t:ℤ)]
  have hq : r ≤ q := by
    by_contra! h
    zify at ht hC hs h
    nlinarith only [hs,hC,mul_nonneg (show 0 ≤ (p:ℤ)-q-2*t by omega)
      (show 0 ≤ (p:ℤ)-q+2*t by omega),sq_nonneg (t:ℤ)]
  have hf' : ∀ I ∈ A, f I<p-r+r := by rwa [Nat.sub_add_cancel hp]
  have hg' : ∀ I ∈ A, g I<q-r+r := by rwa [Nat.sub_add_cancel hq]
  rcases le_total p q with he|he
  · rw [show p+q=p-r+(q-r)+2*r by omega] at hs ⊢
    exact expose (by omega) (by omega) hj hf' hg' hs
  have hw : Trestle.Inject A g f := fun I hi J hj' h₁ h₂ => hj I hi J hj' h₂ h₁
  rw [show p+q=q-r+(p-r)+2*r by omega] at hs
  obtain ⟨I,hi,J,hJ,K,hK,h₁,h₂,h₃,h₄,h₅⟩ := expose (by omega) (by omega) hw hg' hf' hs
  exact ⟨I,hi,K,hK,J,hJ,h₄,h₃,h₂,h₁,by omega⟩

end ShortBound.Terrace
end
end Conjectures.Erdos272
