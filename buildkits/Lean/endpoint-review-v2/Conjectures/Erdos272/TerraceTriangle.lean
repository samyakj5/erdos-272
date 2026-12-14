module

public import Conjectures.Erdos272.TerracePath

/-! A missing lower triangle, including the case when an endpoint range is short. -/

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

def triangle (p t : ℕ) :=
  (range (min p t) ×ˢ range t).filter fun z => z.1+z.2<t

theorem mem_triangle {w : ℕ × ℕ} (h : w ∈ triangle p t) : w.1<p ∧ w.1+w.2<t := by
  simp only [triangle,mem_filter,mem_product,mem_range] at h
  omega

theorem triangle_size (ht : 2*t < p+q) (r : ℕ) :
    2*t^2+4*((p+r)*(q+r)) ≤ (p+q+2*r)^2+4*(triangle p t).card := by
  let h := min p t
  have hh : (triangle p t).card = ∑ i ∈ range h, (t-i) := by
    unfold triangle
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro i _
    change (∑ j ∈ range t, if i+j<t then 1 else (0:ℕ))=t-i
    rw [← card_filter]
    have he : (range t).filter (fun j => i+j<t) = range (t-i) := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [he,card_range]
  have hc : (triangle p t).card+(∑ i ∈ range h, i)=h*t := by
    rw [hh,← sum_add_distrib]
    have ht (i) (hi : i ∈ range h) : (t-i)+i = t :=
      Nat.sub_add_cancel (by have := mem_range.mp hi; unfold h at *; omega)
    rw [sum_congr rfl ht,sum_const,card_range,smul_eq_mul]
  have hb := (sum_range_id_mul_two h).le.trans (Nat.mul_le_mul_left h (Nat.sub_le h 1))
  have hi : 2*t^2+2*h^2+2*p*q ≤ p^2+q^2+4*t*h := by
    unfold h
    rcases le_total t p with he|he
    · rw [min_eq_right he]
      nlinarith only [sq_nonneg ((p:ℤ)-q)]
    rw [min_eq_left he]
    zify at ht he ⊢
    nlinarith only [sq_nonneg ((t:ℤ)-p),mul_nonneg (show 0 ≤ (q:ℤ)+p-2*t by omega)
      (show 0 ≤ (q:ℤ)-3*p+2*t by omega)]
  nlinarith only [hi,hb,hc]

theorem Border.absent (h : Border p q b c) (ht : 2*t < p+q) (hq : t ≤ q)
    (hj : Trestle.Inject A f g)
    (hf : ∀ I ∈ A, f I < p+r) (hg : ∀ I ∈ A, g I < q+r)
    (h₁ : ∀ I ∈ A, t ≤ f I+b (f I)+g I+c (g I))
    (h₂ : ∀ I ∈ A, ∀ v, v+r ≤ f I → b v+g I < q+r) :
    2*t^2+4*A.card ≤ (p+q+2*r)^2 := by
  let D := triangle p t
  let E := A.image (fun I => (f I,g I))
  let W := range (p+r) ×ˢ range (q+r)
  have hc : E.card=A.card := by
    apply card_image_of_injOn
    intro I hI J hJ he
    exact hj I hI J hJ (Prod.mk.inj he).1 (Prod.mk.inj he).2
  have hw : E ⊆ W := by
    intro z hz
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr (hf I hI),mem_range.mpr (hg I hI)⟩
  have he (w : ℕ × ℕ) (hw : w ∈ D) :
      ∃ v : ℕ × ℕ, Bid p q t r b c w.1 w.2 v.1 v.2 := by
    obtain ⟨hu,hv⟩ := mem_triangle hw
    obtain ⟨X,Y,hxy⟩ := h.matching ht hq hu hv r
    exact ⟨(X,Y),hxy⟩
  choose! tag htag using he
  have hD : D.card ≤ (W \ E).card := by
    apply count_inj tag
    · intro z hz
      obtain ⟨hv,hv'⟩ := mem_triangle hz
      obtain ⟨hX,hY,hi⟩ := h.free hq hv hv' (htag z hz) h₁ h₂
      refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr hX,mem_range.mpr hY⟩,?_⟩
      intro hm
      obtain ⟨I,hI,he⟩ := mem_image.mp hm
      exact hi I hI he
    intro z hz w hw eq
    have hi := htag z hz
    rw [eq] at hi
    exact Prod.ext_iff.mpr (h.unique hq (mem_triangle hz).2 (mem_triangle hw).2 hi (htag w hw))
  have hs := card_sdiff_add_card_eq_card hw
  have hW : W.card=(p+r)*(q+r) := by simp [W]
  have := triangle_size ht r
  unfold D at hD
  omega

end ShortBound.Terrace
end
end Conjectures.Erdos272
