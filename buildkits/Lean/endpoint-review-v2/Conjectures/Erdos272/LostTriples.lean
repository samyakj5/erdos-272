module

public import Conjectures.Erdos272.Holes

/-! Every uncovered triple inside the interval union has a missing cell at its extremes. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes

variable {a : ℤ} {J : Block} {u : Triple}

def triples (A : Family) (J : Block) :=
  (boxThree J).filter fun p => ∀ I ∈ A, p.1 ∈ I → p.2.1 ∈ I → p.2.2 ∉ I

theorem sum_exposed (n : ℕ) (A : Family) :
    ∑ x ∈ board n, (exposed n A x).card ≤ (triples A (board n)).card := by
  let f := fun x : ℤ => (exposed n A x).image (Prod.mk x)
  have he (x : ℤ) (_ : x ∈ board n) : (exposed n A x).card = (f x).card :=
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
  rw [sum_congr rfl he]
  apply count_disjoint f
  · intro x hx p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hq⟩,hb⟩
  intro x _ y _ p hp hq
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  obtain ⟨r,_,hr⟩ := mem_image.mp hq
  exact (congrArg Prod.fst hr).symm

def orders (x y z : ℤ) : Finset Triple :=
  {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)}

theorem orders_le (x y z : ℤ) : (orders x y z).card ≤ 6 := by
  unfold orders
  iterate 5
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
  exact le_of_eq (card_singleton ..)

theorem Atlas.sort (h : Atlas n A a) (hu : u ∈ triples A (region A)) :
    ∃ q ∈ holes A ×ˢ region A, u ∈ orders q.1.1 q.2 q.1.2 := by
  rcases u with ⟨x,y,z⟩
  simp only [triples,mem_filter,boxThree,mem_product] at hu
  obtain ⟨⟨hx,hy,hz⟩,hn⟩ := hu
  rcases le_total x y with h₁|h₁
  · rcases le_total y z with h₂|h₂
    · exact ⟨((x,z),y),mem_product.mpr ⟨mem_holes.mpr ⟨hx,hz,h₁.trans h₂,
        fun I hI hX hZ => hn I hI hX (segment (h.line hI) hX hZ h₁ h₂) hZ⟩,hy⟩,by simp [orders]⟩
    rcases le_total x z with h₃|h₃
    · exact ⟨((x,y),z),mem_product.mpr ⟨mem_holes.mpr ⟨hx,hy,h₁,
        fun I hI hX hY => hn I hI hX hY (segment (h.line hI) hX hY h₃ h₂)⟩,hz⟩,by simp [orders]⟩
    exact ⟨((z,y),x),mem_product.mpr ⟨mem_holes.mpr ⟨hz,hy,h₂,
        fun I hI hZ hY => hn I hI (segment (h.line hI) hZ hY h₃ h₁) hY hZ⟩,hx⟩,by simp [orders]⟩
  rcases le_total x z with h₂|h₂
  · exact ⟨((y,z),x),mem_product.mpr ⟨mem_holes.mpr ⟨hy,hz,h₁.trans h₂,
      fun I hI hY hZ => hn I hI (segment (h.line hI) hY hZ h₁ h₂) hY hZ⟩,hx⟩,by simp [orders]⟩
  rcases le_total y z with h₃|h₃
  · exact ⟨((y,x),z),mem_product.mpr ⟨mem_holes.mpr ⟨hy,hx,h₁,
      fun I hI hY hX => hn I hI hX hY (segment (h.line hI) hY hX h₃ h₂)⟩,hz⟩,by simp [orders]⟩
  exact ⟨((z,x),y),mem_product.mpr ⟨mem_holes.mpr ⟨hz,hx,h₂,
      fun I hI hZ hX => hn I hI hX (segment (h.line hI) hZ hX h₃ h₁) hZ⟩,hy⟩,by simp [orders]⟩

theorem cube (J : Block) : (boxThree J).card = J.card^3 := by
  rw [boxThree,card_product,card_product]; ring

theorem Atlas.triple_bound (h : Atlas n A a) :
    (triples A (board n)).card + (region A).card^3 ≤
      n^3 + (holes A).card * (region A).card * 6 := by
  have ht := count_cover_le (fun q : Pair × ℤ => orders q.1.1 q.2 q.1.2)
    (fun _ hu => h.sort hu) 6 (fun _ _ => orders_le ..)
  rw [card_product] at ht
  have hs : boxThree (region A) ⊆ boxThree (board n) :=
    product_subset_product h.sub (product_subset_product h.sub h.sub)
  have hw : (triples A (board n)).card ≤
      (triples A (region A)).card + (boxThree (board n) \ boxThree (region A)).card := by
    apply count_union
    intro u hu
    obtain ⟨hu,hb⟩ := mem_filter.mp hu
    by_cases hq : u ∈ boxThree (region A)
    · exact .inl (mem_filter.mpr ⟨hq,hb⟩)
    exact .inr (mem_sdiff.mpr ⟨hu,hq⟩)
  rw [card_sdiff_of_subset hs,cube,cube,card_board] at hw
  have := Nat.pow_le_pow_left h.size 3
  omega

private theorem difference {r M D : ℕ} (hr : r ≤ n)
    (hm : 4*M+(n+1)^2 ≤ D+(r+1)^2) :
    2*n^3 + 2*(M*r*6) ≤ 2*r^3 + 3*n*D := by
  have hs : 4*M+n^2 ≤ D+r^2 := by nlinarith only [hr,hm]
  zify at hr hs ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg M),
    mul_nonneg (sq_nonneg ((n:ℤ)-r)) (show (0:ℤ) ≤ n+2*r by positivity)]

theorem Atlas.total (h : Atlas n A a) :
    2 * ∑ x ∈ board n, (exposed n A x).card ≤ 3*n*deficit n A := by
  have hc := h.cells
  rw [mul_add] at hc
  have he := h.eq
  have hd := difference (M:=(holes A).card) (D:=deficit n A) h.size (by omega)
  have ht := h.triple_bound
  have := sum_exposed n A
  omega

theorem Atlas.moment (h : Atlas n A a) (b : ℕ) :
    2 * ∑ x ∈ board n, ((exposed n A x).card + b)^2 ≤
    (n^2 + 2*b)*(3*n*deficit n A) + 2*n*b^2 := by
  have hm (x : ℤ) (_ : x ∈ board n) :
      ((exposed n A x).card+b)^2 ≤ (n^2+2*b)*(exposed n A x).card+b^2 := by
    nlinarith only [Nat.mul_le_mul_right (exposed n A x).card (exposed_le n A x)]
  have hs := sum_le_sum hm
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_board] at hs
  nlinarith only [hs,Nat.mul_le_mul_left (n^2+2*b) h.total]

end Holes

end
end Conjectures.Erdos272
