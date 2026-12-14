module

public import Conjectures.Erdos272.TrestleFan

/-! A bound for an incidence array with short row and column spans. -/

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

variable {p q l r' : ℕ} {f g : Block → ℕ}

def slice (A : Family) (f : Block → ℕ) (i : ℕ) := A.filter fun S => f S=i

def Span (A : Family) (f g : Block → ℕ) (l : ℕ) : Prop :=
  ∀ S ∈ A, ∀ T ∈ A, g S=g T → f T < f S+l

def Inject (A : Family) (f g : Block → ℕ) : Prop :=
  ∀ S ∈ A, ∀ T ∈ A, f S=f T → g S=g T → S=T

theorem get_span (ha : A.Nonempty) (hf : ∀ S ∈ A, f S < p) (g : Block → ℕ) :
    ∃ S ∈ A, ∃ T ∈ A, g S=g T ∧ f S ≤ f T ∧
      ∃ l, 0 < l ∧ l ≤ p ∧ f S+l=f T+1 ∧ Span A f g l := by
  let L := (A ×ˢ A).filter fun X => g X.1=g X.2
  obtain ⟨S,hS⟩ := ha
  have hn : L.Nonempty := ⟨(S,S),mem_filter.mpr ⟨mem_product.mpr ⟨hS,hS⟩,rfl⟩⟩
  obtain ⟨⟨X,Y⟩,hm,hmax⟩ := exists_max_image L (fun X => f X.2-f X.1) hn
  obtain ⟨hp,hg⟩ := mem_filter.mp hm
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hb (U) (hu : U ∈ A) (V) (hv : V ∈ A) (he : g U=g V) :
      f V-f U ≤ f Y-f X := hmax (U,V) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,he⟩)
  have hx' : X ∈ A := hx
  have hy' : Y ∈ A := hy
  have hg' : g X=g Y := hg
  have := hf Y hy'
  have hh := hb Y hy' X hx' hg'.symm
  refine ⟨X,hx',Y,hy',hg',by omega,f Y+1-f X,by omega,by omega,by omega,?_⟩
  intro U hu V hv he
  have := hb U hu V hv he
  omega

theorem slice_sum (hf : ∀ S ∈ A, f S < p) :
    A.card = ∑ j ∈ range p, (slice A f j).card := by
  refine card_eq_sum_card_fiberwise (f:=f) ?_
  exact fun S hS => mem_range.mpr (hf S hS)

theorem slice_size (h : Inject A f g) (hs : Span A g f r') (i : ℕ) :
    (slice A f i).card ≤ r' := by
  by_cases hn : (slice A f i).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; omega
  obtain ⟨X,hX,hmin⟩ := exists_min_image _ g hn
  obtain ⟨hx,hix⟩ := mem_filter.mp hX
  rw [← card_range r']
  apply count_inj (fun S : Block => g S - g X)
  · intro S hS
    obtain ⟨hv,he⟩ := mem_filter.mp hS
    have := hs X hx S hv (hix.trans he.symm)
    have := hmin S hS
    exact mem_range.mpr (by omega)
  intro S hS T hT he
  obtain ⟨hs,hsi⟩ := mem_filter.mp hS
  obtain ⟨ht,hti⟩ := mem_filter.mp hT
  have := hmin S hS
  have := hmin T hT
  exact h S hs T ht (hsi.trans hti.symm) (by omega)

theorem block_size (h : Inject A f g) (hf : ∀ S ∈ A, f S < p) (hs : Span A g f r') :
    A.card ≤ p*r' := by
  rw [slice_sum hf]
  simpa using sum_le_sum (s:=range p) (fun i _ => slice_size h hs i)

theorem pair_size (h : Inject A f g) (hg : ∀ S ∈ A, g S < q)
    (hl : 0 < l) (hs : Span A f g l) (i : ℕ) :
    (slice A f i).card+(slice A f (l+i)).card ≤ q := by
  have hd : Disjoint (slice A f i) (slice A f (l+i)) := by
    refine disjoint_left.mpr ?_
    intro S hS hT
    have := (mem_filter.mp hS).2
    have := (mem_filter.mp hT).2
    omega
  rw [← card_union_of_disjoint hd,← card_range q]
  apply count_inj g
  · intro S hS
    apply mem_range.mpr
    rcases mem_union.mp hS with hS|hS <;> exact hg S (mem_filter.mp hS).1
  intro S hS T hT he
  simp only [mem_union,slice,mem_filter] at hS hT
  have h₁ : S ∈ A := by tauto
  have h₂ : T ∈ A := by tauto
  have := hs S h₁ T h₂ he
  have := hs T h₂ S h₁ he.symm
  exact h S h₁ T h₂ (by omega) he

theorem paired (h : Inject A f g) (hf : ∀ S ∈ A, f S < p) (hg : ∀ S ∈ A, g S < q)
    (hl : 0 < l) (he : l ≤ p) (hs : Span A f g l) (ht : Span A g f r')
    (hp : p ≤ 2*l) :
    A.card ≤ (p-l)*q + (2*l-p)*r' := by
  let u (i : ℕ) := (slice A f i).card
  have a := sum_range_add u l (p-l)
  have b := sum_range_add u (p-l) (2*l-p)
  rw [show l+(p-l)=p by omega] at a
  rw [show p-l+(2*l-p)=l by omega] at b
  have c := sum_le_sum (s:=range (p-l)) (fun i _ => pair_size h hg hl hs i)
  have e := sum_le_sum (s:=range (2*l-p)) (fun i _ => slice_size h ht (p-l+i))
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at c
  rw [sum_const,card_range,smul_eq_mul] at e
  rw [slice_sum hf]
  unfold u at a b
  omega

end ShortBound.Trestle
end
end Conjectures.Erdos272
