module

public import Conjectures.Erdos272.TerraceBoundary

/-! An injection into missing cells, using either a short interval or a gap in the boundary. -/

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

variable {X Y : ℕ}

def Bid (p q t r : ℕ) (b c : ℕ → ℕ) (x y X Y : ℕ) : Prop :=
  (X=x ∧ Y+c Y+b x=y) ∨
  ∃ v < p, ∃ w < b v, X=v+r ∧ Y+w+1=q+r ∧
    ((v=x ∧ w=y) ∨ (t≤v+w ∧ w+x+1=b v ∧ y+v+b v+1=p+q+b x))

theorem Border.matching (h : Border p q b c) (ht : 2*t < p+q) (hq : t ≤ q)
    (hx : x < p) (hy : x+y<t) (r : ℕ) :
    ∃ X Y, Bid p q t r b c x y X Y := by
  by_cases he : y < b x
  · have := h.lb x
    exact ⟨x+r,q+r-(y+1),.inr ⟨x,hx,y,he,rfl,by omega,.inl ⟨rfl,rfl⟩⟩⟩
  rcases h.step (show y-b x < p+q by omega) with ⟨j,_,hj⟩|⟨v,hv,he'⟩
  · exact ⟨x,j,.inl ⟨rfl,by omega⟩⟩
  have := h.lb v
  let w := b v-1-x
  exact ⟨v+r,q+r-(w+1),.inr ⟨v,hv,w,by omega,rfl,by omega,.inr ⟨by omega,by omega,by omega⟩⟩⟩

theorem Border.unique (h : Border p q b c) (hq : t ≤ q)
    (hh : x+y<t) (hh' : z+w<t)
    (h₁ : Bid p q t r b c x y X Y) (h₂ : Bid p q t r b c z w X Y) :
    x=z ∧ y=w := by
  rcases h₁ with ⟨rfl,he⟩|⟨v,hv,i,hi,hu,he,hj⟩
  · rcases h₂ with ⟨he',hu⟩|⟨v,hv,i,hi,hu,h₃,_⟩
    · subst z
      omega
    have := h.left (show v ≤ X by omega)
    omega
  rcases h₂ with ⟨rfl,h₃⟩|⟨u,hu',j,hj',hv',h₃,hk⟩
  · have := h.left (show v ≤ X by omega)
    omega
  have : v=u := by omega
  have : i=j := by omega
  subst u j
  rcases hj with ⟨_,_⟩|⟨_,_,_⟩ <;> rcases hk with ⟨_,_⟩|⟨_,_,_⟩
  · omega
  · omega
  · omega
  have : x=z := by omega
  subst z
  omega

theorem Border.free (_h : Border p q b c) (hq : t ≤ q) (hx : x < p) (hy : x+y < t)
    (hi : Bid p q t r b c x y X Y)
    (h₁ : ∀ I ∈ A, t ≤ f I+b (f I)+g I+c (g I))
    (h₂ : ∀ I ∈ A, ∀ v, v+r ≤ f I → b v+g I < q+r) :
    X<p+r ∧ Y<q+r ∧ ∀ I ∈ A, (f I,g I) ≠ (X,Y) := by
  rcases hi with ⟨rfl,he⟩|⟨v,hv,i,hi,hu,h₃,_⟩
  · refine ⟨by omega,by omega,?_⟩
    intro I hI h'
    obtain ⟨hx',hy'⟩ := Prod.mk.inj h'
    have := h₁ I hI
    subst X Y
    omega
  refine ⟨by omega,by omega,?_⟩
  intro I hI h'
  obtain ⟨hx',hy'⟩ := Prod.mk.inj h'
  have := h₂ I hI v (by omega)
  omega

end ShortBound.Terrace
end
end Conjectures.Erdos272
