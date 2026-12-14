module

public import Conjectures.Erdos272.SealMark

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.SealGeometry
open Holes CloseRows Atoll Trestle
open scoped Classical
set_option maxHeartbeats 1000000
variable {n d e s k t q i j N M Δ H u α β g : ℕ} {x y z w a b c r : ℤ}
  {A F G : Family} {S T Z V U P Q I J K : Block}

theorem outside (h : Atlas n A a) (hne : (region A).Nonempty) :
    hi (region A) + 1 + ((exterior n A).card:ℤ) = n+lo (region A) := by
  have hc := h.cut
  have he : region A = Icc (lo (region A)) (hi (region A)) := by
    ext x
    rw [mem_Icc]
    exact ⟨fun hx => ⟨lo_le hx,le_hi hx⟩,fun ⟨hl,hr⟩ => h.between (lo_mem hne) (hi_mem hne) hl hr⟩
  have hr : (region A).card = (hi (region A)+1-lo (region A)).toNat :=
    (congrArg card he).trans (Int.card_Icc ..)
  have := lo_le (hi_mem hne)
  omega

structure ReachEnds (n : ℕ) (A : Family) (a : ℤ) (I J K U : Block) (g m : ℕ) (P Q : Block) : Prop where
  west : P ∈ A
  east : Q ∈ A
  start : lo P = lo (region A)
  last : hi Q = hi (region A)
  left : lo P + m ≤ a
  right : a + m ≤ hi Q
  early : lo I ≤ g + 1
  late : (n:ℤ) ≤ hi U + g
  inLo : lo P ≤ g+1
  inHi : (n:ℤ) ≤ hi Q + g
  room : hi K - lo J + (exterior n A).card ≤ g

theorem reach (h : Atlas n A a) (hw : Gates n A I J K U g)
    (hp : Pine.Gap A t) (ht : q ≤ t) : ∃ P Q, ReachEnds n A a I J K U g q P Q := by
  obtain ⟨V,hv,W,hw',he,hf⟩ := hp
  have ha : (region A).Nonempty := ⟨a,mem_region.mpr ⟨I,hw.memI,h.centre hw.memI⟩⟩
  obtain ⟨P,hP,h₁⟩ := mem_region.mp (lo_mem ha)
  obtain ⟨Q,hQ,h₂⟩ := mem_region.mp (hi_mem ha)
  have hu (R : Block) (hr : R ∈ A) : lo (region A) ≤ lo R :=
    lo_le (mem_region.mpr ⟨R,hr,lo_mem (h.line hr).ne⟩)
  have hl (R : Block) (hr : R ∈ A) : hi R ≤ hi (region A) :=
    le_hi (mem_region.mpr ⟨R,hr,hi_mem (h.line hr).ne⟩)
  have hp' := (lo_le h₁).antisymm (hu P hP)
  have hq' := (le_hi h₂).antisymm (hl Q hQ)
  have h₃ := hw.size
  have h₄ := outside h ha
  have h₅ := (mem_board.mp (h.sub (lo_mem ha))).1
  have h₆ := (mem_board.mp (h.sub (hi_mem ha))).2
  have h₇ := lo_le (h.centre hw.memJ)
  have h₈ := le_hi (h.centre hw.memK)
  have := hu I hw.memI
  have := hl U hw.memU
  have := hu W hw'
  have := hl W hw'
  have := lo_le (h.centre hv)
  have := le_hi (h.centre hv)
  exact ⟨P,Q,hP,hQ,hp',hq'.symm,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end ShortBound.SealGeometry
end
end Conjectures.Erdos272
