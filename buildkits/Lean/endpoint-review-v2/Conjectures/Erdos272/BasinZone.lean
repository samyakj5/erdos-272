module

public import Conjectures.Erdos272.BasinMask

/-! One boundary strip suffices for every possible extra label. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem all_hidden (hz : z ∈ exterior n A) :
    n ≤ (away n A z).card := by
  have hs : board n ⊆ away n A z :=
    fun _ hy => mem_away.mpr ⟨hy,fun I hI hzI _ => (mem_sdiff.mp hz).2 (mem_region.mpr ⟨I,hI,hzI⟩)⟩
  exact (card_board _).symm.le.trans (card_le_card hs)

theorem include_exterior (he : (k-s-2)*d ≤ n) :
    exterior n A ⊆ Holes.allowed n A ((k-s-2)*d) :=
  fun _ hz => mem_allowed.mpr ⟨(mem_sdiff.mp hz).1,he.trans (all_hidden hz)⟩

theorem full (hp : (k-s-2)*d ≤ (exterior n A).card) :
    zone n k s d A a ⊆ Holes.allowed n A ((k-s-2)*d) := by
  intro z hz
  have hs : exterior n A ⊆ away n A z :=
    fun _ hy => mem_away.mpr ⟨(mem_sdiff.mp hy).1,fun I hI _ hyI =>
      (mem_sdiff.mp hy).2 (mem_region.mpr ⟨I,hI,hyI⟩)⟩
  exact mem_allowed.mpr ⟨(mem_allowed.mp (zone_sub hz)).1,hp.trans (card_le_card hs)⟩

theorem one_end (hw : Budget k s d A a) (he : (k-s-2)*d ≤ n) :
    (zone n k s d A a).card ≤ (Holes.allowed n A ((k-s-2)*d)).card + (s+1)*d := by
  by_cases ht : (k-s-2)*d ≤ (exterior n A).card
  · exact (card_le_card (full ht)).trans (Nat.le_add_right ..)
  let Z := zone n k s d A a \ Holes.allowed n A ((k-s-2)*d)
  have he₀ : Z.card + (Holes.allowed n A ((k-s-2)*d)).card =
      (zone n k s d A a).card := card_sdiff_add_card_eq_card fresh_sub
  suffices hcard : Z.card ≤ (s+1)*d by omega
  have hs (z : ℤ) (hz : z ∈ Z) : z ∈ region A := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact Classical.byContradiction (fun h => hz' (include_exterior he (mem_sdiff.mpr
      ⟨(mem_allowed.mp (zone_sub hz)).1,h⟩)))
  have hnon : 0 ≤ ((s:ℤ)+1)*d := by positivity
  have hh := sides n A a
  have hv := Nat.mul_le_mul_right d (show k-s-2 ≤ 2*(k-2*s-2) by have := hw.1; omega)
  rw [mul_assoc] at hv
  by_cases hp : (k-2*s-2)*d ≤ (leftPart n A a).card
  · have hq : Z ⊆ Ico (lo (region A)) (lo (region A)+((s:ℤ)+1)*d) := by
      intro z hz
      have h₁ := lo_le (hs _ hz)
      obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
      rcases (mem_filter.mp hz).2 hw with h|h|h
      · exact (hz' h).elim
      · omega
      exact mem_Ico.mpr ⟨h₁,h.2.2⟩
    apply (card_le_card hq).trans
    rw [Int.card_Ico]
    zify
    omega
  have hq : Z ⊆ Ioc (hi (region A)-((s:ℤ)+1)*d) (hi (region A)) := by
    intro z hz
    have h₁ := le_hi (hs _ hz)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    rcases (mem_filter.mp hz).2 hw with h|h|h
    · exact (hz' h).elim
    · exact mem_Ioc.mpr ⟨h.2.2,h₁⟩
    omega
  apply (card_le_card hq).trans
  rw [Int.card_Ioc]
  zify
  omega

end ShortBound.Basin

end
end Conjectures.Erdos272
