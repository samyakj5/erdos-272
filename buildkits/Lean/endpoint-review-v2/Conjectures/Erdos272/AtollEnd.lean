module

public import Conjectures.Erdos272.AtollFan
public import Conjectures.Erdos272.Band

/-! If the fringe point lies beyond either end, almost the entire core is hidden. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Atoll
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem no_right (hp : Longest S P) (hd : Line P d)
    (hx : x ∈ P) (hy : x+d ∈ S) : x+d ∈ P := by
  let R := seqAP x d 2
  have hr : R ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hw
    interval_cases i
    · simpa using hp.sub hx
    · simpa using hy
  have hu : x ∈ R := mem_seqAP.mpr ⟨0,by decide,by ring⟩
  exact hp.no_extend hd (seqAP_line _ hd.pos (by decide : 0 < 2)) hr hx hu
    (mem_seqAP.mpr ⟨1,by decide,by ring⟩)

theorem span (h : Batch n k s d Z G) (hs : S ∈ G) :
    ((k-s-1:ℕ):ℤ)*d ≤ hi (core S) - lo (core S) := by
  rw [(h.line hs).width]
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  have hf : (fringe S).card ≤ s := h.count hs
  have := h.size hs
  have := core_card S
  have := h.core_size hs
  omega

theorem hidden (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S)  :
    (z ≤ lo (core S)-d → Icc (lo (core S)+d) (hi (core S)) ⊆ away n A z) ∧
    (hi (core S)+d ≤ z → Icc (lo (core S)) (hi (core S)-d) ⊆ away n A z) := by
  have hm := h.long
  have hp := h.step_pos
  have hk := h.positive hs
  have hv := h.count hs
  have hh := span h hs
  rw [show k-s-1=k-s-2+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hh
  have hl := h.line hs
  have hx := lo_mem hl.ne
  have hy := hi_mem hl.ne
  have hb := h.inside hs (core_sub _ hx)
  have he := h.inside hs (core_sub _ hy)
  have hd : 0 ≤ ((k-s-2:ℕ):ℤ)*d := by positivity
  have hr : lo (core S) < hi (core S) := by omega
  have H := core_longest (h.ne hs)
  have Hs := mem_union_left A (hf hs)
  constructor
  · intro hleft
    have hc : Icc (lo (core S)+d) (hi (core S)) ⊆ away n A z := by
      intro y hy'
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy'
      refine mem_away.mpr ⟨solid_board n hb he (by omega) h₂,?_⟩
      intro I hI hzI hyI
      have hL := l.atlas.line hI
      have hn : S ≠ I := by rintro rfl; exact l.crooked (hf hs) hL.ap
      obtain ⟨e,he⟩ := l.good Hs (mem_union_right G hI) hn
      have hx' : lo (core S) ∈ S ∩ I := mem_inter.mpr
        ⟨core_sub _ hx,segment hL hzI hyI (by omega) (by omega)⟩
      have hy' : lo (core S)+d ∈ S ∩ I := mem_inter.mpr
        ⟨core_sub _ (hl.next hx hy hr),segment hL hzI hyI (by omega) h₁⟩
      have hz' : z ∈ S ∩ I := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzI⟩
      have hdv : (e:ℤ) ∣ d := by simpa using he.divides hx' hy'
      have hi : lo (core S)-d ∈ S ∩ I := by
        rw [he.mem_iff hx']
        refine ⟨(lo_le hz').trans hleft,le_trans (by omega) (le_hi hx'),?_⟩
        simpa using dvd_neg.mpr hdv
      have := lo_le (no_left H hl hx (mem_inter.mp hi).1)
      omega
    exact hc
  intro hright
  have hc : Icc (lo (core S)) (hi (core S)-d) ⊆ away n A z := by
    intro y hy'
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy'
    refine mem_away.mpr ⟨solid_board n hb he h₁ (by omega),?_⟩
    intro I hI hzI hyI
    have hL := l.atlas.line hI
    have hn : S ≠ I := by rintro rfl; exact l.crooked (hf hs) hL.ap
    obtain ⟨e,he⟩ := l.good Hs (mem_union_right G hI) hn
    have hy' : hi (core S) ∈ S ∩ I := mem_inter.mpr
      ⟨core_sub _ hy,segment hL hyI hzI (by omega) (by omega)⟩
    have hx' : hi (core S)-d ∈ S ∩ I := mem_inter.mpr
      ⟨core_sub _ (hl.prev hx hy hr),segment hL hyI hzI h₂ (by omega)⟩
    have hz' : z ∈ S ∩ I := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzI⟩
    have hdv : (e:ℤ) ∣ d := by simpa using he.divides hx' hy'
    have hi : hi (core S)+d ∈ S ∩ I := by
      rw [he.mem_iff hy']
      exact ⟨(lo_le hy').trans (by omega),hright.trans (le_hi hz'),by simpa using hdv⟩
    have := le_hi (no_right H hl hy (mem_inter.mp hi).1)
    omega
  exact hc

theorem local_mark (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hs : S ∈ F) (hz : z ∈ fringe S) (hn : (away n A z).card < (k-s-2)*d) :
    lo (core S)-d < z ∧ z < hi (core S)+d := by
  have hm := h.long
  have hp := h.step_pos
  have hk := h.positive hs
  have hv := h.count hs
  have hh := span h hs
  rw [show k-s-1=k-s-2+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hh
  have ht : ((away n A z).card:ℤ) < ((k-s-2:ℕ):ℤ)*d := by exact_mod_cast hn
  have hx := hidden l h hf hs hz
  constructor
  · by_contra! hleft
    have hc := hx.1 hleft
    have := card_le_card hc
    rw [Int.card_Icc] at this
    omega
  by_contra! hright
  have hc := hx.2 hright
  have := card_le_card hc
  rw [Int.card_Icc] at this
  omega

end ShortBound.Atoll

end
end Conjectures.Erdos272
