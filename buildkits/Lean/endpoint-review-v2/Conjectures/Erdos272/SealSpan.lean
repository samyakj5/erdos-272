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

theorem span (h : Batch n k s d Z F) (hs : S ∈ F) :
    lo (core S)+(((k-s-1:ℕ):ℤ)*d) ≤ hi (core S) := by
  have hx := (h.line hs).width
  have hc := core_card S
  have hv := h.size hs
  have hh : (fringe S).card ≤ s := h.count hs
  have ht := h.long
  have hw : ((k-s-1:ℕ):ℤ) ≤ ((core S).card:ℤ)-1 := by omega
  have := mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg d)
  omega

theorem wide (h : Batch n k s d Z F) (hs : S ∈ F)
    (hw : g+(pen s d+1)*d ≤ (k-s-1)*d) :
    lo (core S)+g+((pen s d:ℤ)+1)*d ≤ hi (core S) := by
  have := span h hs
  zify at hw
  omega

theorem in_left (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hz : z ∈ fringe S) (hI : I ∈ A) (hzI : z ∈ I)
    (hw : g+(pen s d+1)*d ≤ (k-s-1)*d) (hp : lo I ≤ g+1)
    (hv : lo I+((pen s d:ℤ)+2)*d ≤ a) : lo I ≤ lo (core S) := by
  by_contra! hu
  have hn := wide h hs hw
  have hl := h.line hs
  have hb := (mem_board.mp (h.inside hs (core_sub _ (lo_mem hl.ne)))).1
  have hd := h.step_pos
  let m := ((pen s d:ℤ)+1)*d
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hlb : lo I+m ≤ hi (core S) := by unfold m; omega
  obtain ⟨x,hx,hx',hx''⟩ := after hl (z:=lo I-1) (by omega) (by omega)
  have ht : hi (core S)-m ∈ core S := by
    rw [hl.mem_iff (hi_mem hl.ne)]
    refine ⟨by omega,by omega,?_⟩
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have hq : x+m ≤ hi (core S) := by
    by_contra! hy
    have := hl.sep ht hx (by omega)
    omega
  have hy : x+m ∈ core S := hl.fills hx (hi_mem hl.ne) (by omega) hq (by simp [m])
  have ha := le_hi (l.atlas.centre hI)
  have ht' : x+m ≤ a := by
    unfold m
    rw [add_mul] at hv ⊢
    omega
  apply cut l h hf hs hz hI hzI hx _ hy _ rfl
  all_goals rw [(l.atlas.line hI).interval]; apply mem_Icc.mpr; omega

theorem in_right (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G) (hs : S ∈ F)
    (hz : z ∈ fringe S) (hI : I ∈ A) (hzI : z ∈ I)
    (hw : g+(pen s d+1)*d ≤ (k-s-1)*d) (hp : (n:ℤ) ≤ hi I+g)
    (hv : a+((pen s d:ℤ)+2)*d ≤ hi I) : hi (core S) ≤ hi I := by
  by_contra! hu
  have hn := wide h hs hw
  have hl := h.line hs
  have hb := (mem_board.mp (h.inside hs (core_sub _ (hi_mem hl.ne)))).2
  have hd := h.step_pos
  let m := ((pen s d:ℤ)+1)*d
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hi' : lo (core S)+m ≤ hi I := by unfold m; omega
  obtain ⟨x,hx,hx',hx''⟩ := before hl (z:=hi I+1) (by omega) (by omega)
  have ht : lo (core S)+m ∈ core S := hl.fills (lo_mem hl.ne) (hi_mem hl.ne)
    (by omega) (by omega) (by simp [m])
  have hq : lo (core S) ≤ x-m := by
    by_contra! hy
    have := hl.sep hx ht (by omega)
    omega
  have hy : x-m ∈ core S := by
    rw [hl.mem_iff hx]
    refine ⟨hq,by have := le_hi hx; omega,?_⟩
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_left ..)
  have ha := lo_le (l.atlas.centre hI)
  have ht' : a ≤ x-m := by
    unfold m
    rw [add_mul] at hv
    rw [add_mul]
    omega
  apply cut l h hf hs hz hI hzI hy _ hx _ (sub_add_cancel ..)
  all_goals rw [(l.atlas.line hI).interval]; apply mem_Icc.mpr; omega

end ShortBound.SealGeometry
end
end Conjectures.Erdos272
