module

public import Conjectures.Erdos272.SealSpan
public import Conjectures.Erdos272.SealGates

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

theorem common (h : Batch n k s d Z F)
    (hs : S ∈ column F d c) (ht : T ∈ column F d c)
    (hx : x ∈ core S) (hl : lo (core T) ≤ x) (hr : x ≤ hi (core T)) :
    x ∈ T := by
  have hv := h.line (mem_column.mp ht).1
  apply core_sub T
  rw [hv.mem_iff (lo_mem hv.ne)]
  exact ⟨hl,hr,stripe_grid n d c (h.in_stripe ht (lo_mem hv.ne)) (h.in_stripe hs hx)⟩

theorem west (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hw : Gates n A I J K U g) (he : ReachEnds n A a I J K U g ((pen s d+2)*d) P Q)
    (hb : g+(pen s d+1)*d ≤ (k-s-1)*d)
    (hs : S ∈ column F d c) (ht : T ∈ column F d c) (hne : S ≠ T)
    (hz : z ∈ fringe S) (htz : z ∈ fringe T) (hzP : z ∈ P)
    (hl : hi (core S) ≤ hi (core T)) :
    (k-s-1)*d+(exterior n A).card+2 ≤ g+(pen s d+2)*d := by
  have hs' := (mem_column.mp hs).1
  have ht' := (mem_column.mp ht).1
  have hm := in_left l h hf hs' hz he.west hzP hb he.inLo (by simpa using he.left)
  have htK : lo (core T) ≤ hi K := by
    rcases force_right l h hf ht' hw with h'|h'
    · have := wide h ht' hb
      have := he.late
      have := (mem_board.mp (h.inside ht' (core_sub _ (hi_mem (h.line ht').ne)))).2
      omega
    exact h'
  have ha := le_hi (l.atlas.centre hw.memK)
  have hJ := lo_le (l.atlas.centre hw.memJ)
  apply count h hs' (a:=a-d) (b:=hi K) (by omega) (by have := he.room; omega)
  intro x hx hy hno
  constructor
  · by_contra! hp
    have h₁ := lo_le hx
    have h₂ := le_hi (l.atlas.centre he.west)
    have hd := h.step_pos
    apply hno
    have hp' := l.good (mem_union_left _ (hf hs')) (mem_union_right _ he.west)
      (show S ≠ P from fun e => l.crooked (hf hs') (e.symm ▸ (l.atlas.line he.west).ap))
    apply mark h hs' hp' inter_subset_left hz
      (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzP⟩) hx
    · exact mem_inter.mpr ⟨core_sub S hx,by rw [(l.atlas.line he.west).interval]; exact mem_Icc.mpr (by omega)⟩
    exact mem_inter.mpr ⟨core_sub S hy,by rw [(l.atlas.line he.west).interval]; exact mem_Icc.mpr (by omega)⟩
  by_contra! hq
  have h₁ := le_hi hy
  apply hno
  exact mark h hs' (h.good hs' ht' hne) inter_subset_left hz
    (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp htz).1⟩) hx
    (mem_inter.mpr ⟨core_sub S hx,common h hs ht hx (by omega) (by omega)⟩)
    (mem_inter.mpr ⟨core_sub S hy,common h hs ht hy (by omega) (by omega)⟩)

theorem east (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hw : Gates n A I J K U g) (he : ReachEnds n A a I J K U g ((pen s d+2)*d) P Q)
    (hb : g+(pen s d+1)*d ≤ (k-s-1)*d)
    (hs : S ∈ column F d c) (ht : T ∈ column F d c) (hne : S ≠ T)
    (hz : z ∈ fringe S) (htz : z ∈ fringe T) (hzQ : z ∈ Q)
    (hl : lo (core T) ≤ lo (core S)) :
    (k-s-1)*d+(exterior n A).card+2 ≤ g+(pen s d+2)*d := by
  have hs' := (mem_column.mp hs).1
  have ht' := (mem_column.mp ht).1
  have hm := in_right l h hf hs' hz he.east hzQ hb he.inHi (by simpa using he.right)
  have htJ : lo J ≤ hi (core T) := by
    rcases force_left l h hf ht' hw with h'|h'
    · have := wide h ht' hb
      have := he.early
      have := (mem_board.mp (h.inside ht' (core_sub _ (lo_mem (h.line ht').ne)))).1
      omega
    exact h'
  have ha := le_hi (l.atlas.centre hw.memK)
  have hJ := lo_le (l.atlas.centre hw.memJ)
  apply count h hs' (a:=lo J-d) (b:=a) (by omega) (by have := he.room; omega)
  intro x hx hy hno
  constructor
  · by_contra! hq
    have h₁ := lo_le hx
    apply hno
    exact mark h hs' (h.good hs' ht' hne) inter_subset_left hz
      (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp htz).1⟩) hx
      (mem_inter.mpr ⟨core_sub S hx,common h hs ht hx (by omega) (by omega)⟩)
      (mem_inter.mpr ⟨core_sub S hy,common h hs ht hy (by omega) (by omega)⟩)
  by_contra! hp
  have h₁ := le_hi hy
  have h₂ := lo_le (l.atlas.centre he.east)
  apply hno
  have hp' := l.good (mem_union_left _ (hf hs')) (mem_union_right _ he.east)
    (show S ≠ Q from fun e => l.crooked (hf hs') (e.symm ▸ (l.atlas.line he.east).ap))
  apply mark h hs' hp' inter_subset_left hz
    (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hzQ⟩) hx
  · exact mem_inter.mpr ⟨core_sub S hx,by rw [(l.atlas.line he.east).interval]; exact mem_Icc.mpr (by omega)⟩
  exact mem_inter.mpr ⟨core_sub S hy,by rw [(l.atlas.line he.east).interval]; exact mem_Icc.mpr (by omega)⟩

end ShortBound.SealGeometry
end
end Conjectures.Erdos272
