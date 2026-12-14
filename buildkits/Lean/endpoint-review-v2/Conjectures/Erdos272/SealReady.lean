module

public import Conjectures.Erdos272.SealFlank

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

/- Once the available central span is this short, a label repeated
   within a single residue class must lie outside the interval union. -/
def ready (N M k s d Δ α u : ℕ) : Prop :=
  4*Δ ≤ unit ∧ suitable N u (pen s d+1) d ∧
    bill Δ α*M/unit + (pen s d+1)*d ≤ (k-s-1)*d ∧
    bill Δ α*M/unit + (pen s d+2)*d ≤ (k-s-1)*d + 1 + up (α*N) unit

theorem one (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hb : Pine.Band n A α β) (hr : Valid Δ α β u) (hd : ready N M k s d Δ α u)
    (hN : 300 ≤ N) (hn : N ≤ n) (hm : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hz : z ∈ region A) :
    (fans (column F d c) z).card ≤ 1 := by
  obtain ⟨hx,hy,hv,hq⟩ := hd
  obtain ⟨r,hw,_,hp⟩ := Atoll.gap l.atlas hN hn hu hb hr hy
  obtain ⟨Y,hY,_⟩ := mem_region.mp hz
  obtain ⟨I,J,K,U,g,hg,ht⟩ := Trestle.gates l.atlas (show A.Nonempty from ⟨Y,hY⟩)
  obtain ⟨P,Q,he⟩ := reach l.atlas hg hp hw
  have hδ : (n+1)^2*unit ≤ 4*A.card*unit+4*Δ*n^2 := by
    rw [← l.atlas.eq,add_mul]
    omega
  have hl : g ≤ bill Δ α*M/unit := (Nat.le_div_iff_mul_le unit_pos).mpr
    ((ht.bill_le (by omega) hb.low hδ).trans (Nat.mul_le_mul_left _ hm))
  have hu' : up (α*N) unit ≤ (exterior n A).card := by
    have := (Nat.mul_le_mul_left α hn).trans hb.low
    unfold up unit at *
    omega
  have hw' : g+(pen s d+1)*d ≤ (k-s-1)*d := by omega
  have hx' : g+(pen s d+2)*d < (k-s-1)*d+(exterior n A).card+2 := by omega
  apply card_le_one.mpr
  intro S hs T ht'
  obtain ⟨hs,hS⟩ := mem_filter.mp hs
  obtain ⟨ht',hT⟩ := mem_filter.mp ht'
  by_contra heq
  rcases le_total z a with hleft|hright
  · have hzP : z ∈ P := by
      rw [(l.atlas.line he.west).interval,mem_Icc,he.start]
      exact ⟨lo_le hz,hleft.trans (le_hi (l.atlas.centre he.west))⟩
    rcases le_total (hi (core S)) (hi (core T)) with hst|hst
    · exact hx'.not_ge (west l h hf hg he hw' hs ht' heq hS hT hzP hst)
    exact hx'.not_ge (west l h hf hg he hw' ht' hs (Ne.symm heq) hT hS hzP hst)
  have hzQ : z ∈ Q := by
    rw [(l.atlas.line he.east).interval,mem_Icc,he.last]
    exact ⟨(lo_le (l.atlas.centre he.east)).trans hright,le_hi hz⟩
  rcases le_total (lo (core T)) (lo (core S)) with hst|hst
  · exact hx'.not_ge (east l h hf hg he hw' hs ht' heq hS hT hzQ hst)
  exact hx'.not_ge (east l h hf hg he hw' ht' hs (Ne.symm heq) hT hS hzQ hst)

theorem exposed_eq (n : ℕ) (A : Family) : Holes.allowed n A n = exterior n A := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨hb,hy⟩ := mem_allowed.mp hz
    have he : away n A z = board n := eq_of_subset_of_card_le (filter_subset ..)
      (by rw [card_board]; exact hy)
    have hh := mem_away.mp (show z ∈ away n A z from he.symm ▸ hb)
    refine mem_sdiff.mpr ⟨hb,?_⟩
    intro h
    obtain ⟨W,hw,hz⟩ := mem_region.mp h
    exact hh.2 W hw hz hz
  intro z hz
  obtain ⟨hb,hz⟩ := mem_sdiff.mp hz
  refine mem_allowed.mpr ⟨hb,?_⟩
  apply le_trans (card_board n).ge
  apply card_le_card
  exact fun w hw => mem_away.mpr ⟨hw,fun I hI hIz _ => hz (mem_region.mpr ⟨I,hI,hIz⟩)⟩

end ShortBound.SealGeometry
end
end Conjectures.Erdos272
