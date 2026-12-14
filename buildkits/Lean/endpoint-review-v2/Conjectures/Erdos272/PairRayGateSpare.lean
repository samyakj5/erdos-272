module

public import Conjectures.Erdos272.PairRayGateTraps

/-! A second trapped member supplies a spare primitive pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

theorem spent_intro (hS : S ∈ poolRows F n c) (hd : 0 < d)
    (hx : pix c d x ∈ S) (hy : pix c d y ∈ S)
    (hx' : x ≠ 0) (hy' : y ≠ 0) (hxy : x < y) (hg : Int.gcd x y = 1)
    (ho : expandPair c d (x,y) ∉ openings F n c) :
    expandPair c d (x,y) ∈ spent F n c d := by
  have hx0 : pix c d x ≠ c := fun h => hx' (pix_inj _ hd (h.trans (pix_zero ..).symm))
  have hy0 : pix c d y ≠ c := fun h => hy' (pix_inj _ hd (h.trans (pix_zero ..).symm))
  refine mem_sdiff.mpr ⟨mem_tokens.mpr ⟨mem_covered.mpr
    ⟨S,hS,mem_links.mpr ⟨hx,hy,hx0,hy0,(pix_lt hd).mpr hxy⟩⟩,?_⟩,ho⟩
  simp [spanStep,expandPair,pix,Int.gcd_mul_left,hg]

theorem Gap.spare (h : Gap S c d y) (hs : S ∈ locked F n c) (hf : Good F)
    (hl : c+4*d < y) (hx : c+4*d ∈ S) : expandPair c d (3,4) ∈ spent F n c d := by
  have e1 : pix c d 3 = c+3*d := by unfold pix; ring
  have e2 : pix c d 4 = c+4*d := by unfold pix; ring
  have hsc := front_sub _ _ h.centre
  apply spent_intro (S := S) (mem_union_right _ hs) h.line.pos
  · rw [e1]; exact h.third hl
  · rwa [e2]
  · decide
  · decide
  · decide
  · decide
  · apply no_opening hf (locked_mem hs) hsc h.line h.centre (3:ℤ)
    intro z hz hz'
    change z < pix c d 4 at hz'
    rw [e2] at hz'
    exact mem_front.mpr ⟨hz,hz'.trans hl⟩

theorem Gap.keep (h : Gap S c d y) (hs : S ∈ locked F n c) (hf : Good F)
    (hl : c+4*d < y) : expandPair c d (2,3) ∈ spent F n c d := by
  have e1 : pix c d 2 = c+2*d := by unfold pix; ring
  have e2 : pix c d 3 = c+3*d := by unfold pix; ring
  have hsc := front_sub _ _ h.centre
  apply spent_intro (S := S) (mem_union_right _ hs) h.line.pos
  · rw [e1]; exact h.second
  · rw [e2]; exact h.third hl
  · decide
  · decide
  · decide
  · decide
  · apply no_opening hf (locked_mem hs) hsc h.line h.centre (2:ℤ)
    intro z hz hz'
    change z < pix c d 3 at hz'
    rw [e2] at hz'
    exact mem_front.mpr ⟨hz,by omega⟩

theorem fourth_forbidden (hf : Good F) (hs : S ∈ locked F n c)
    (h : Gap S c d (c+4*d)) (ht : T ∈ byStep (regular (through F c)) d) :
    c+4*d ∉ T := by
  obtain ⟨ht',hd⟩ := mem_byStep.mp ht
  obtain ⟨hu,hap,_⟩ := mem_regular.mp ht'
  obtain ⟨htf,hct⟩ := mem_through.mp hu
  have hl : Line T d := hd ▸ hap.line
  intro h4
  have hp := hl.pos
  have h1 := hl.next hct h4 (by omega)
  have eq := hf.unique (locked_mem hs) htf (front_sub _ _ h.centre) h.first
    h.finish hct h1 h4 h.unspanned
  exact (mem_crooked.mp (mem_filter.mp hs).1).2 (eq.symm ▸ hap)

theorem spent_subset (hA : A ⊆ poolRows F n c) :
    tokens A c d \ openings F n c ⊆ spent F n c d := by
  intro i hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hi,hd⟩ := mem_tokens.mp hi
  exact mem_sdiff.mpr ⟨mem_tokens.mpr ⟨covered_mono c hA hi,hd⟩,hn⟩

theorem regular_outside (h : Cut F n c a) (hf : Good F) (hd : 0 < d) :
    (byStep (regular (through F c)) d).card ≤
      (tokens (byStep (regular (through F c)) d) c d \ openings F n c).card :=
  h.regular_pay hf (regular_slice (star_through ..) _)
    ((byStep_sub ..).trans (regular_sub ..)) hd

theorem short_endpoint (hf : Good F) (hs : S ∈ locked F n c)
    (h : Gap S c d (c+4*d)) (ho : (c+2*d,y) ∈ openings F n c)
    (ht : T ∈ byStep (regular (through F c)) d) : (cell c d T).2 = 3 := by
  have ha := regular_slice (star_through F c) d
  have hT := ha.line ht
  have hc := ha.star ht
  have hp := hT.pos
  have hq := open_mem ho
  dsimp only at hq
  have ht' := through_sub _ _ (regular_sub _ (byStep_sub _ _ ht))
  obtain ⟨z,hz,hz'⟩ := hf.hits ht' hq hT.ne
  have h1 := (mem_Ioo.mp hz').1
  obtain ⟨i,_,hi,he⟩ := hT.mem_cell hc hz
  have h2 : pix c d 2 < pix c d i := by
    rw [he,show pix c d 2 = c+2*d by unfold pix; ring]
    exact h1
  have h3 := (pix_lt hp).mp h2
  have h4 := hT.cell_zero hc
  by_contra hn
  have h5 : pix c d 4 ∈ T := (hT.pix_iff hc).mpr (by omega)
  rw [show pix c d 4 = c+4*d by unfold pix; ring] at h5
  exact fourth_forbidden hf hs h ht h5

def column (i : ℤ) : Pair := if i = 0 then (1,2) else (i,1)

theorem column_ne (x : ℤ) : column x ≠ (2,3) := by unfold column; split <;> simp

theorem column_inj : Function.Injective column := by
  intro i j he
  unfold column at he
  split_ifs at he <;> simp_all

theorem column_spent (hf : Good F) (hs : S ∈ byStep (regular (through F c)) d)
    (he : (cell c d S).2 = 3) :
    expandPair c d (column (cell c d S).1) ∈ spent F n c d := by
  have ha := regular_slice (star_through F c) d
  have hl := ha.line hs
  have hc := ha.star hs
  have h0 := hl.cell_zero hc
  have hp := regular_sub_pool F n c d hs
  have h1 : pix c d 1 ∈ S := (hl.pix_iff hc).mpr (by omega)
  unfold column
  split
  · have h2 : pix c d 2 ∈ S := (hl.pix_iff hc).mpr (by omega)
    apply spent_intro hp hl.pos h1 h2 (by decide) (by decide) (by decide) (by decide)
    exact no_opening hf (through_sub _ _ (pool_sub _ _ _ hp)) hc hl hc 1 (fun _ hz _ => hz)
  · rename_i hn
    have hh : pix c d (cell c d S).1 ∈ S := (hl.pix_iff hc).mpr (by omega)
    apply spent_intro hp hl.pos hh h1 hn (by decide) (by omega) (by simp)
    intro hbad
    have hx : c < pix c d (cell c d S).1 := open_start hbad
    have hy : pix c d (cell c d S).1 ≤ pix c d 0 := (pix_le hl.pos).mpr h0.1
    rw [pix_zero] at hy
    omega

end GatePay

end
end Conjectures.Erdos272
