module

public import LeanNext.LargeHeightAtlas
public import Conjectures.Erdos272.ReduceRegular24Sum

/-! Keep the original minimum length during the affine compression
of LargeHeightAtlas. The recovery map preserves every row size. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ShortPairRebateAtlas
open Finset WorstPoint
open scoped Classical
noncomputable section

private def pack (c : ℤ) (d : ℕ) (p : ℤ) (S : Block) : Block :=
  Icc ((cell c d S).1 + p) ((cell c d S).2 + p)

private def unpack (c : ℤ) (d : ℕ) (p x : ℤ) := pix c d (x-p)

private theorem recover {c p : ℤ} {d : ℕ} {S : Block} (hs : Line S d) (hc : c ∈ S) :
    (pack c d p S).image (unpack c d p) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hr⟩ := mem_Icc.mp ht
    exact (hs.pix_iff (x := t-p) hc).mpr (by omega)
  · intro hx
    obtain ⟨t,hl,hr,he⟩ := hs.mem_cell hc hx
    refine mem_image.mpr ⟨t+p,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [unpack,add_sub_cancel_right,he]

theorem compress {n d k : ℕ} {F G : Family} (hf : Good F) (hb : Inside n F)
    (hd : 0 < d) (long : G ⊆ longProgressions F k d) :
    ∃ (A : Family) (p : ℤ), Holes.Atlas ((n-1)/d+1) A p ∧ A.card = G.card ∧
      (∀ I ∈ A, k ≤ I.card) ∧
      (A.biUnion (powersetCard 3)).card ≤ (G.biUnion (powersetCard 3)).card := by
  by_cases he : G.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp he]
    refine ⟨∅,0,⟨?_,?_,?_⟩,rfl,?_,le_rfl⟩
    · intro I hi
      exact (notMem_empty _ hi).elim
    · intro I hi
      exact (notMem_empty _ hi).elim
    · intro I hi
      exact (notMem_empty _ hi).elim
    · intro I hi
      exact (notMem_empty _ hi).elim
  have sub : G ⊆ byStep (regular F) d := long.trans (filter_subset ..)
  obtain ⟨c,hc⟩ := byStep_anchor hf Subset.rfl (he.mono sub)
  have hs : Slice G c d :=
    ⟨fun _ h => hc.line (sub h),hc.star.sub sub,fun _ h => hc.size (sub h)⟩
  obtain ⟨l,r,hg⟩ := hs.grid he
  have bound := (hs.bounds (hb.sub (sub.trans (step_sub Subset.rfl d))) hg).2.2
  have width : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  let p := (l:ℤ)+1
  let A := G.image (pack c d p)
  have inv (S : Block) (hm : S ∈ G) :
      (pack c d p S).image (unpack c d p) = S := recover (hs.line hm) (hs.star hm)
  have inj : Function.Injective (unpack c d p) := by
    intro x y h
    have e : x-p = y-p := pix_inj c hd h
    omega
  have size (T : Block) : (T.image (unpack c d p)).card = T.card :=
    card_image_of_injOn (fun _ _ _ _ h => inj h)
  have box (S : Block) (hm : S ∈ G) :=
    mem_box.mp (hg.cells (show cell c d S ∈ cells G c d from mem_image_of_mem _ hm))
  refine ⟨A,p,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro I hi x hx
    obtain ⟨S,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨hl,_⟩,_,hr⟩ := box S hm
    obtain ⟨ha,hb'⟩ := mem_Icc.mp hx
    apply mem_board.mpr
    dsimp [p] at ha hb'
    omega
  · intro I hi
    obtain ⟨S,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨_,hl⟩,hr,_⟩ := box S hm
    exact ap_Icc (by omega)
  · intro I hi
    obtain ⟨S,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨_,hl⟩,hr,_⟩ := box S hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · apply card_image_of_injOn
    intro S hm T ht eq
    exact (inv S hm).symm.trans ((congrArg (fun I : Block => I.image (unpack c d p)) eq).trans
      (inv T ht))
  · intro I hi
    obtain ⟨S,hm,rfl⟩ := mem_image.mp hi
    rw [← size (pack c d p S),inv S hm]
    exact (mem_filter.mp (long hm)).2
  · apply card_le_card_of_injOn (fun T : Block => T.image (unpack c d p))
    · intro T ht
      obtain ⟨I,hi,hT⟩ := mem_biUnion.mp ht
      obtain ⟨S,hm,rfl⟩ := mem_image.mp hi
      obtain ⟨hsub,htc⟩ := mem_powersetCard.mp hT
      refine mem_biUnion.mpr ⟨S,hm,mem_powersetCard.mpr ⟨?_,(size T).trans htc⟩⟩
      intro x hx
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
      rw [← inv S hm]
      exact mem_image_of_mem _ (hsub ht')
    · exact fun _ _ _ _ h => image_injective inj h

end
end Conjectures.Erdos272.Middle.ShortPairRebateAtlas
