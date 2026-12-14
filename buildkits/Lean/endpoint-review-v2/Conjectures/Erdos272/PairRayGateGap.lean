module

public import Conjectures.Erdos272.PairRayGateGrid

/-! The first upper endpoint of an unspanned pair leaves a gap after a complete progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

def front (S : Block) (y : ℤ) := S ∩ Icc (lo S) (y-1)

theorem mem_front : z ∈ front S y ↔ z ∈ S ∧ z < y := by
  rw [front,mem_inter,mem_Icc]
  exact ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,lo_le h.1,by omega⟩⟩

theorem front_sub (S : Block) (y : ℤ) : front S y ⊆ S := inter_subset_left

/-- The last occupied point below y is followed by a gap at least twice the
step of the front. It lies at least halfway from the centre to y. -/
structure Gap (S : Block) (c : ℤ) (d : ℕ) (y : ℤ) : Prop where
  line : Line (front S y) d
  centre : c ∈ front S y
  finish : y ∈ S
  room : c + 2*d ≤ hi (front S y)
  jump : hi (front S y) + 2*d ≤ y
  half : y - c ≤ 2 * (hi (front S y) - c)

/-- Choose the least possible upper endpoint. Earlier points are all spanned. -/
theorem first_gap (hc : c ∈ S) (hn : ¬ AP S) (ht : Trapped S c (openings F n c)) :
    ∃ x y, c < x ∧ x ∈ front S y ∧ y ∈ S ∧ ¬ Spans S c x y ∧ AP (front S y) := by
  let M := (links c S).filter fun i => ¬ Spans S c i.1 i.2
  have hne : M.Nonempty := by
    obtain ⟨u,hu,hu',v,hv,hv',huv,hs⟩ := private_pair hc hn
    exact ⟨(u,v),mem_filter.mpr ⟨mem_links.mpr ⟨hu,hv,hu',hv',huv⟩,hs⟩⟩
  obtain ⟨⟨x,y⟩,hi,hmin⟩ := exists_min_image _ Prod.snd hne
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  obtain ⟨hx,hy,hxc,hyc,hxy⟩ := mem_links.mp hi
  dsimp only at hs hx hy hxc hyc hxy hmin
  have hcx : c < x := open_start (ht _ hx hxc _ hy hyc hxy hs)
  have hfr : ∀ a ∈ front S y, a ≠ c → ∀ b ∈ front S y, b ≠ c → a < b →
      Spans S c a b := by
    intro a ha hac b hb hbc hab
    obtain ⟨ha,_⟩ := mem_front.mp ha
    obtain ⟨hb,hby⟩ := mem_front.mp hb
    by_contra hbad
    have j : (a,b) ∈ M := mem_filter.mpr ⟨mem_links.mpr ⟨ha,hb,hac,hbc,hab⟩,hbad⟩
    exact hby.not_ge (hmin _ j)
  refine ⟨x,y,hcx,mem_front.mpr ⟨hx,hxy⟩,hy,hs,?_⟩
  have hc' : c ∈ front S y := mem_front.mpr ⟨hc,hcx.trans hxy⟩
  apply ap_of_spans hc'
  intro a ha hac b hb hbc hab
  have ht : lo S ≤ y-1 := by have := lo_le hc; omega
  apply Spans.restrict _ (ap_Icc ht).ap (mem_inter.mp hc').2
    (mem_inter.mp ha).2 (mem_inter.mp hb).2
  rcases lt_or_gt_of_ne hab with h|h
  · exact hfr a ha hac b hb hbc h
  · exact (hfr b hb hbc a ha hac h).flip

theorem jump_two (he : 0 < e) (hde : d ∣ e) (hne : e ≠ d) :
    2*d ≤ e := by
  obtain ⟨k,rfl⟩ := hde
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  nlinarith

theorem gap_exists (hf : Good F) (hS : S ∈ through F c) (hn : ¬ AP S)
    (ht : Trapped S c (openings F n c)) : ∃ d y, Gap S c d y := by
  obtain ⟨hs,hc⟩ := mem_through.mp hS
  obtain ⟨x,y,hcx,hx,hy,hns,d,hl⟩ := first_gap hc hn ht
  have hxy := (mem_front.mp hx).2
  have hc' : c ∈ front S y := mem_front.mpr ⟨hc,hcx.trans hxy⟩
  let v := hi (front S y)
  have hv : v ∈ front S y := hi_mem hl.ne
  have hxv : x ≤ v := le_hi hx
  obtain ⟨hvs,hvy⟩ := mem_front.mp hv
  have hmax : ∀ z ∈ S, z < y → z ≤ v :=
    fun z hz hzy => le_hi (mem_front.mpr ⟨hz,hzy⟩)
  have hsp : Spans S c v y := by
    by_contra hbad
    have hq := ht v hvs (by omega) y hy (by omega) hvy hbad
    have hI := open_mem hq
    dsimp only at hI
    obtain ⟨z,hz,hz'⟩ := hf.hits hs hI ⟨c,hc⟩
    exact (mem_Ioo.mp hz').1.not_ge (hmax z hz (mem_Ioo.mp hz').2)
  obtain ⟨P,hP,⟨e,hpe⟩,hcP,hvP,hyP⟩ := hsp
  have he := hpe.pos
  have hvy' : v+(e:ℤ) = y := by
    have hnext := hP (hpe.next hvP hyP hvy)
    have hsep := hpe.sep hvP hyP hvy
    by_contra h
    have := hmax _ hnext (by omega)
    omega
  have hce : c+(e:ℤ) ≤ v := by have := hpe.sep hcP hvP (by omega); omega
  have hs' : c+(e:ℤ) ∈ front S y := mem_front.mpr
    ⟨hP (hpe.next hcP hvP (by omega)),by omega⟩
  have hdv : d ∣ e := Int.natCast_dvd_natCast.mp (by simpa using hl.divides hc' hs')
  have hne : e ≠ d := by
    rintro rfl
    exact hns ⟨front S y ∪ P, union_subset (front_sub ..) hP, (hl.join hpe hc' hcP).ap,
      mem_union_left _ hc',mem_union_left _ hx,mem_union_right _ hyP⟩
  have h2 := jump_two he hdv hne
  refine ⟨d,y,hl,hc',hy,?_,?_,?_⟩ <;> unfold v at * <;> omega

end GatePay

end
end Conjectures.Erdos272
