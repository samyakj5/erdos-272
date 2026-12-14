module

public import Conjectures.Erdos272.Ramp23Plus
public import Conjectures.Erdos272.SkerryMiniTree

/-! Combine the first eight reserve steps with a variable truncation of the remaining grids. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ReserveGrid Dominant
variable {F : Family} {n d v : ℕ} {c : ℤ} {B : Block}

def trim (v : ℕ) := if 46 ≤ v then 5 else if 40 ≤ v then 6 else 8

def charge (n v : ℕ) := ∑ d ∈ Icc (trim v+1) ((n-1)/(v-1)), capacity v ((n-1)/d)

def bill (n v : ℕ) :=
  4*(37*n + 2070*min (trim v) ((n-1)/(v-1)) + 5954) + 23*charge n v

set_option maxHeartbeats 4200000 in
theorem trimmed (w : Witness F n c B) (hl : 300 ≤ n) (hu : n ≤ 368)
    (hv : 9 ≤ v) (hh : v ≤ B.card) (hs : v ≤ n) :
    4*(20*(crooked (through F c)).card + 23*(regular F).card + (ordinary F).card) ≤
      80*(n-1).choose 2 + bill n v := by
  have htr : 5 ≤ trim v ∧ trim v ≤ 8 := by unfold trim; split_ifs <;> omega
  let a := (n-1)/(v-1)
  let E := (Icc (trim v+1) a).biUnion (longProgressions F v)
  let G := F \ E
  have sub : G ⊆ F := sdiff_subset
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega : 0 < v-1)).mpr (by omega)
  have hE : 4*E.card ≤ charge n v := by
    apply (Nat.mul_le_mul_left 4 card_biUnion_le).trans
    rw [mul_sum]
    exact sum_le_sum (fun d hd => step_capacity w (by omega) (by have := (mem_Icc.mp hd).1;omega))
  have mode : ∀ S ∈ E, AP S ∧ trim v+1 ≤ step S := by
    intro S hs
    obtain ⟨d,hd,hr⟩ := mem_biUnion.mp hs
    obtain ⟨hr,he⟩ := mem_byStep.mp (mem_filter.mp hr).1
    exact ⟨(mem_regular.mp hr).2.1,he.symm ▸ (mem_Icc.mp hd).1⟩
  have hold : Limited G c (min (trim v) a) := by
    intro S hs
    obtain ⟨hr,hc⟩ := mem_avoids.mp hs
    obtain ⟨hs,hap,h3⟩ := mem_regular.mp hr
    have hr' := mem_regular.mpr ⟨sub hs,hap,h3⟩
    have ht := hh.trans (w.lower S (mem_avoids.mpr ⟨sub hs,hc⟩))
    have hlim := limited w.inside w.lower (by omega) S (mem_avoids.mpr ⟨hr',hc⟩)
    have hmax : (n-1)/(B.card-1) ≤ a := Nat.div_le_div_left (by omega) (by omega)
    by_contra! he
    apply (mem_sdiff.mp hs).2
    exact mem_biUnion.mpr ⟨step S,mem_Icc.mpr ⟨by omega,by omega⟩,mem_filter.mpr
      ⟨mem_byStep.mpr ⟨hr',rfl⟩,ht⟩⟩
  have hr := Ramp23.weightedA (w.good.sub sub) (w.inside.sub sub) w.point (by omega) (by omega)
    (by omega) (by omega) hold
  have hR : (crooked (through F c)).card ≤ (crooked (through G c)).card := by
    apply card_le_card
    intro S hs
    obtain ⟨hS,ha⟩ := mem_crooked.mp hs
    obtain ⟨hF,hc⟩ := mem_through.mp hS
    exact mem_crooked.mpr ⟨mem_through.mpr ⟨mem_sdiff.mpr ⟨hF,fun e => ha (mode _ e).1⟩,hc⟩,ha⟩
  have hO : (ordinary F).card ≤ (ordinary G).card := by
    apply card_le_card
    intro S hs
    obtain ⟨hS,he⟩ := mem_byStep.mp hs
    obtain ⟨hF,hp⟩ := mem_regular.mp hS
    have h' : S ∉ E := by intro h; have := (mode S h).2;omega
    exact mem_byStep.mpr ⟨mem_regular.mpr ⟨mem_sdiff.mpr ⟨hF,h'⟩,hp⟩,he⟩
  have hA : (regular F).card ≤ (regular G).card + E.card := by
    apply count_union
    intro S hs
    obtain ⟨hS,ha⟩ := mem_regular.mp hs
    by_cases he : S ∈ E
    · exact .inr he
    exact .inl (mem_regular.mpr ⟨mem_sdiff.mpr ⟨hS,he⟩,ha⟩)
  unfold bill
  unfold a at hr
  omega

end Crag
end
end Conjectures.Erdos272
