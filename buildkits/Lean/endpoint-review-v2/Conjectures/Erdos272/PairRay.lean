module

public import Conjectures.Erdos272.Spine

/-! Progressions through two fixed points. Two types of obstruction to a single ray. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay
open scoped Classical

variable {x y z t : ℤ} {d e g r p q : ℕ} {S T U P Q : Block} {F : Family}

/-- All points that span with the fixed pair. -/
def reach (S : Block) (x y : ℤ) : Block := S.filter (Spans S x y)

theorem reach_comm (S : Block) (x y : ℤ) : reach S x y = reach S y x := by
  ext z
  rw [reach, reach, mem_filter, mem_filter]
  exact and_congr_right fun _ => ⟨Spans.swap, Spans.swap⟩

theorem join_pos (h : joins S x y d) : 0 < d := by
  obtain ⟨_, _, hp, _⟩ := h
  exact hp.pos

/-- Every divisor order of an available ray is available. -/
theorem subray (h : joins S x y d) (hd : d ∣ e) (he : e ∣ (y-x).natAbs)
    (hp : 0 < e) : joins S x y e := by
  obtain ⟨P, hP, hl, hx, hy⟩ := h
  let Q := P.filter fun z => (e : ℤ) ∣ z - x
  have hqx : x ∈ Q := mem_filter.mpr ⟨hx, by simp⟩
  have hqy : y ∈ Q := mem_filter.mpr ⟨hy, Int.natCast_dvd.mpr he⟩
  refine ⟨Q, (filter_subset ..).trans hP, ⟨hp, ⟨_,hqx⟩, ?_, ?_⟩, hqx, hqy⟩
  · intro a b ha hb
    simpa using dvd_sub (mem_filter.mp hb).2 (mem_filter.mp ha).2
  · intro a b c ha hb hac hcb hc
    refine mem_filter.mpr ⟨hl.fills (mem_filter.mp ha).1 (mem_filter.mp hb).1 hac hcb
      (dvd_trans (Int.natCast_dvd_natCast.mpr hd) hc), ?_⟩
    simpa using dvd_add hc (mem_filter.mp ha).2

/-- A common ray forces the step of the intersection to divide its step. -/
theorem common_dvd (hxy : x < y) (hs : joins S x y d) (ht : joins T x y d)
    (h : Line (S ∩ T) e) : e ∣ d := by
  obtain ⟨P, ps, hp, xp, yp⟩ := hs
  obtain ⟨Q, qt, hq, xq, yq⟩ := ht
  have hx : x ∈ S ∩ T := mem_inter.mpr ⟨ps xp, qt xq⟩
  have hz : x + (d : ℤ) ∈ S ∩ T :=
    mem_inter.mpr ⟨ps (hp.next xp yp hxy), qt (hq.next xq yq hxy)⟩
  exact Int.natCast_dvd_natCast.mp (by simpa using h.divides hx hz)

theorem join_reach (hs : joins S x y d) (ht : joins S x z d) :
    joins (reach S x y) x z d := by
  obtain ⟨P, ps, hp, xp, yp⟩ := hs
  obtain ⟨Q, qs, hq, xq, zq⟩ := ht
  refine ⟨Q, ?_, hq, xq, zq⟩
  intro a ha
  exact mem_filter.mpr ⟨qs ha, P ∪ Q, union_subset ps qs, (hp.join hq xp xq).ap,
    mem_union_left _ xp, mem_union_left _ yp, mem_union_right _ ha⟩

/-- Some progression of the specified step contains all three points. -/
def Touch (S : Block) (x y z : ℤ) (d : ℕ) : Prop :=
  ∃ P ⊆ S, Line P d ∧ x ∈ P ∧ y ∈ P ∧ z ∈ P

theorem Touch.join (h : Touch S x y z d) : joins S x y d := by
  obtain ⟨P, hP, hp, hx, hy, _⟩ := h
  exact ⟨P,hP,hp,hx,hy⟩

theorem Touch.last (h : Touch S x y z d) : joins S x z d := by
  obtain ⟨P, hP, hp, hx, _, hz⟩ := h
  exact ⟨P,hP,hp,hx,hz⟩

theorem Touch.dvd (h : Touch S x y z d) : (d : ℤ) ∣ z - x := by
  obtain ⟨_, _, hp, hx, _, hz⟩ := h
  exact hp.divides hx hz

theorem Touch.between (h : Touch S x y z d) (ht : (d : ℤ) ∣ t - x)
    (h1 : min x z ≤ t) (h2 : t ≤ max x z) : t ∈ S := by
  obtain ⟨P, hP, hp, hx, _, hz⟩ := h
  exact hP ((hp.mem_iff hx).mpr ⟨by have := lo_le hx; have := lo_le hz; omega,
    by have := le_hi hx; have := le_hi hz; omega, ht⟩)

theorem bad_point (hx : x ∈ S) (hy : y ∈ S) (hs : joins S x y d)
    (hbad : ¬ AP (reach S x y)) :
    ∃ z, ¬ joins S x z d ∧ ∃ r, Touch S x y z r ∧ ∀ e, Touch S x y z e → r ≤ e := by
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ reach S x y, ¬ joins S x z d := by
    by_contra! h
    have hx' : x ∈ reach S x y := mem_filter.mpr ⟨hx, (span_repeat hy hx).swap⟩
    exact hbad (line_of_centre (join_pos hs) hx'
      (fun v hv _ => join_reach hs (h v hv))).ap
  obtain ⟨_, P, hp, ⟨e, hl⟩, xp, yp, zp⟩ := mem_filter.mp hz
  have h : ∃ r, Touch S x y z r := ⟨e,P,hp,hl,xp,yp,zp⟩
  exact ⟨z, hn, Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩

end PairRay

end
end Conjectures.Erdos272
