module

public import Conjectures.Erdos272.ReserveGridTrace

/-! The gap between the extremal progression traces of a trapped set. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

structure Gap (T : Block) (u v : ℤ) : Prop where
  left : u ∈ T
  right : v ∈ T
  pos : 0 < u
  wide : 2 ≤ v-u
  skips : ∀ w ∈ T, w ≤ u ∨ v ≤ w

structure Ray (T : Block) (h z : ℤ) : Prop where
  pos : 0 < h
  hi : h ≤ z
  div : h ∣ z
  mem : ∀ w : ℤ, 0 ≤ w → w ≤ z → h ∣ w → w ∈ T

theorem Trap.gap (t : Trap G α p q β T) (a : Window G α p q β)
    (miss : ¬ ∃ z ∈ T, p ≤ z ∧ z ≤ q) :
    ∃ u v, Gap T u v ∧ Cross α p q β u v ∧ Transversal G u v := by
  let u := hi (T ∩ Icc α q)
  let v := lo (T ∩ Icc p β)
  have hm := a.middle
  have hp := a.pos
  obtain ⟨ut,ui⟩ := mem_inter.mp (hi_mem (t.left a).ne)
  obtain ⟨vt,vi⟩ := mem_inter.mp (lo_mem (t.right a).ne)
  change u ∈ T at ut
  change v ∈ T at vt
  change u ∈ Icc α q at ui
  change v ∈ Icc p β at vi
  rw [mem_Icc] at ui vi
  have hu : u < p := lt_of_not_ge fun h => miss ⟨u,ut,h,ui.2⟩
  have hv : q < v := lt_of_not_ge fun h => miss ⟨v,vt,vi.1,h⟩
  have sk (w : ℤ) (hw : w ∈ T) : w ≤ u ∨ v ≤ w := by
    by_contra! h
    rcases le_total w q with wq | qw
    · exact h.1.not_ge (le_hi (mem_inter.mpr ⟨hw,mem_Icc.mpr
        (show α ≤ w ∧ w ≤ q by omega)⟩))
    · exact h.2.not_ge (lo_le (mem_inter.mpr ⟨hw,mem_Icc.mpr
        (show p ≤ w ∧ w ≤ β by omega)⟩))
  refine ⟨u,v,⟨ut,vt,by omega,by omega,sk⟩,⟨ui.1,hu,hv,vi.2⟩,?_⟩
  intro e he
  obtain ⟨w,hw⟩ := (t.meets e he).ne
  obtain ⟨wt,wi⟩ := mem_inter.mp hw
  rw [mem_Icc] at wi
  have := sk _ wt
  have := mem_rect.mp (a.cells he)
  rw [mem_Icc,mem_Icc]
  omega

theorem Gap.step (g : Gap T u v) (s : U ⊆ T) (L : Line U d)
    (hu : u ∈ U) (hv : v ∈ U) : (d : ℤ) = v - u := by
  have gw := g.wide
  have hp := L.pos
  have h1 := L.sep hu hv (by omega)
  have h2 := g.skips _ (s (L.next hu hv (by omega)))
  omega

theorem Gap.ray (g : Gap T u v) (sp : Spans T 0 u v) :
    Ray T (v-u) v ∧ (v-u) ∣ u := by
  obtain ⟨U,s,⟨d,L⟩,hz,hu,hv⟩ := sp
  have gh := g.step s L hu hv
  have gw := g.wide
  have gp := g.pos
  have du := L.divides hz hu
  have dv := L.divides hz hv
  rw [sub_zero,gh] at du dv
  refine ⟨⟨by omega,by omega,dv,?_⟩,du⟩
  intro w hw hw' hdiv
  apply s (L.fills hz hv hw hw' ?_)
  rwa [sub_zero,gh]

theorem Ray.spans (r : Ray T h z) (hx : 0 ≤ x) (hxz : x ≤ z) (xd : h ∣ x) :
    Spans T 0 x z := by
  let R := (Icc 0 z).filter fun i => h ∣ i
  have rm {i : ℤ} : i ∈ R ↔ (0 ≤ i ∧ i ≤ z) ∧ h ∣ i := by simp [R]
  have z0 := hx.trans hxz
  have rz : 0 ∈ R := rm.mpr ⟨⟨le_rfl,z0⟩,dvd_zero _⟩
  have L : Line R h.toNat := by
    have hp := r.pos
    refine ⟨by omega,⟨_,rz⟩,?_,?_⟩
    · intro i j hi hj
      rw [Int.toNat_of_nonneg hp.le]
      exact dvd_sub (rm.mp hj).2 (rm.mp hi).2
    · intro i j k hi hj h1 h2 hk
      rw [Int.toNat_of_nonneg hp.le] at hk
      have hi' := rm.mp hi
      have hj' := rm.mp hj
      exact rm.mpr ⟨by omega,by simpa using dvd_add hk hi'.2⟩
  refine ⟨R,?_,L.ap,rz,rm.mpr ⟨⟨hx,hxz⟩,xd⟩,rm.mpr ⟨⟨z0,le_rfl⟩,r.div⟩⟩
  intro w hw
  obtain ⟨⟨w0,wz⟩,dw⟩ := rm.mp hw
  exact r.mem w w0 wz dw

theorem Gap.crosses (g : Gap T u v) (r : Ray T (v-u) v)
    (hx : x ∈ T) (hz : z ∈ T) (x0 : 0 < x) (xu : x ≤ u) (vz : v ≤ z)
    (ap : AP (T ∩ Icc x z)) : Spans T 0 x z := by
  have gw := g.wide
  obtain ⟨d,L⟩ := ap
  have hu : u ∈ T ∩ Icc x z := mem_inter.mpr ⟨g.left,mem_Icc.mpr (by omega)⟩
  have hv : v ∈ T ∩ Icc x z := mem_inter.mpr ⟨g.right,mem_Icc.mpr (by omega)⟩
  have hm : x ∈ T ∩ Icc x z := mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩
  have hn : z ∈ T ∩ Icc x z := mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩
  have hd := g.step inter_subset_left L hu hv
  have div (w : ℤ) (hw : w ∈ T ∩ Icc x z) : v-u ∣ w := by
    have := L.divides hv hw
    rw [hd] at this
    simpa using dvd_add this r.div
  have r' : Ray T (v-u) z := by
    refine ⟨r.pos,r.hi.trans vz,div _ hn,?_⟩
    intro w w0 wz dw
    rcases le_total w v with wv | vw
    · exact r.mem _ w0 wv dw
    · exact (mem_inter.mp (L.fills hv hn vw wz (by rw [hd]; exact dvd_sub dw r.div))).1
  exact r'.spans x0.le (by omega) (div _ hm)

theorem Gap.no_primitive_span (g : Gap T u v) (vz : v ≤ z)
    (sp : Spans T 0 x z) : Int.gcd x z ≠ 1 := by
  intro hp
  have gu := g.pos
  have gw := g.wide
  have := g.skips (u+1) (span_full sp hp (mem_Icc.mpr (by omega)))
  omega

end ReserveGrid

end
end Conjectures.Erdos272
