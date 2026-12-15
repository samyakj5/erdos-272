module

public import LeanNext.ADJointOuter

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-graph.
An exterior certificate has an endpoint outside any ordinary visiting
interval through both anchors. The first multiple of its step beyond
the interval is therefore a spanned point, including when the first
step from the anchor remains inside the interval. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBeyond
open Finset WorstPoint CoverGraph ReserveGrid PairRay
open scoped BigOperators Classical
noncomputable section

variable {n d l j p : ℕ} {F G : Family} {W I S : Block} {c x y z : ℤ} {b : Bool}

def first (l d : ℕ) := (l/d+1)*d

theorem distance (pos : 0 < d) (out : l < j) (dv : d ∣ j) :
    l < first l d ∧ first l d ≤ j := by
  have h : l/d < j/d := (Nat.div_lt_iff_lt_mul pos).mpr
    (by rwa [Nat.div_mul_cancel dv])
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_add_one _),
    (Nat.le_div_iff_mul_le pos).mp h⟩

theorem forced (w : Witness F n c W) (hi' : I ∈ visitors F c 1)
    (lt : x < y) (hx : x ∈ I) (hy : y ∈ I) (hs : S ∈ avoidRows F c)
    (cert : Outer S x y d p b) (touch : Touch S x y z d)
    (least : ∀ e, Touch S x y z e → d ≤ e) : z ∉ I := by
  intro hz
  obtain ⟨step,_⟩ := mem_avoids.mp hi'
  have mem := step_sub (F := F) Subset.rfl 1 step
  have line := byStep_line (F := F) Subset.rfl step
  obtain ⟨sf,bad⟩ := mem_crooked.mp (mem_avoids.mp hs).1
  have ne : S ≠ I := fun e => bad (e.symm ▸ line.ap)
  obtain ⟨e,de⟩ := w.good sf mem ne
  have prime := (Nat.prime_of_mem_primeFactors cert.prime).one_lt
  have pos := join_pos cert.inner
  have pd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors cert.prime)
  have ip := subray (show joins I x y 1 from ⟨I,Subset.rfl,line,hx,hy⟩)
    (one_dvd (d/p)) (dvd_trans pd cert.dv) pos
  have low := Nat.le_of_dvd pos (common_dvd lt cert.inner ip de)
  obtain ⟨_,sub,l',a,b',t⟩ := touch
  have high := least e ⟨_,inter_subset_left,de,
    mem_inter.mpr ⟨sub a,hx⟩,mem_inter.mpr ⟨sub b',hy⟩,mem_inter.mpr ⟨sub t,hz⟩⟩
  have := Nat.div_lt_self l'.pos prime
  omega

def margin (I : Block) (x y : ℤ) (b : Bool) :=
  if b then (hi I-y).toNat else (x-lo I).toNat

set_option maxHeartbeats 1200000 in
theorem actual (w : Witness F n c W) (hi' : I ∈ visitors F c 1)
    (lt : x < y) (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (a : (exts G x y d b).Nonempty) :
    mark x y (first (margin I x y b) d) b ∈ ADJointOuter.used G n c I x y := by
  have line := byStep_line (F := F) Subset.rfl (mem_avoids.mp hi').1
  obtain ⟨S,hs⟩ := a
  obtain ⟨hs,p,hp⟩ := mem_filter.mp hs
  obtain ⟨z,hz,touch,least⟩ := hp.ext_pt
  have off := forced w hi' lt hx hy (sub hs) hp touch least
  obtain ⟨P,inc,lp,xp,yp,zp⟩ := touch
  let m := mark x y (first (margin I x y b) d) b
  have claim : m ∈ P ∧ m ∉ I := by
    have lx := lo_le hx
    have ry := le_hi hy
    have outside : z < lo I ∨ hi I < z := by
      by_contra! fail
      exact off ((line.mem_iff hx).mpr ⟨fail.1,fail.2,by simp⟩)
    have divides (l : ℕ) : (d:ℤ) ∣ (first l d:ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
    cases b
    · change z < x at hz
      have dist := distance lp.pos (show (x-lo I).toNat < (x-z).natAbs by omega)
        (Int.natCast_dvd.mp (lp.divides zp xp))
      change x - (first (x-lo I).toNat d : ℤ) ∈ P ∧
        x - (first (x-lo I).toNat d : ℤ) ∉ I
      refine ⟨lp.fills zp xp (by omega) (by omega) ?_,fun e => ?_⟩
      · rw [show x - (first (x-lo I).toNat d:ℤ) - z =
          x-z-(first (x-lo I).toNat d:ℤ) by omega]
        exact dvd_sub (lp.divides zp xp) (divides _)
      have := lo_le e
      omega
    change y < z at hz
    have dist := distance lp.pos (show (hi I-y).toNat < (z-y).natAbs by omega)
      (Int.natCast_dvd.mp (lp.divides yp zp))
    change y + (first (hi I-y).toNat d : ℤ) ∈ P ∧
      y + (first (hi I-y).toNat d : ℤ) ∉ I
    refine ⟨lp.fills yp zp (by omega) (by omega) ?_,fun e => ?_⟩
    · simpa using divides (hi I-y).toNat
    have := le_hi e
    omega
  obtain ⟨hf,hc⟩ := mem_avoids.mp (sub hs)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hc (e ▸ inc claim.1),
    mem_sdiff.mpr ⟨w.inside (mem_crooked.mp hf).1 (inc claim.1),claim.2⟩⟩,
    S,hs,P,inc,lp.ap,xp,yp,claim.1⟩

end
end Conjectures.Erdos272.Middle.ADJointBeyond
