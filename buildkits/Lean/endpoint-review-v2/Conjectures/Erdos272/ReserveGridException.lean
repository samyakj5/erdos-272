module

public import Conjectures.Erdos272.ReserveGridSupport

/-! A private pair for each purely blocked exceptional set. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {F : Family} {n i j k : ℕ} {c : ℤ}

open scoped Classical

def upto (B : Finset ℕ) (k : ℕ) : Finset ℕ := B.filter fun i => i ≤ k
def before (B : Finset ℕ) (k : ℕ) : Finset ℕ := B.filter fun i => i < k

theorem Complete.critical (h : Complete B c S) (ha : Allowed B)
    (he : ∃ z ∈ S, z ≠ c) : ∃ k ∈ B, Complete (upto B k) c S ∧
      ∃ x ∈ S, x ≠ c ∧ ∃ y ∈ S, y ≠ c ∧ (k:ℤ) ∣ x-c ∧ (k:ℤ) ∣ y-c ∧
        ¬ Supports (before B k) c x y := by
  have hU : upto B 11 = B := by
    exact filter_true_of_mem fun i hi => (choice_bounds _ (ha.small hi)).2
  have hct : ∃ k, Complete (upto B k) c S := ⟨11,by rwa [hU]⟩
  let k := Nat.find hct
  have hg : Complete (upto B k) c S := Nat.find_spec hct
  obtain ⟨z,hz,zn⟩ := he
  obtain ⟨m,hm,-⟩ := hg z hz zn z hz zn
  obtain ⟨hm,ml⟩ := mem_filter.mp hm
  have hp := (choice_bounds _ (ha.small hm)).1
  have hn : ¬ Complete (before B k) c S := by
    have h1 : before B k = upto B (k-1) := by
      ext j
      simp only [before,upto,mem_filter]
      exact and_congr_right fun _ => by omega
    rw [h1]
    exact Nat.find_min hct (show k-1 < k by omega)
  unfold Complete at hn
  push Not at hn
  obtain ⟨x,hx,xn,y,hy,yn,hn⟩ := hn
  obtain ⟨i,hi,ix,iy⟩ := hg x hx xn y hy yn
  obtain ⟨hi,ik⟩ := mem_filter.mp hi
  have hi' : i = k := by
    by_contra hne
    exact hn ⟨i,mem_filter.mpr ⟨hi,lt_of_le_of_ne ik hne⟩,ix,iy⟩
  subst i
  exact ⟨k,hi,hg,x,hx,xn,y,hy,yn,ix,iy,hn⟩

theorem earlier (hf : Good F) (hs : S ∈ source F c) (hk : k ∈ blocks F c)
    (h : Complete (upto (blocks F c) k) c S) (hx : x ∈ S) (xn : x ≠ c) :
    ∃ i ∈ before (blocks F c) k, (i:ℤ) ∣ x-c := by
  obtain ⟨hs,hc,-⟩ := mem_source.mp hs
  have ob : Obstructed F c k := (mem_filter.mp hk).2.1
  obtain ⟨Z,hz,hz'⟩ := ob.witness
  obtain ⟨z,zt,zz⟩ := hf.hits hs hz ⟨c,hc⟩
  have zn : z ≠ c := by
    intro he
    exact hz' z zz (by simp [he])
  obtain ⟨i,hi,ix,iz⟩ := h x hx xn z zt zn
  obtain ⟨hi,ile⟩ := mem_filter.mp hi
  have ne : i ≠ k := fun he => hz' z zz (he ▸ iz)
  exact ⟨i,mem_filter.mpr ⟨hi,lt_of_le_of_ne ile ne⟩,ix⟩

def leg (n : ℕ) (c : ℤ) (i k : ℕ) : Block :=
  ((board n).erase c).filter fun x => (i:ℤ) ∣ x-c ∧ (k:ℤ) ∣ x-c

theorem exception_pair (hf : Good F) (hb : Inside n F) (hs : S ∈ source F c)
    (h : PureBlocked (blocks F c) c S) :
    ∃ k ∈ blocks F c, ∃ j ∈ before (blocks F c) k, ∃ i ∈ before (blocks F c) j,
      ∃ X ∈ leg n c i k, ∃ Y ∈ leg n c j k, X ∈ S ∧ Y ∈ S ∧ ¬ Spans S c X Y := by
  obtain ⟨hs',hc,hn⟩ := mem_source.mp hs
  obtain ⟨z,hz,zn,-⟩ := private_pair hc hn
  obtain ⟨k,hk,co,x,hx,xn,y,hy,yn,kx,ky,nxy⟩ :=
    (h.complete hc hn).critical (allowed_blocks ..) ⟨z,hz,zn⟩
  have hp : ¬ Spans S c x y := by
    rintro ⟨T,sub,⟨d,L⟩,ct,xt,yt⟩
    obtain ⟨w,wt,hw⟩ := L.neighbour ct xt xn
    have := L.pos
    obtain ⟨i,hi,iw⟩ := earlier hf hs hk co (sub wt) (by omega)
    rw [Int.natCast_dvd,hw] at iw
    have id := Int.natCast_dvd_natCast.mpr iw
    exact nxy ⟨i,hi,dvd_trans id (L.divides ct xt),dvd_trans id (L.divides ct yt)⟩
  obtain ⟨i,hi,ix⟩ := earlier hf hs hk co hx xn
  obtain ⟨j,hj,jy⟩ := earlier hf hs hk co hy yn
  have xl : x ∈ leg n c i k :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨xn,hb hs' hx⟩,ix,kx⟩
  have yl : y ∈ leg n c j k :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨yn,hb hs' hy⟩,jy,ky⟩
  rcases lt_trichotomy i j with ij|eq|ji
  · exact ⟨k,hk,j,hj,i,mem_filter.mpr ⟨(mem_filter.mp hi).1,ij⟩,x,xl,y,yl,hx,hy,hp⟩
  · exact (nxy ⟨i,hi,ix,eq.symm ▸ jy⟩).elim
  · exact ⟨k,hk,i,hi,j,mem_filter.mpr ⟨(mem_filter.mp hj).1,ji⟩,y,yl,x,xl,hy,hx,
      fun h => hp h.flip⟩

end ReserveGrid

end
end Conjectures.Erdos272
