module

public import Conjectures.Erdos272.ReserveGridTrap

/-! Projecting arithmetic progressions, intersections and witnesses onto a grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {c : ℤ} {F : Family}

def project (c : ℤ) (d : ℕ) (T : Block) : Block :=
  (T.image (idx c d)).filter fun i => pix c d i ∈ T

@[simp] theorem mem_project (hd : 0 < d) :
    x ∈ project c d T ↔ pix c d x ∈ T := by
  rw [project,mem_filter]
  exact ⟨And.right,fun hx => ⟨mem_image.mpr ⟨_,hx,idx_pix hd⟩,hx⟩⟩

theorem pixel_diff (c x y : ℤ) (d : ℕ) :
    pix c d y - pix c d x = d * (y-x) := by unfold pix; ring

theorem project_ap (c : ℤ) (hd : 0 < d) (ht : AP T)
    (hn : (project c d T).Nonempty) : AP (project c d T) := by
  obtain ⟨e,L⟩ := ht
  obtain ⟨k,hk⟩ := Nat.dvd_lcm_left d e
  have kp := Nat.lcm_pos hd L.pos
  rw [hk] at kp
  have iff (u : ℤ) : (e:ℤ) ∣ d*u ↔ (k:ℤ) ∣ u := by
    have hm : ((Nat.lcm d e : ℕ) : ℤ) ∣ d*u ↔ (e:ℤ) ∣ d*u := by
      rw [Int.natCast_dvd,Int.natCast_dvd]
      exact ⟨fun h => dvd_trans (Nat.dvd_lcm_right ..) h,
        fun h => Nat.lcm_dvd (Int.natCast_dvd.mp (Int.dvd_mul_right _ _)) h⟩
    rw [← hm,hk,Nat.cast_mul,Int.mul_dvd_mul_iff_left (by omega : (d:ℤ) ≠ 0)]
  refine ⟨k, Nat.pos_of_mul_pos_left kp,hn,?_,?_⟩
  · intro i j hi hj
    have h := L.divides ((mem_project hd).mp hi) ((mem_project hd).mp hj)
    rwa [pixel_diff,iff] at h
  · intro i j k hi hj h1 h2 h3
    apply (mem_project hd).mpr
    exact L.fills ((mem_project hd).mp hi) ((mem_project hd).mp hj)
      ((pix_le hd).mpr h1) ((pix_le hd).mpr h2) (by rwa [pixel_diff,iff])

theorem image_ap (c : ℤ) (hd : 0 < d) (ht : AP T) : AP (T.image (pix c d)) := by
  obtain ⟨e,L⟩ := ht
  refine ⟨d*e,Nat.mul_pos hd L.pos,L.ne.image _,?_,?_⟩
  · intro i j hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [pixel_diff,Nat.cast_mul]
    exact Int.mul_dvd_mul_left _ (L.divides hx hy)
  · intro i j k hi hj h1 h2 h3
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    have dk : (d:ℤ) ∣ k-c := by
      have hm : (d:ℤ) ∣ k - pix c d x :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)) h3
      have hk : (d:ℤ) ∣ pix c d x - c := by simp [pix]
      simpa using dvd_add hm hk
    have le : x ≤ idx c d k := (pix_le hd).mp (by rwa [pix_idx dk])
    have ge : idx c d k ≤ y := (pix_le hd).mp (by rwa [pix_idx dk])
    have dv : (e:ℤ) ∣ idx c d k - x := by
      rw [← Int.mul_dvd_mul_iff_left (by omega : (d:ℤ) ≠ 0),← pixel_diff c, pix_idx dk]
      rwa [Nat.cast_mul] at h3
    exact mem_image.mpr ⟨_,L.fills hx hy le ge dv,pix_idx dk⟩

theorem project_spans (hd : 0 < d) :
    Spans (project c d T) 0 x y ↔ Spans T c (pix c d x) (pix c d y) := by
  constructor
  · rintro ⟨U,s,ap,h0,hx,hy⟩
    refine ⟨U.image (pix c d),?_,image_ap c hd ap,
      mem_image.mpr ⟨0,h0,pix_zero c d⟩,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_project hd).mp (s hi)
  · rintro ⟨U,s,ap,h0,hx,hy⟩
    have zero : 0 ∈ project c d U := (mem_project hd).mpr (by simpa using h0)
    refine ⟨project c d U,?_,project_ap c hd ap ⟨_,zero⟩,zero,
      (mem_project hd).mpr hx,(mem_project hd).mpr hy⟩
    exact fun _ h => (mem_project hd).mpr (s ((mem_project hd).mp h))

theorem project_private (hf : Good F) (hr : Star F c) (hd : 0 < d) :
    Private F (project c d) := by
  intro A ha B hb x ax z az bx bz hn
  exact hf.unique ha hb (hr ha) ((mem_project hd).mp ax) ((mem_project hd).mp az)
    (hr hb) ((mem_project hd).mp bx) ((mem_project hd).mp bz)
    (fun h => hn ((project_spans hd).mpr h))

end ReserveGrid

end
end Conjectures.Erdos272
