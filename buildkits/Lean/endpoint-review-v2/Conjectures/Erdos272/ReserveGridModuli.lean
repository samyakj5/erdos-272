module

public import Conjectures.Erdos272.ReserveGridLocal

/-! The minimal prime-power obstructions among the steps of the avoiders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n t i j m : ℕ} {F : Family} {c : ℤ}

open scoped Classical

def choices : Finset ℕ := {2,3,4,5,7,8,9,11}

def Obstructed (F : Family) (c : ℤ) (m : ℕ) : Prop :=
  ∃ S ∈ regular F, m ∣ step S ∧ ¬ (m:ℤ) ∣ lo S-c

def blocks (F : Family) (c : ℤ) : Finset ℕ :=
  choices.filter fun m => Obstructed F c m ∧
    ∀ i ∈ choices, Obstructed F c i → i ∣ m → m ≤ i

def Blocked (B : Finset ℕ) (d : ℕ) : Prop := ∃ m ∈ B, m ∣ d

structure Allowed (B : Finset ℕ) : Prop where
  small : B ⊆ choices
  coprime : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Nat.Coprime i j

theorem choice_bounds : ∀ i ∈ choices, 2 ≤ i ∧ i ≤ 11 := by decide

theorem choice_coprime :
    ∀ i ∈ choices, ∀ j ∈ choices, (i ∣ j → j ≤ i) →
      (j ∣ i → i ≤ j) → i ≠ j → Nat.Coprime i j := by decide

theorem allowed_blocks (F : Family) (c : ℤ) : Allowed (blocks F c) := by
  refine ⟨filter_subset ..,?_⟩
  intro i hi j hj
  obtain ⟨hi,oi,mi⟩ := mem_filter.mp hi
  obtain ⟨hj,oj,mj⟩ := mem_filter.mp hj
  exact choice_coprime i hi j hj (mj _ hi oi) (mi _ hj oj)

theorem tiny_factor {z : ℕ} (hd : 0 < d) (h : d ≤ 12) (hn : ¬ d ∣ z) :
    ∃ i ∈ choices, i ∣ d ∧ ¬ i ∣ z := by
  interval_cases d
  · exact False.elim (hn (one_dvd z))
  · exact ⟨2,by decide,dvd_refl _,hn⟩
  · exact ⟨3,by decide,dvd_refl _,hn⟩
  · exact ⟨4,by decide,dvd_refl _,hn⟩
  · exact ⟨5,by decide,dvd_refl _,hn⟩
  · by_cases h : 2 ∣ z
    · exact ⟨3,by decide,by decide,fun h' => hn ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h h')⟩
    · exact ⟨2,by decide,by decide,h⟩
  · exact ⟨7,by decide,dvd_refl _,hn⟩
  · exact ⟨8,by decide,dvd_refl _,hn⟩
  · exact ⟨9,by decide,dvd_refl _,hn⟩
  · by_cases h : 2 ∣ z
    · exact ⟨5,by decide,by decide,fun h' => hn ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h h')⟩
    · exact ⟨2,by decide,by decide,h⟩
  · exact ⟨11,by decide,dvd_refl _,hn⟩
  · by_cases h : 3 ∣ z
    · exact ⟨4,by decide,by decide,fun h' => hn ((show Nat.Coprime 3 4 by decide).mul_dvd_of_dvd_of_dvd h h')⟩
    · exact ⟨3,by decide,by decide,h⟩

theorem not_aligned (hf : Good F) (ha : ¬ Aligned F c d)
    (hs : S ∈ byStep (regular F) d) : c ∉ S := by
  intro hc
  have L := byStep_line (F := F) Subset.rfl hs
  exact ha (aligned_of_meet hf hs (L.divides hc (lo_mem L.ne)))

theorem blocked_not_aligned (hf : Good F) (ht : Limited F c t)
    (ht' : t ≤ 12) (ha : ¬ Aligned F c d) : Blocked (blocks F c) d := by
  have he := ha
  unfold Aligned at he
  push Not at he
  obtain ⟨S,hs,hn⟩ := he
  obtain ⟨hr,hstep⟩ := mem_byStep.mp hs
  have hd := (byStep_line (F := F) Subset.rfl hs).pos
  have hle := ht _ (mem_avoids.mpr ⟨hr,not_aligned hf ha hs⟩)
  rw [hstep] at hle
  obtain ⟨m,hm,hm',hne⟩ := tiny_factor (z := (lo S-c).natAbs) hd (hle.trans ht')
    (fun h => hn (Int.natCast_dvd.mpr h))
  have o : Obstructed F c m :=
    ⟨S,hr,by rwa [hstep],fun h => hne (Int.natCast_dvd.mp h)⟩
  let B := choices.filter fun i => Obstructed F c i ∧ i ∣ d
  have nb : B.Nonempty := ⟨m,mem_filter.mpr ⟨hm,o,hm'⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image B id nb
  obtain ⟨hi',oi,idv⟩ := mem_filter.mp hi
  refine ⟨i,mem_filter.mpr ⟨hi',oi,?_⟩,idv⟩
  intro j hj oj jd
  exact hmin j (mem_filter.mpr ⟨hj,oj,dvd_trans jd idv⟩)

theorem Obstructed.witness (o : Obstructed F c m) :
    ∃ Z ∈ F, ∀ z ∈ Z, ¬ (m:ℤ) ∣ z-c := by
  obtain ⟨S,hs,hdiv,hmiss⟩ := o
  obtain ⟨hS,ap,-⟩ := mem_regular.mp hs
  refine ⟨S,hS,?_⟩
  intro z hz hz'
  apply hmiss
  have h := dvd_trans (Int.natCast_dvd_natCast.mpr hdiv)
    (ap.line.divides hz (lo_mem ap.ne))
  simpa using dvd_add h hz'

theorem aligned_not_blocked (hf : Good F) (ha : Aligned F c d)
    (he : (byStep (regular F) d).Nonempty) : ¬ Blocked (blocks F c) d := by
  rintro ⟨m,hm,md⟩
  have o : Obstructed F c m := (mem_filter.mp hm).2.1
  obtain ⟨Z,hZ,hz⟩ := o.witness
  obtain ⟨S,hs⟩ := he
  have L := byStep_line (F := F) Subset.rfl hs
  obtain ⟨x,hx,xz⟩ := hf.hits (step_sub Subset.rfl d hs) hZ L.ne
  exact hz x xz (dvd_trans (Int.natCast_dvd_natCast.mpr md) ((ha S hs).divides L hx))

end ReserveGrid

end
end Conjectures.Erdos272
