module

public import Conjectures.Erdos272.ReserveGridProject
public import Conjectures.Erdos272.ReserveGridRates
public import Conjectures.Erdos272.Reserve

/-! Aligned steps, positive cell coordinates and the common orientation. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n : ℕ} {F A : Family} {c : ℤ} {e : Pair}

def OnGrid (S : Block) (c : ℤ) (d : ℕ) : Prop := (d:ℤ) ∣ lo S - c

def Aligned (F : Family) (c : ℤ) (d : ℕ) : Prop :=
  ∀ S ∈ byStep (regular F) d, OnGrid S c d

def Right (F : Family) (c : ℤ) : Prop :=
  ∀ S ∈ regular F, OnGrid S c (step S) → c ∉ S → c < lo S

theorem OnGrid.divides (h : OnGrid S c d) (L : Line S d) (hx : x ∈ S) :
    (d:ℤ) ∣ x - c := by
  simpa using dvd_add (L.divides (lo_mem L.ne) hx) (show (d:ℤ) ∣ lo S - c from h)

theorem aligned_of_meet (hf : Good F) (hs : S ∈ byStep (regular F) d)
    (h : OnGrid S c d) : Aligned F c d := by
  intro T ht
  have L := byStep_line (F := F) Subset.rfl hs
  have D := byStep_line (F := F) Subset.rfl ht
  obtain ⟨x,hx,hy⟩ := hf.hits (step_sub Subset.rfl d hs) (step_sub Subset.rfl d ht) L.ne
  unfold OnGrid
  simpa using dvd_add (D.divides hy (lo_mem D.ne)) (h.divides L hx)

theorem OnGrid.endpoints (h : OnGrid S c d) (L : Line S d) :
    pix c d (cell c d S).1 = lo S ∧ pix c d (cell c d S).2 = hi S :=
  ⟨pix_idx h,pix_idx (h.divides L (hi_mem L.ne))⟩

theorem OnGrid.project_iff (h : OnGrid S c d) (L : Line S d) :
    pix c d x ∈ S ↔ x ∈ Icc (cell c d S).1 (cell c d S).2 := by
  rw [L.mem_iff (lo_mem L.ne),← (h.endpoints L).1,← (h.endpoints L).2,
    pix_le L.pos,pix_le L.pos,mem_Icc,pixel_diff]
  exact ⟨fun he => ⟨he.1,he.2.1⟩,fun he => ⟨he.1,he.2,Int.dvd_mul_right _ _⟩⟩

theorem OnGrid.project_eq (h : OnGrid S c d) (L : Line S d) :
    project c d S = Icc (cell c d S).1 (cell c d S).2 := by
  ext x
  rw [mem_project L.pos,h.project_iff L]

theorem OnGrid.inj (h : OnGrid S c d) (L : Line S d)
    (h' : OnGrid T c d) (L' : Line T d) (he : cell c d S = cell c d T) : S = T := by
  apply L.ext L'
  · rw [← (h.endpoints L).1,← (h'.endpoints L').1,he]
  · rw [← (h.endpoints L).2,← (h'.endpoints L').2,he]

theorem OnGrid.meets (h : OnGrid S c d) (L : Line S d) (hx : x ∈ S) :
    idx c d x ∈ Icc (cell c d S).1 (cell c d S).2 := by
  rw [← h.project_iff L,pix_idx (h.divides L hx)]
  exact hx

theorem OnGrid.project_inter (h : OnGrid S c d) (L : Line S d)
    (ap : AP (T ∩ S)) :
    AP (project c d T ∩ Icc (cell c d S).1 (cell c d S).2) := by
  have h1 : project c d T ∩ Icc (cell c d S).1 (cell c d S).2 =
      project c d (T ∩ S) := by
    ext i
    rw [mem_inter,mem_project L.pos,mem_project L.pos,mem_inter,h.project_iff L]
  rw [h1]
  apply project_ap _ L.pos ap
  obtain ⟨x,hx⟩ := ap.ne
  exact ⟨idx c d x,(mem_project L.pos).mpr
    (by rw [pix_idx (h.divides L (mem_inter.mp hx).2)]; exact hx)⟩

theorem OnGrid.positive (h : OnGrid S c d) (L : Line S d) (hp : c < lo S) :
    0 < (cell c d S).1 := by
  rw [← pix_lt (c := c) L.pos,pix_zero,(h.endpoints L).1]
  exact hp

theorem OnGrid.in_cell (h : OnGrid S c d) (L : Line S d)
    (hb : S ⊆ board n) (hc : c ∈ board n) : (cell c d S).2 * (d:ℤ) < n := by
  have h1 := (mem_board.mp hc).1
  have h2 := (mem_board.mp (hb (hi_mem L.ne))).2
  have he := (h.endpoints L).2
  unfold pix at he
  rw [mul_comm]
  omega

theorem OnGrid.side (h : OnGrid S c d) (L : Line S d) (hn : c ∉ S) :
    c < lo S ∨ hi S < c := by
  by_contra! h'
  exact hn ((L.mem_iff (lo_mem L.ne)).mpr ⟨h'.1,h'.2,by
    rw [← neg_sub]; exact dvd_neg.mpr h⟩)

end ReserveGrid

end
end Conjectures.Erdos272
