module

public import Conjectures.Erdos272.ReserveGridVolume

/-! The two rectangles and three pools for a mixed aligned step. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n l r : ℕ} {V : Pool} {e : Pair}

structure Frame (V G : Pool) (α p q β : ℤ) (l r : ℕ) : Prop where
  win : Window G α p q β
  root : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0)
  reaches : ∀ e ∈ V, p ≤ e.2

def foot (α p : ℤ) (l r : ℕ) : Block :=
  if r = 0 then Ico α p else marks l r

def far (q β : ℤ) (r : ℕ) : Block := Ioc (max q (r:ℤ)) β

def width (p : ℤ) (r : ℕ) : ℕ := ((r:ℤ)+1-p).toNat

def candidates (p : ℤ) (l r : ℕ) : Pool := rect (-l) 0 p r

theorem far_sub (q β : ℤ) (r : ℕ) : far q β r ⊆ Ioc q β := by
  intro x hx
  obtain ⟨hx,hle⟩ := mem_Ioc.mp hx
  exact mem_Ioc.mpr ⟨(le_max_left ..).trans_lt hx,hle⟩

theorem Frame.root_sub (h : Frame V G α p q β l r) :
    V ⊆ candidates p l r := by
  intro e he
  rcases h.root with hg|⟨hg,-⟩
  · obtain ⟨hx,hy⟩ := mem_box.mp (hg.cells he)
    exact mem_rect.mpr ⟨hx,h.reaches e he,hy.2⟩
  · simp [hg] at he

theorem Frame.grid (h : Frame V G α p q β l r) (hr : r ≠ 0) :
    Grid V l r :=
  h.root.resolve_right fun he => hr he.2.2

theorem Frame.empty (h : Frame V G α p q β l r) (hr : r = 0) :
    V = ∅ ∧ l = 0 := by
  rcases h.root with hg|⟨hv,hl,-⟩
  · obtain ⟨e,he,he'⟩ := hg.right
    have := h.reaches e he
    have := h.win.pos
    have := h.win.lower
    omega
  · exact ⟨hv,hl⟩

theorem Frame.sizes (h : Frame V G α p q β l r) :
    l+(Ico α p).card+width p r ≤ (foot α p l r).card ∧
    (Ioc q β).card ≤ width p r+(far q β r).card := by
  have hp := h.win.pos
  have hl := h.win.lower
  have hm := h.win.middle
  have hu := h.win.upper
  unfold width foot far
  rw [Int.card_Ico,Int.card_Ioc,Int.card_Ioc]
  by_cases hr : r = 0
  · have h0 := (h.empty hr).2
    rw [ite_eq_left hr,Int.card_Ico]
    omega
  obtain ⟨e,he,he'⟩ := (h.grid hr).right
  have := h.reaches e he
  rw [ite_eq_right hr,marks_card]
  omega

theorem candidate_card (p : ℤ) (l r : ℕ) :
    (candidates p l r).card = (l+1)*width p r := by
  rw [candidates,rect,card_product,Int.card_Icc,Int.card_Icc]
  unfold width
  congr 1
  omega

theorem Frame.window_card (_h : Frame V G α p q β l r) :
    (rect α p q β).card = ((Ico α p).card+1)*((Ioc q β).card+1) := by
  have := _h.win.lower
  have := _h.win.upper
  rw [rect,card_product,Int.card_Icc,Int.card_Icc,Int.card_Ico,Int.card_Ioc]
  congr 1 <;> omega

theorem Frame.estimate (h : Frame V G α p q β l r) (hn : 5000 ≤ n)
    (hm : 200*(mass n)^2 ≤ (n:ℚ)) (hw : l+r ≤ n) (hb : β ≤ n) :
    21*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + 36*n := by
  have hp := h.win.pos
  have hl := h.win.lower
  have hq := h.win.middle
  have hu := h.win.upper
  have hA : Thin n (Ico α p) := ico_thin hp (by omega)
  have hM : Thin n (foot α p l r) := by
    unfold foot
    split
    · exact hA
    exact marks_thin hw
  have hR : Thin n (Ioc q β) := ioc_thin (by omega) hb
  have hX : Thin n (far q β r) := ioc_thin (by omega) hb
  rw [candidate_card,h.window_card]
  exact supply_count hn hm hM hA hR hX (far_sub ..) l _ h.sizes.1 h.sizes.2

end ReserveGrid

end
end Conjectures.Erdos272
