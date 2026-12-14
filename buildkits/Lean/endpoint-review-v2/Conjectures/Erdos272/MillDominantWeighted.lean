module

public import Conjectures.Erdos272.MillDominantSupply
public import Conjectures.Erdos272.ReduceDominantWeighted

/-! The weighted reserve estimate on boards of sizes 1,500 through 2,199. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {l r : ℕ} {V : Pool}

theorem Frame.millRebate (h : Frame V G α p q β l r) (hn : 1500 ≤ n)
    (ht : n ≤ 2199) (hw : l+r ≤ n) (hb : β ≤ n) :
    21*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + 24*n := by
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
  have hm : DenseSix (foot α p l r) := by
    unfold foot
    split
    · exact ico_six ..
    exact marks_six ..
  exact supply1500 hn ht hm (ioc_six ..) hM hA hR hX (far_sub ..) l _ h.sizes.1 h.sizes.2

theorem Frame.millPaid (h : Frame V G α p q β l r) (hn : 1500 ≤ n) (hu : n ≤ 2199)
    (hw : l+r ≤ n) (hb : β ≤ n) :
    21*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + 24*n := by
  have h1 := h.millRebate hn hu hw hb
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  omega

theorem mixed1500 (hn : 1500 ≤ n) (hu : n ≤ 2199) (hd : 0 < d) : MixedEstimate n d (24*n) := by
  intro V G α p q β l r hg hw h hb hp
  have hf : Frame V G α p q β l r := ⟨h,hg,hp⟩
  have h1 := Nat.le_mul_of_pos_right (l+r) hd
  have h2 : β ≤ β*(d:ℤ) := by
    have := h.pos
    have := h.lower
    have := h.middle
    have := h.upper
    nlinarith
  exact hf.millPaid hn hu (h1.trans hw.le) (h2.trans hb.le)

variable {F : Family} {c : ℤ} {b : ℕ}

theorem weighted1500 (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 1500 ≤ n)
    (hu : n ≤ 2199) (hmin : ∀ S ∈ avoids F c, b ≤ S.card) (hh : 2*n < 25*b) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + 11*n + 24*n*((n-1)/(b-1)) := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have hh' : 0 < b-1 := by omega
  have ht : (n-1)/(b-1) ≤ 12 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
  have h1 := allocate_both (fee := fun _ => 24*n) hf hb hc ht (by omega)
    (Dominant.limited hb hmin hh') hpure (fun _ hd => mixed1500 hn hu (mem_Icc.mp hd).1)
    (fun _ _ hf' hb' hc' => balance hf' hb' hc' (by omega) ht)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm _ (24*n)] at h1
  unfold source at h1
  omega


end ReserveGrid


end
end Conjectures.Erdos272
