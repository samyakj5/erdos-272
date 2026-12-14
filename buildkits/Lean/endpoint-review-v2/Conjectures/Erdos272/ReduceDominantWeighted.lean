module

public import Conjectures.Erdos272.ReduceDominantSupply
public import Conjectures.Erdos272.ReserveGridPure
public import Conjectures.Erdos272.DominantWeighted

/-! Large avoiders at the improved cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {l r : ℕ} {V : Pool}

theorem Frame.rebate (h : Frame V G α p q β l r) (hn : 2200 ≤ n)
    (ht : n ≤ 5000) (hw : l+r ≤ n) (hb : β ≤ n) :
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
  have hm : DenseSix (foot α p l r) := by
    unfold foot
    split
    · exact ico_six ..
    exact marks_six ..
  exact rebate_count hn ht hm (ioc_six ..) hM hA hR hX (far_sub ..) l _ h.sizes.1 h.sizes.2

theorem Frame.rebated (h : Frame V G α p q β l r) (hn : 2200 ≤ n)
    (hw : l+r ≤ n) (hb : β ≤ n) :
    21*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + 36*n := by
  by_cases ht : 5000 ≤ n
  · exact h.bound ht hw hb
  have h1 := h.rebate hn (by omega) hw hb
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  omega

theorem mixed2200 (hn : 2200 ≤ n) (hd : 0 < d) : MixedEstimate n d (36*n) := by
  intro V G α p q β l r hg hw h hb hp
  have hf : Frame V G α p q β l r := ⟨h,hg,hp⟩
  have h1 := Nat.le_mul_of_pos_right (l+r) hd
  have h2 : β ≤ β*(d:ℤ) := by
    have := h.pos
    have := h.lower
    have := h.middle
    have := h.upper
    nlinarith
  exact hf.rebated hn (h1.trans hw.le) (h2.trans hb.le)

variable {F : Family} {c : ℤ} {b : ℕ}

theorem weighted2200 (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) (hn : 2200 ≤ n)
    (hmin : ∀ S ∈ avoids F c, b ≤ S.card) (hh : 2*n < 25*b) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + 11*n + 36*n*((n-1)/(b-1)) := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have hh' : 0 < b-1 := by omega
  have ht : (n-1)/(b-1) ≤ 12 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
  have h1 := allocate_both (fee := fun _ => 36*n) hf hb hc ht (by omega)
    (Dominant.limited hb hmin hh') hpure (fun _ hd => mixed2200 hn (mem_Icc.mp hd).1)
    (fun _ _ hf' hb' hc' => balance hf' hb' hc' (by omega) ht)
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_comm _ (36*n)] at h1
  unfold source at h1
  omega

end ReserveGrid


end
end Conjectures.Erdos272
