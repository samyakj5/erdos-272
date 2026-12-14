module

public import Conjectures.Erdos272.DescentGridTable
public import Conjectures.Erdos272.ReduceDominantWeighted

/-! The weighted reserve estimate below 1,000 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {l r m : ℕ} {V : Pool}

theorem Frame.fine_rebate (h : Frame V G α p q β l r)
    (ht : n ≤ 999) (hd : 1 ≤ d) (hm : m*d ≤ n) (hm3 : 3 ≤ m)
    (hw : l+r ≤ m) (hb : β ≤ m) :
    21*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + Refined.price d := by
  have hp := h.win.pos
  have hl := h.win.lower
  have hq := h.win.middle
  have hu := h.win.upper
  have hA : Thin m (Ico α p) := ico_thin hp (by omega)
  have hM : Thin m (foot α p l r) := by
    unfold foot
    split
    · exact hA
    exact marks_thin hw
  have hR : Thin m (Ioc q β) := ioc_thin (by omega) hb
  have hX : Thin m (far q β r) := ioc_thin (by omega) hb
  rw [candidate_card,h.window_card]
  have hz : DenseSix (foot α p l r) := by
    unfold foot
    split
    · exact ico_six ..
    exact marks_six ..
  have hZ : Refined.Shifted (foot α p l r) := by
    unfold foot
    split
    · exact Refined.ico_shifted _ _
    exact Refined.marks_shifted _ _
  obtain ⟨_,_,_,hw',hs,hm'⟩ := Refined.price_data hd (hm.trans ht)
  have hm'' : m ≤ 999 := (Nat.le_mul_of_pos_right _ hd).trans (hm.trans ht)
  exact Refined.bill_price hw' hs hm' hm'' hm3 hz (Refined.ico_six ..)
    (Refined.ioc_six ..) (Refined.ioc_six ..) hM hA hR hX hZ
    (Refined.ico_shifted _ _) (Refined.ioc_shifted _ _) (Refined.ioc_shifted _ _)
    (far_sub ..) l _ h.sizes.1 h.sizes.2

theorem Frame.fine_paid (h : Frame V G α p q β l r) (hu : n ≤ 999)
    (hd : 1 ≤ d) (hm : m*d ≤ n) (hm3 : 3 ≤ m)
    (hw : l+r ≤ m) (hb : β ≤ m) :
    21*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + Refined.price d := by
  have h1 := h.fine_rebate hu hd hm hm3 hw hb
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  omega

theorem mixed551 (hn : 551 ≤ n) (hu : n ≤ 999)
    (hd : 1 ≤ d) (ht : d ≤ 12) : MixedEstimate n d (Refined.price d) := by
  intro V G α p q β l r hg hw h hb hp
  have hf : Frame V G α p q β l r := ⟨h,hg,hp⟩
  have h1 := (Nat.le_div_iff_mul_le hd).mpr hw.le
  have h2 : β ≤ ↑(n/d) := by
    have := h.pos
    have := h.lower
    have := h.middle
    have := h.upper
    have h3 : (β.toNat * d) ≤ n := by
      have hh : β = (β.toNat : ℤ) := by omega
      rw [hh] at hb
      exact_mod_cast hb.le
    have h4 := (Nat.le_div_iff_mul_le hd).mpr h3
    omega
  exact hf.fine_paid hu hd (Nat.div_mul_le_self n d)
    ((Nat.le_div_iff_mul_le hd).mpr (by omega)) h1 h2

variable {F : Family} {c : ℤ} {b k : ℕ}

def fineTotal (k : ℕ) := ∑ d ∈ Icc 1 k, Refined.price d

theorem weighted551 (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 551 ≤ n) (hu : n ≤ 999) (ht : k ≤ 12) (hL : Limited F c k) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + 11*n + fineTotal k := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have h1 := allocate_both (fee := fun d => Refined.price d) hf hb hc ht (by omega)
    hL hpure
    (fun _ hd => mixed551 hn hu (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans ht))
    (fun _ _ hf' hb' hc' => balance hf' hb' hc' (by omega) ht)
  unfold source at h1
  unfold fineTotal
  omega

theorem fineTotal_mono {j : ℕ} (h : j ≤ k) :
    fineTotal j ≤ fineTotal k :=
  by
    unfold fineTotal
    exact sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

end ReserveGrid

end
end Conjectures.Erdos272
