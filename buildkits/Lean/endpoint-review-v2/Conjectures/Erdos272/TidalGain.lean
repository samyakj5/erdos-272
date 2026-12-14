module

public import Conjectures.Erdos272.TidalEstimate
public import Conjectures.Erdos272.DawnLite
public import Conjectures.Erdos272.GramApply

/-! The gap in step-two progression capacity can be spent on crooked rows. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace Tidal
open scoped Classical
open Holes ShortBound
variable {n m k t z u L : ℕ} {A G F H K : Family} {a b c x y w : ℤ} {S T D : Block}


open WorstPoint
open ShortBound.GramCheck (level)
variable {B Y : Block} {j N P H₀ t₀ : ℕ} {c₀ : ℤ} {lift : Bool}

def fee (F : Family) (n k : ℕ) :=
  capacity k ((n-1)/2) - 4*(longProgressions F k 2).card

theorem fee_bound (w : Witness F n c B) (hk : 2 ≤ k) (hhu : k ≤ 44) (hn : 300 ≤ n) :
    4*(∑ d ∈ Icc 2 ((n-1)/(k-1)), (longProgressions F k d).card) + fee F n k ≤
      capSum (n-1) k ((n-1)/(k-1)-1) := by
  let D := Icc 2 ((n-1)/(k-1))
  have he : 2 ∈ D := by
    refine mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)⟩
  have hh := sum_le_sum (s:=D.erase 2)
    (fun d hd => step_capacity w hk (show 0 < d by have := (mem_Icc.mp (mem_erase.mp hd).2).1; omega))
  rw [← mul_sum] at hh
  rw [cap_eq,← sum_erase_add D _ he,← sum_erase_add D (fun d => capacity k ((n-1)/d)) he]
  have ht := step_capacity w hk (show 0 < 2 by decide)
  unfold fee
  omega

theorem regular_gain (w : Witness F n c B) (z : Second F c x Y)
    (hk : Y.card ≤ B.card) (ht : 2 ≤ k) (hh : k ≤ Y.card) (hs : Y.card ≤ 43) (hn : 300 ≤ n) :
    4*(regular F).card + deficit n (ordinary F) + fee F n k ≤ regularCap n k := by
  obtain ⟨a,ha⟩ := w.data
  have hc := ha.atlas.eq
  have h₁ := regular_split w ht
  have hv := z.short_regular w hh hk
  have h₂ := fee_bound w ht (by omega) hn
  unfold regularCap
  omega

theorem gain (h : Witness F n c B) (r : Second F c x Y)
    (hcase : Gram.Case lift F n Y.card) (hk : Y.card ≤ B.card) (hs : Y.card ≤ 43)
    (hN : 300 ≤ n) (h₃ : 4 ≤ k) (h₄ : k ≤ Y.card) (h₅ : Gram.checkGain lift k P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    4000*F.card + 1000*deficit n (ordinary F) + 1000*fee F n (level lift k) + P*n ≤
      1656*n^2 + 4000*n + 4000*(mainRows F (level lift Y.card)).card + 4000 := by
  cases lift with
  | false =>
    have hd := r.short h hk
    have ht := r.hit_pair_tiny h hk (by omega)
    have ha := regular_gain h r hk (show 2 ≤ k by omega) h₄ hs hN
    have hv := Gram.gain_sound h₅ hn hu
    simp only [Bool.false_eq_true,ite_false,level] at hv ⊢
    omega
  | true =>
    change Gram.Sparse F n Y.card at hcase
    obtain ⟨a,ha⟩ := h.data
    have hv := ha.atlas.eq
    have hh := hcase.split_count h h₃ h₄
    have ht := fee_bound h (show 2 ≤ k+1 by omega) (by omega) hN
    have he := Gram.gain_sound h₅ hn hu
    simp only [ite_true,Gram.base,Nat.add_sub_cancel,level] at he ht ⊢
    omega

theorem lite_gain {m : ℕ} (h : (WorstPoint.Dawn.lower F m).card ≤ m) (w : Witness F n c B)
    (hs : m ≤ 43) (hN : 300 ≤ n) (hk : 4 ≤ k) (hh : k ≤ m)
    (hc : Gram.checkGain true (k-1) P N j = true)
    (hn : N ≤ n) (hu : n < N+j) :
    4000*F.card + 1000*deficit n (ordinary F) + 1000*fee F n k + P*n ≤
      1656*n^2 + 4000*m + 4000*(mainRows F m).card := by
  obtain ⟨a,ha⟩ := w.data
  have hv := ha.atlas.eq
  have h₁ := WorstPoint.Dawn.lite_count h w hk hh
  have ht := fee_bound w (show 2 ≤ k by omega) (by omega) hN
  have he := Gram.gain_sound hc hn hu
  simp only [ite_true,Gram.base,Nat.sub_add_cancel (show 1 ≤ k by omega)] at he
  omega

end Tidal


end
end Conjectures.Erdos272
