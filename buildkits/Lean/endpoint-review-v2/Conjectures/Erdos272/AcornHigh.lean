module

public import Conjectures.Erdos272.AcornTables

/-! The high-witness argument for finite bands, with a supplied regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n N s : ℕ} {F : Family} {B : Block} {c : ℤ} {fee : ℕ → ℕ} {zs : List Slab}

theorem heavy_zero {n V A R : ℕ}
    (hw : 20*R+21*A ≤ 20*(n-1).choose 2 + 11*n + V) : Heavy n A R 0 V := by
  unfold Heavy
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2400000 in
theorem Witness.dominant632 (wit : Witness F n c B) (hn : 632 ≤ n) (hu : n ≤ 739)
    (hr : 4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1664*n^2)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n := by
  have hf := wit.good
  have hb := wit.inside
  have htoll := PairRay.Descent.budget hn hu toll632
  by_cases hl : 4*B.card < 3*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have ht := wit.tiny_large (by omega)
    have hh' : 0 < B.card-1 := by omega
    have hj : 1 ≤ (n-1)/(B.card-1) := (Nat.le_div_iff_mul_le hh').mpr (by omega)
    have hk : (n-1)/(B.card-1) ≤ 12 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hL := Dominant.limited hb wit.lower hh'
    have hw := weighted551 hf hb wit.point (by omega) (by omega) hk hL
    have hpay (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :=
      hw.trans (Nat.add_le_add_left (fineTotal_mono he) _)
    have h0 (hs : 2*n ≤ 3*B.card) : Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have rows : LowerRows n B.card (Holes.deficit n (ordinary F))
        (gaps F c).card 23825 :=
      ⟨(fun hk' => tangent_lower lim (by omega) wit.two hk' htoll),
       absolute_lower lim (by omega) wit.two htoll⟩
    unfold szabo base at hbad
    by_cases hsmall : 10000*B.card ≤ 3000*n
    · have hw' := weighted_acorn hf hb wit.point (by omega) (by omega) hj hk hL
      have ha := heavy_slabs_sound (x:=1) (fee:=acornFee) (i:=800) (by decide : 0 < 632) hn hsmall wit.two hr hp rows
        (fun k he => heavy_one (O:=(ordinary F).card) hr (by
          have := fineTotal_mono he
          unfold acornFee
          omega))
        (fun _ => by exfalso; omega) (by omega) dense632_checked
      omega
    have hp' (hs : 2*n ≤ 3*B.card) :=
      weighted551 hf hb wit.point (by omega) (by omega) (by decide) (h0 hs)
    by_cases hmed : 10000*B.card ≤ 5800*n
    · have ha := heavy_slabs_sound (by decide : 0 < 632) hn hmed wit.two hr hp rows
        (fun k he => heavy_zero (hpay k he)) (fun h => heavy_zero (hp' h))
        (by omega) plain632_checked
      omega
    have ha := top_sound (by decide : 0 < 632) hn lim htoll (by omega) (by omega) hl hp
      hpay hp' (by omega) sparse632_checked
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272

