module

public import Conjectures.Erdos272.GroveNumbers

/-! The high-witness argument for finite bands, with a supplied regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n N s : ℕ} {F : Family} {B : Block} {c : ℤ} {fee : ℕ → ℕ} {zs : List Slab}


set_option maxRecDepth 44000 in
set_option maxHeartbeats 8200000 in
theorem Witness.dominant500 (wit : Witness F n c B) (hn : 500 ≤ n) (hu : n ≤ 574)
    (hh : 790*n < 10000*B.card) : F.card ≤ szabo n := by
  have hr := wit.regular500 hn hu
  have hf := wit.good
  have hb := wit.inside
  have htoll := PairRay.Descent.budget hn hu Grove.toll500
  by_cases hl : 4*B.card < 3*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have hh' : 0 < B.card-1 := by omega
    have hj : 1 ≤ (n-1)/(B.card-1) := (Nat.le_div_iff_mul_le hh').mpr (by omega)
    have hk : (n-1)/(B.card-1) ≤ 12 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hL := Dominant.limited hb wit.lower hh'
    have hw := weightedPlane hf hb wit.point (by omega) (by omega) hk hL
    have hpay (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :=
      hw.trans (Nat.add_le_add_left (Grove.plane_mono he) _)
    have h0 (hs : 2*n ≤ 3*B.card) : Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have hp' (hs : 2*n ≤ 3*B.card) :=
      weightedPlane hf hb wit.point (by omega) (by omega) (by decide) (h0 hs)
    obtain ⟨u,Y,r,htwo,hk'⟩ := wit.choose_second (by omega)
    obtain ⟨v1,v2,v3,v4,v5,v6⟩ := Grove.prices500 hn hu
    by_cases ht : (tiny F).card ≤ 1
    case neg =>
      have hy : Y.card = 2 := by
        by_contra h
        exact ht (r.hit_pair_tiny wit hk' (by omega))
      have hmax : (gaps F c).card + (tiny F).card ≤ n+n/3+1 := by
        by_cases hb : n/3+1 < (tiny F).card
        · have := wit.many_tiny (by omega) hb
          omega
        have hs := r.small_away wit (by omega)
        rw [hy] at hs
        omega
      apply hbad.not_ge
      refine hd.trans ?_
      by_cases h1 : B.card ≤ n/4
      · exact Grove.price_zero (by omega) hmax hp (hpay 12 hk) v1 h1
      by_cases h2 : B.card ≤ (n+1)/2
      · exact Grove.price_zero (by omega) hmax hp (hpay 4 (Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v2 h2
      by_cases h3 : 2*n ≤ 3*B.card
      · exact Grove.price_zero (by omega) hmax hp (hp' h3) v4 (by omega)
      exact Grove.price_zero (by omega) hmax hp (hpay 1 (Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v3 (by omega)
    have hm : 10000*(tiny F).card ≤ 20*n := by omega
    have rows : LowerRows n B.card (Holes.deficit n (ordinary F))
        (gaps F c).card 28070 :=
      ⟨(fun hk' => tangent_lower lim (by omega) wit.two hk' htoll),
       absolute_lower lim (by omega) wit.two htoll⟩
    unfold szabo base at hbad
    by_cases hsmall : 10000*B.card ≤ 3500*n
    · have hw' := weighted_plane hf hb wit.point (by omega) (by omega) hj hk hL
      have hb' (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :
          Oak.Heavy 834 n (regular F).card (crooked (through F c)).card 1 (Grove.groveFee k) :=
        Oak.heavy_one (O:=(ordinary F).card) (by omega) (by decide) hr (by
          have := Grove.plane_mono he
          unfold Grove.groveFee
          omega)
      by_cases h1 : 1800*n < 10000*B.card
      · have ha := Grove.heavy_slabs_sound (c:=834) (x:=1) (fee:=Grove.groveFee) (i:=1800)
          (by decide : 0 < 500) hn hu hsmall wit.two hr hm hp rows hb'
          (fun _ => by exfalso; omega) h1 Grove.second500_checked
        omega
      by_cases hy : 5 ≤ Y.card
      · have hv := r.regular_cap wit (by decide : 2 ≤ (5:ℕ)) hy hk'
        have hv' := acornReg_sound Grove.credit500 hn (by omega)
        have hr' : 4000*(regular F).card + 1000*Holes.deficit n (ordinary F) ≤
            2*826*n^2 := by omega
        have ha := Grove.heavy_slabs_sound (c:=826) (x:=1) (fee:=Grove.groveFee) (i:=790)
          (by decide : 0 < 500) hn hu hsmall wit.two hr' hm hp rows
          (fun k he => Oak.heavy_one (O:=(ordinary F).card) (by omega) (by decide) hr' (by
            have := Grove.plane_mono he
            unfold Grove.groveFee
            omega))
          (fun _ => by exfalso; omega) (by omega) Grove.first500_checked
        omega
      have hv := (r.small_away wit (by omega)).trans
        (Nat.mul_le_mul_right n (show (Y.card-1)^2 ≤ 9 from
          Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2))
      by_cases hn8 : B.card ≤ n/8
      · have := Grove.price_one (by omega) hv ht hp (hb' 12 hk) v5 hn8
        unfold szabo base at this
        omega
      have he := Grove.price_one (by omega) hv ht hp (hb' 8 (Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v6 (by omega)
      unfold szabo base at he
      omega
    by_cases hmed : 10000*B.card ≤ 5800*n
    · have ha := Grove.heavy_slabs_sound (c:=834) (by decide : 0 < 500) hn hu hmed wit.two hr hm hp rows
        (fun k he => Oak.heavy_zero (hpay k he)) (fun h => Oak.heavy_zero (hp' h))
        (by omega) Grove.plain500_checked
      omega
    have ha := Grove.top_sound (by decide : 0 < 500) hn hu lim htoll (by omega) (by omega) hl hm hp
      hpay hp' (by omega) Grove.sparse500_checked
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272



