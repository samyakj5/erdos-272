module

public import Conjectures.Erdos272.HazelFew

/-! The high-witness argument for finite bands, with a supplied regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n N s : ℕ} {F : Family} {B : Block} {c : ℤ} {fee : ℕ → ℕ} {zs : List Slab}


set_option maxRecDepth 120000 in
set_option maxHeartbeats 34000000 in
theorem Witness.dominant400 (wit : Witness F n c B) (hn : 400 ≤ n) (hu : n ≤ 449)
    (hh : 985*n < 10000*B.card) : F.card ≤ szabo n := by
  have hr := wit.regular400 hn hu
  have hf := wit.good
  have hb := wit.inside
  have htoll := PairRay.Descent.budget hn hu Hazel.toll400
  by_cases hl : 4*B.card < 3*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have hh' : 0 < B.card-1 := by omega
    have hj : 1 ≤ (n-1)/(B.card-1) := (Nat.le_div_iff_mul_le hh').mpr (by omega)
    have hk : (n-1)/(B.card-1) ≤ 10 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hL := Dominant.limited hb wit.lower hh'
    have hw := Rate23.weighted hf hb wit.point (by omega) (by omega) hk hL
    have hpay (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :
        20*(crooked (through F c)).card + 23*(regular F).card ≤ 20*(n-1).choose 2 + 37*n + Hazel.flat k :=
      hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2070 he) _)
    have h0 (hs : 2*n ≤ 3*B.card) : Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have hp' (hs : 2*n ≤ 3*B.card) :=
      Rate23.weighted hf hb wit.point (by omega) (by omega) (by decide) (h0 hs)
    obtain ⟨u,Y,r,htwo,hk'⟩ := wit.choose_second (by omega)
    obtain ⟨v1,v2,v3,v4,_⟩ := Hazel.prices400 hn hu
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
      · exact Hazel.price_zero (k:=10) (by omega) hmax hp (hpay 10 hk) v1 h1
      by_cases h2 : B.card ≤ (n+1)/2
      · exact Hazel.price_zero (k:=4) (by omega) hmax hp (hpay 4 (Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v2 h2
      by_cases h3 : 2*n ≤ 3*B.card
      · exact Hazel.price_zero (by omega) (k:=0) (by have := wit.dense_tiny (by omega) h3 hbad (by omega); simpa [Nat.add_comm] using this) hp (hp' h3) v4 (by omega)
      exact Hazel.price_zero (k:=1) (by omega) hmax hp (hpay 1 (Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v3 (by omega)
    have hm : 10000*(tiny F).card ≤ 25*n := by omega
    have rows : LowerRows n B.card (Holes.deficit n (ordinary F))
        (gaps F c).card 32647 :=
      ⟨(fun hk' => tangent_lower lim (by omega) wit.two hk' htoll),
       absolute_lower lim (by omega) wit.two htoll⟩
    unfold szabo base at hbad
    by_cases hsmall : 10000*B.card ≤ 1200*n
    · have hw' := Rate23.weightedA hf hb wit.point (by omega) (by omega) hj hk hL
      by_cases hy : 6 ≤ Y.card
      case neg => exact hbad.not_ge (Hazel.limited_five wit r hn hu (by omega) (by omega) (by omega))
      have hv := r.regular_cap wit (by decide : 2 ≤ (6:ℕ)) hy hk'
      have hv' := acornReg_sound Hazel.credit400 hn (by omega)
      have hr' : 4000*(regular F).card + 1000*Holes.deficit n (ordinary F) ≤
          2*823*n^2 := by omega
      have hpaid (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :
          Hazel.Heavy23 823 n (regular F).card (crooked (through F c)).card 1 (Hazel.plus k) :=
        Hazel.one23 (O:=(ordinary F).card) (by omega) (by decide) hr' (by
          have := Nat.mul_le_mul_left 2070 he
          unfold Hazel.plus
          omega)
      by_cases hlow : 10000*B.card ≤ 1000*n
      · have hs := PairRay.RankPrime.budget (by decide : 0 < 400) hn hu
          (by omega : B.card ≤ 44) Hazel.fee400_44
        have hrow : LowerRows n B.card (Holes.deficit n (ordinary F)) (gaps F c).card 24787 :=
          ⟨(fun hk' => tangent_prime_root lim (by omega) wit.two hk' hs),
          absolute_prime_root lim (by omega) wit.two hs⟩
        have ha := Hazel.heavy_slabs_sound (c:=823) (x:=1) (fee:=Hazel.plus) (i:=985)
          (by decide : 0 < 400) hn (by omega) hlow wit.two hr' hm hp hrow hpaid
          (fun _ => by exfalso; omega) hh Hazel.early400_checked
        omega
      have hs := PairRay.RankPrime.budget (by decide : 0 < 400) hn hu
          (by omega : B.card ≤ 53) Hazel.fee400_53
      have hrow : LowerRows n B.card (Holes.deficit n (ordinary F)) (gaps F c).card 26303 :=
        ⟨(fun hk' => tangent_prime_root lim (by omega) wit.two hk' hs),
        absolute_prime_root lim (by omega) wit.two hs⟩
      have ha := Hazel.heavy_slabs_sound (c:=823) (x:=1) (fee:=Hazel.plus) (i:=1000)
        (by decide : 0 < 400) hn (by omega) (by omega : 10000*B.card ≤ 1200*n) wit.two hr' hm hp hrow hpaid
        (fun _ => by exfalso; omega) (by omega) Hazel.first400_checked
      omega
    by_cases hmed : 10000*B.card ≤ 5800*n
    · have ha := Hazel.heavy_slabs_sound (c:=836) (x:=0) (fee:=Hazel.flat) (by decide : 0 < 400) hn (by omega) hmed wit.two hr hm hp rows
        (fun k he => Hazel.zero23 (hpay k he)) (fun h => Hazel.zero23 (hp' h))
        (by omega) Hazel.plain400_checked
      omega
    have ha := Hazel.top_sound (by decide : 0 < 400) hn (by omega) lim htoll (by omega) (by omega) hl hm hp
      hpay hp' (by omega) Hazel.sparse400_checked
    omega
  exact PairRay.three_quarters hf hb wit.point (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272




