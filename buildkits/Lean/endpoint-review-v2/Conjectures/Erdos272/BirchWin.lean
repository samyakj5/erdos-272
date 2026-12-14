module

public import Conjectures.Erdos272.BirchPrices
public import Conjectures.Erdos272.HazelDense
public import Conjectures.Erdos272.GirthLower
public import Conjectures.Erdos272.MillRegularShort

/-! The high-witness argument for finite bands, with a supplied regular estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n N s M K k i top v : ℕ} {F : Family} {B Y : Block} {c x : ℤ} {fee : ℕ → ℕ} {zs : List Slab}


set_option maxRecDepth 120000 in
set_option maxHeartbeats 34000000 in
theorem Witness.birch (wit : Witness F n c B) (r : Second F c x Y) (htwo : 2 ≤ Y.card)
    (hk' : Y.card ≤ B.card) (hN : 300 ≤ N) (hn : N ≤ n) (hu : n ≤ M) (hM : M ≤ 368)
    (hb0 : 44 ≤ B.card) (hh : i*n < 10000*B.card) (hend : 10000*B.card ≤ top*n)
    (hK : k = 3 ∨ 2 ≤ k ∧ k ≤ Y.card) (hlo : 501 ≤ v)
    (hc : acornReg k N (2*v) (M+1-N) = true)
    (hfee : (K = 0 ∧ PairRay.Descent.toll M M ≤ s*N) ∨
        (B.card ≤ K ∧ PairRay.RankPrime.toll N M K M ≤ s*N))
    (htab : (top ≤ 2100 ∧ Birch.heavySlabs v top Birch.plus 1 N s i zs = true) ∨
      Birch.heavySlabs v top Birch.flat 0 N s i zs = true) : F.card ≤ szabo n := by
  have hcap : 4*(regular F).card + Holes.deficit n (ordinary F) ≤ regularCap n k := by
    rcases hK with rfl|⟨h1,h2⟩
    · exact wit.bare_mill_cap
    exact r.regular_cap wit h1 h2 hk'
  have hr : 4000*(regular F).card + 1000*Holes.deficit n (ordinary F) ≤ 2*v*n^2 := by
    have := acornReg_sound hc hn (show n < N+(M+1-N) by omega)
    omega
  have hf := wit.good
  have hb := wit.inside
  by_cases hl : 100*B.card ≤ 71*n
  · by_contra! hbad
    obtain ⟨a,lim⟩ := wit.data
    have hd := wit.divide
    have hp := PairRay.rooted hf hb wit.point wit.misses
    have hh' : 0 < B.card-1 := by omega
    have hj : 1 ≤ (n-1)/(B.card-1) := (Nat.le_div_iff_mul_le hh').mpr (by omega)
    have hk : (n-1)/(B.card-1) ≤ 8 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hh').mpr (by omega))
    have hL := Dominant.limited hb wit.lower hh'
    have hw := Ramp23.weighted hf hb wit.point (by omega) (by omega) hk hL
    have hpay (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :
        20*(crooked (through F c)).card + 23*(regular F).card ≤ 20*(n-1).choose 2 + 37*n + Birch.flat k :=
      hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2070 he) _)
    have h0 (hs : 2*n ≤ 3*B.card) : Limited F c 0 := by
      intro I hi
      exact (hbad.not_ge (PairRay.large_interval hf hb wit.point (fun S hS => by
        have := wit.lower S hS
        omega) hi)).elim
    have hp' (hs : 2*n ≤ 3*B.card) :=
      Ramp23.weighted hf hb wit.point (by omega) (by omega) (by decide) (h0 hs)
    obtain ⟨v1,v2,v3,v4⟩ := Birch.prices300 (n:=n) (by omega) (by omega)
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
      · exact Birch.price_zero (k:=8) (by omega) hmax hp (hpay 8 hk) v1 h1
      by_cases h2 : B.card ≤ (n+1)/2
      · exact Birch.price_zero (k:=4) (by omega) hmax hp (hpay 4 (Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v2 h2
      by_cases h3 : 2*n ≤ 3*B.card
      · exact Birch.price_zero (by omega) (k:=0) (by have := wit.dense_tiny (by omega) h3 hbad (by omega); simpa [Nat.add_comm] using this) hp (hp' h3) v4 (by omega)
      exact Birch.price_zero (k:=1) (by omega) hmax hp (hpay 1 (Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul hh').mpr (by omega)))) v3 (by omega)
    have hm : 10000*(tiny F).card ≤ 34*n := by omega
    have rows : LowerRows n B.card (Holes.deficit n (ordinary F)) (gaps F c).card s := by
      rcases hfee with ⟨-,hz⟩|⟨hu',hz⟩
      · have htoll := PairRay.Descent.budget hn hu hz
        exact ⟨(fun hk' => tangent_lower lim (by omega) wit.two hk' htoll),
          absolute_lower lim (by omega) wit.two htoll⟩
      have htoll := PairRay.RankPrime.budget (by omega : 0 < N) hn hu hu' hz
      exact ⟨(fun hk' => tangent_prime_root lim (by omega) wit.two hk' htoll),
        absolute_prime_root lim (by omega) wit.two htoll⟩
    unfold szabo base at hbad
    rcases htab with ⟨hsmall,hz⟩|hz
    · have hv := Ramp23.weightedA hf hb wit.point (by omega) (by omega) hj hk hL
      have hpaid (k : ℕ) (he : (n-1)/(B.card-1) ≤ k) :
          Hazel.Heavy23 v n (regular F).card (crooked (through F c)).card 1 (Birch.plus k) :=
        Hazel.one23 (O:=(ordinary F).card) (by omega) hlo hr (by
          have := Nat.mul_le_mul_left 2070 he
          unfold Birch.plus
          omega)
      have ha := Birch.heavy_slabs_sound (by omega : 0 < N) hn (by omega) hend wit.two hr hm hp rows
        hpaid (fun _ => by have := Nat.mul_le_mul_right n hsmall; exfalso; omega) hh hz
      omega
    have ha := Birch.heavy_slabs_sound (c:=v) (x:=0) (fee:=Birch.flat) (by omega : 0 < N)
      hn (by omega) hend wit.two hr hm hp rows (fun k he => Hazel.zero23 (hpay k he))
      (fun h => Hazel.zero23 (hp' h)) hh hz
    omega
  exact PairRay.seventy hf hb wit.point (by omega) (fun S hs => by
    have := wit.lower S hs
    omega)

end WorstPoint
end
end Conjectures.Erdos272
