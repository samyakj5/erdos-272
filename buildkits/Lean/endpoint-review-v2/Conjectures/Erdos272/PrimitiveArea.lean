module

public import Conjectures.Erdos272.BadPairs

/-! A uniform primitive-pair charge with a summed rounding error. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


variable {H : Block}

theorem Size.recip (h : Size n t) (hk : k ≤ n) :
    ∑ a ∈ sieve k, (1/(a:ℚ)) ≤ 2*t := by
  have hs : sieve k ⊆ Icc 1 n := by
    intro a ha
    have h1 := sieve_lb ha
    exact mem_Icc.mpr ⟨by omega,(mem_sieve.mp ha).1.trans hk⟩
  have h1 : (∑ a ∈ sieve k, (n:ℚ)/a) ≤ 2*(n:ℚ)*t := by
    have he := sum_le_sum (s := sieve k) (fun a ha =>
      err_floor n (show 0 < a by have := sieve_lb ha; omega))
    apply he.trans
    exact_mod_cast (sum_le_sum_of_subset (f := roundErr n) hs).trans h.round_sum
  apply (mul_le_mul_iff_right₀ h.ratpos).mp
  rw [mul_sum]
  simp only [← mul_div_assoc, mul_one]
  linarith only [h1]

theorem Size.touched_penalty (hn : Size n t) (hk : l+r ≤ n) (hh : Segment H)
    (hs : H ⊆ marks l r) :
    ((touching (marks l r) H \ prim l r).card:ℚ) ≤
      area (l+r) H.card * (23/50) + ((l:ℚ)+r)*(2*t) := by
  have ha : ∀ a ∈ sieve (l+r), ((touchedMults l r H a).card:ℚ) ≤
      area (l+r) H.card * wt a + ((l:ℚ)+r)*(1/(a:ℚ)) := by
    intro a h
    rw [← mul_div_assoc,mul_one]
    exact touchedMults_le hh hs (by have := sieve_lb h; omega)
  have he := sum_le_sum ha
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  have hb : ((touching (marks l r) H \ prim l r).card:ℚ) ≤
      ∑ a ∈ sieve (l+r), ((touchedMults l r H a).card:ℚ) := by
    exact_mod_cast touched_bad l r H
  have hl : (H.card:ℚ) ≤ (l:ℚ)+r := by
    have he := card_le_card hs
    rw [marks_card] at he
    exact_mod_cast he
  exact (hb.trans he).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sieve_sum _) (area_nonneg (Nat.cast_nonneg _) hl))
    (mul_le_mul_of_nonneg_left (hn.recip hk) (by positivity)))

theorem Size.touched_good (hn : Size n t) (hk : l+r ≤ n) (hh : Segment H)
    (hs : H ⊆ marks l r) :
    27/50*area (l+r) H.card ≤ ((touching (marks l r) H ∩ prim l r).card:ℚ) +
      3*((l:ℚ)+r)*t := by
  have he : ((touching (marks l r) H \ prim l r).card:ℚ) +
      (touching (marks l r) H ∩ prim l r).card = (touching (marks l r) H).card := by
    exact_mod_cast card_sdiff_add_card_inter _ _
  have hc := touching_count hs
  rw [marks_card,Nat.cast_add] at hc
  have hl : (H.card:ℚ) ≤ (l:ℚ)+r := by
    have hv := card_le_card hs; rw [marks_card] at hv; exact_mod_cast hv
  have ht : (1:ℚ) ≤ t := by exact_mod_cast hn.pos
  have ht' := mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ (l:ℚ)+r by positivity)
  linarith only [he,hc,hl,ht',hn.touched_penalty hk hh hs,Nat.cast_nonneg (α:=ℚ) H.card]

def paid (F : Family) (n c d : ℕ) (B : Block) :=
  tokens (byStep (rootedAP F c) d) c d \ ban n c B

def chargeError (n t d : ℕ) : ℚ := (roundErr n d:ℚ)*t

theorem Size.err_unit (h : Size n t) (d : ℕ) : (roundErr n d:ℚ) ≤ chargeError n t d := by
  unfold chargeError; exact_mod_cast Nat.le_mul_of_pos_right _ h.pos

theorem Scene.primitive_fill (h : Scene F n t c p B) (hb : step B = 1)
    (hg : Frame (byStep (rootedAP F c) d) c p d l m r) (hd : 0 < d) :
    ((byStep (rootedAP F c) d).card:ℚ) + 27/50*area (l+r) (overlap c d l r B).card ≤
      (l:ℚ)*((r-m:ℕ):ℚ) + 5*chargeError n t d + (paid F n c d B).card := by
  have h1 := hg.slice.grid_size (h.inside.sub ((byStep_sub _ _).trans (rooted_sub _ _))) hg.grid hd
  have hk := h1.trans (Nat.div_le_self _ _)
  have hv := h.size.touched_good hk (h.overlap_segment hb hd l r) (overlap_sub c d l r B)
  have he : ((byStep (rootedAP F c) d).card:ℚ) +
      (touching (marks l r) (overlap c d l r B) ∩ prim l r).card ≤
      (l:ℚ)*((r-m:ℕ):ℚ)+(l+r+1)+(paid F n c d B).card := by
    unfold paid
    exact_mod_cast hg.fill_prim hd n B
  have hm : (l:ℚ)+r+1 ≤ roundErr n d := by unfold roundErr; exact_mod_cast Nat.succ_le_succ h1
  have ht := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) t)
  have hu := h.size.err_unit d
  unfold chargeError at hu ⊢
  linarith only [he,hv,ht,hm,hu,Nat.cast_nonneg (α:=ℚ) t,Nat.cast_nonneg (α:=ℚ) (roundErr n d)]

theorem Size.charge_sum (h : Size n t) :
    6*∑ d ∈ Icc 1 n, chargeError n t d ≤ noise n := by
  have ht := Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 81)
  have hu : (10:ℚ)^40*((n:ℚ)*t^2) ≤ (n:ℚ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n ht)).trans h.nt_bound
  have he : ∑ d ∈ Icc 1 n, (roundErr n d:ℚ) ≤ 2*(n:ℚ)*t := by exact_mod_cast h.round_sum
  have h1 := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℚ) t)
  unfold chargeError noise
  rw [← sum_mul]
  linarith only [hu,h1,sq_nonneg (n:ℚ)]

end
end Conjectures.Erdos272
