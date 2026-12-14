module

public import Conjectures.Erdos272.Ledger

/-! Explicit quadratic scale for the one- and two-avoider inequalities. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B C : Block} {t : ℕ}

def extent (S : Block) : ℕ := S.card-1
def tri (N b : ℚ) := (N-b)^2/2
def noise (n : ℕ) : ℚ := (n:ℚ)^2 / 10^35

theorem extent_cast (hs : S.Nonempty) : (extent S : ℚ) = (S.card:ℚ)-1 := by
  rw [extent,Nat.cast_sub (card_pos.mpr hs),Nat.cast_one]

theorem extent_cast_int (hs : S.Nonempty) : (extent S : ℤ) = (S.card:ℤ)-1 := by
  rw [extent,Nat.cast_sub (card_pos.mpr hs),Nat.cast_one]

theorem Line.span (h : Line S d) :
    hi S - lo S = (extent S : ℤ)*d := by rw [h.width,extent_cast_int h.ne]

theorem Size.npos (hn : Size n t) : 0 < n := by have := hn.huge; omega

theorem Size.ratpos (hn : Size n t) : 0 < (n:ℚ) := by exact_mod_cast hn.npos

theorem Size.le_prod (hn : Size n t) : (n:ℚ) ≤ (n:ℚ)*t := by exact_mod_cast hn.linear.2

theorem LargeFamily.noisy (h : LargeFamily F n t) :
    (losses F n t : ℚ) + 1000*(n:ℚ)*t ≤ noise n := by
  have hk : (10:ℚ)^40*((losses F n t : ℚ)+1000*n*t) ≤ 1006*(n:ℚ)^2 := by
    exact_mod_cast h.loss_limit
  unfold noise
  linarith only [hk,sq_nonneg (n:ℚ)]

theorem Size.noisy (h : Size n t) : 1000*(n:ℚ)*t ≤ noise n := by
  have hk : (10:ℚ)^40*((n:ℚ)*t) ≤ (n:ℚ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left _ h.linear.1).trans h.nt_bound
  unfold noise
  linarith only [hk,sq_nonneg (n:ℚ)]

theorem Size.low_noise (h : Size n t) : 1000*(n:ℚ) ≤ noise n := by
  linarith only [h.le_prod,h.noisy]

theorem Rooted.avoid_extent (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    (miss n c B).card + extent B + 2 = n := by
  obtain ⟨hs,hn⟩ := mem_avoids.mp hb
  have he := miss_card h.mem (h.inside hs) hn
  have hk := card_pos.mpr (h.good.ne h.toLargeFamily.many hs)
  unfold extent
  omega

theorem Rooted.ban_size (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    tri n (extent B) ≤ ((ban n c B).card:ℚ)+3*n := by
  have h1 : ((miss n c B).card:ℚ) + extent B + 2 = n := by exact_mod_cast h.avoid_extent hb
  have h2 : 2*((ban n c B).card:ℚ) + (miss n c B).card =
      (miss n c B).card*((miss n c B).card:ℚ) := by
    unfold ban
    exact_mod_cast pairs_card (miss n c B)
  unfold tri
  rw [← h1]
  linarith only [h2, Nat.cast_nonneg (α := ℚ) (miss n c B).card,
    Nat.cast_nonneg (α := ℚ) (extent B)]

theorem Rooted.single (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    tri n (extent B) + (↑(used F c \ ban n c B).card : ℚ) ≤ (regular F).card + noise n := by
  have h1 : ((ban n c B).card:ℚ) + (used F c \ ban n c B).card ≤
      (regular F).card + (losses F n t:ℚ) := by exact_mod_cast h.one hb
  linarith only [h1,h.ban_size hb,h.toLargeFamily.noisy,h.size.le_prod,Nat.cast_nonneg (α:=ℚ) n]

theorem Rooted.double (h : Rooted F n t c) (hb : B ∈ avoids F c) (hd : C ∈ avoids F c) :
    tri n (extent B) + tri n (extent C) ≤
      ((regular F).card:ℚ) + noise n + 3*n*(miss n c B ∩ miss n c C).card := by
  have h1 : ((ban n c B).card:ℚ) + (ban n c C).card ≤ (regular F).card +
      (losses F n t:ℚ) + 3*n*(miss n c B ∩ miss n c C).card := by exact_mod_cast h.both hb hd
  linarith only [h1,h.ban_size hb,h.ban_size hd,h.toLargeFamily.noisy,
    h.size.le_prod,Nat.cast_nonneg (α:=ℚ) n]

theorem Rooted.plain (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    tri n (extent B) ≤ ((regular F).card:ℚ) + noise n :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (h.single hb)

theorem Rooted.avoid_lb (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    n ≤ 12 * extent B := by
  have h1 := h.plain hb
  have h2 : 12*((regular F).card:ℚ) ≤ 5*(n:ℚ)^2+24*n*t := by
    exact_mod_cast regular_bound h.good h.inside h.size
  have h3 := h.size.noisy
  unfold noise tri at h1
  unfold noise at h3
  by_contra! hlt
  have he : 12*(extent B:ℚ) < n := by exact_mod_cast hlt
  have hh := mul_pos (sub_pos.mpr he) h.size.ratpos
  linarith only [hh,h1,h2,h3,sq_nonneg ((n:ℚ)-12*extent B),sq_nonneg (n:ℚ)]

theorem Rooted.few_AP (h : Rooted F n t c) (hb : B ∈ avoids F c) :
    2*(regular F).card ≤ 27*(avoids (regular F) c).card + 25*losses F n t + 104*n*t := by
  have hh := regular_surplus (h.inside.sub (through_sub F c)) h.size (star_through F c)
  rw [← rooted_eq] at hh
  have h1 := h.used_le hb
  unfold used at h1
  unfold rootedAP at h1 hh
  have ht := split_through (regular F) c
  omega

theorem Rooted.finish (h : Rooted F n t c) (hs : 1 ≤ (avoids F c).card)
    (ha : 100000*((avoids (regular F) c).card:ℚ) ≤ (n:ℚ)^2) :
    F.card ≤ base n := by
  apply near_full h.good h.inside h.mem hs
  intro B hb
  have h1 := h.plain hb
  have hh : 2*((regular F).card:ℚ) ≤ 27*(avoids (regular F) c).card +
      25*losses F n t + 104*n*t := by exact_mod_cast h.few_AP hb
  have hn := h.toLargeFamily.noisy
  unfold noise at hn h1
  unfold tri at h1
  by_contra! hlt
  have hk : 40*(extent B:ℚ) < 39*n := by
    exact_mod_cast (show 40*extent B < 39*n by unfold extent; omega)
  have hv := mul_pos (sub_pos.mpr hk) h.size.ratpos
  linarith only [hv,ha,h1,hh,hn,sq_nonneg ((39:ℚ)*n-40*extent B),
    sq_nonneg (n:ℚ),show 0 ≤ (n:ℚ)*t by positivity]

end
end Conjectures.Erdos272
