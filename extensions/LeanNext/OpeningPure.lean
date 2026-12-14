module

public import LeanNext.OpeningCharge

/-! paper/tex/pairs.tex, eq:pairs-pr and the first charge of eq:pairs-two
in prop:pairs-long. A uniform 11:10 estimate for regular rows through
one centre. This version needs neither a cut nor any ordinary avoider.
We use the corrected primitive-pair sieve, the two actual extents for
small grids, and an analytic estimate once the width reaches 180. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.OpeningPure
open Finset ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {G : Family} {n d l r : ℕ} {c : ℤ} {V : Pool}

def fee (w : ℕ) :=
  if w < 3 then 1 else if w < 4 then 3 else if w < 8 then 17
  else if w < 12 then 32 else 60

private theorem small : ∀ l ∈ range 44, ∀ r ∈ range 44,
    0 < l → 0 < r → l+r ≤ 43 → l+r ≠ 12 →
    11*(l*r+(l+r)) + 10*(∑ t ∈ sieve (l+r), (l/t+r/t).choose 2) ≤
      10*((l+r).choose 2 + ((l+r)/6 - 1).choose 2) + 22 + fee (l+r) := by
  set_option maxHeartbeats 10000000 in
    set_option maxRecDepth 8000 in decide +kernel

private theorem middle : ∀ w ∈ range 180, 44 ≤ w →
    11*(w*w/4+w) + 10*(∑ t ∈ sieve w, (w/t).choose 2) ≤
      10*(w.choose 2 + (w/6 - 1).choose 2) + 82 := by
  set_option maxHeartbeats 8000000 in
    set_option maxRecDepth 8000 in decide +kernel

private theorem large {w p : ℕ} (hw : 180 ≤ w)
    (h : 27*w^2 + 100*(w/6 - 1).choose 2 ≤ 100*(p+1)) :
    11*(w*w/4+w) ≤ 10*p+82 := by
  let m := w/6 - 1
  have eq := pairs_card (board m)
  rw [card_pairs,card_board] at eq
  have lo : w ≤ 6*m+11 := by unfold m; omega
  have hi : 6*m ≤ w := by unfold m; omega
  have sqb : w*w ≤ 72*m.choose 2 + 28*w + 121 := by
    nlinarith only [eq,Nat.mul_le_mul lo lo,hi]
  have linear := Nat.mul_le_mul_right w hw
  rw [sq] at h
  unfold m at sqb
  omega

private theorem wide (hw : 44 ≤ l+r) :
    11*((l+r)*(l+r)/4+(l+r)) ≤ 10*(prim l r).card + 82 := by
  by_cases high : 180 ≤ l+r
  · exact large high (OpeningCharge.corrected_density l r)
  have h1 := OpeningCharge.corrected_cover l r
  have h2 : (∑ t ∈ sieve (l+r), (pairs (mults l r t)).card) ≤
      ∑ t ∈ sieve (l+r), ((l+r)/t).choose 2 := by
    apply sum_le_sum
    intro t ht
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le' (by have := sieve_lb ht; omega))
  have h3 := middle (l+r) (mem_range.mpr (by omega)) hw
  omega

private theorem edge (h : Grid V l r) (he : l = 0 ∨ r = 0) :
    11*V.card ≤ 10*(bills V l r).card + fee (l+r) := by
  have bound : V.card ≤ (Icc 2 (l+r)).card := by
    apply count_inj (fun p => (p.2-p.1).toNat)
    · intro p hp
      have := mem_box.mp (h.cells hp)
      have := h.long p hp
      rw [mem_Icc]
      omega
    intro p hp q hq eq
    have := mem_box.mp (h.cells hp)
    have := h.long p hp
    have := mem_box.mp (h.cells hq)
    have := h.long q hq
    apply Prod.ext <;> omega
  rw [Nat.card_Icc] at bound
  have narrow := h.narrow (by
    rintro ⟨p,hp,wide⟩
    have := mem_box.mp (h.cells hp)
    unfold Wide at wide
    omega)
  by_cases low : l+r ≤ 8
  · unfold fee
    split_ifs <;> omega
  have refill := h.refill
  rw [card_box,show l*r = 0 by rcases he with rfl|rfl <;> simp] at refill
  have density := prim_density l r
  have growth : 9*(l+r) ≤ (l+r)^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- A primitive pair missing from the bill is a distinct missing
endpoint cell. At width twelve use the integral unit of slack in
Grid.pay, which the sieve alone does not always recover. -/
theorem grid_cost (h : Grid V l r) :
    11*V.card ≤ 10*(bills V l r).card + fee (l+r) := by
  by_cases he : l = 0 ∨ r = 0
  · exact edge h he
  have hl : 0 < l := by omega
  have hr : 0 < r := by omega
  obtain ⟨paid,size⟩ := pure_two_sided h hl hr
  have prod := product_bound l r
  by_cases high : 44 ≤ l+r
  · have price := wide high
    have flat : fee (l+r) = 60 := by unfold fee; split_ifs <;> omega
    omega
  by_cases twelve : l+r = 12
  · have spare := h.pay.1
    rw [twelve] at prod
    rw [twelve,show fee 12 = 60 by decide]
    omega
  have h1 := OpeningCharge.corrected_cover l r
  have h2 : (∑ t ∈ sieve (l+r), (pairs (mults l r t)).card) ≤
      ∑ t ∈ sieve (l+r), (l/t+r/t).choose 2 := by
    apply sum_le_sum
    intro t ht
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le (by have := sieve_lb ht; omega))
  have h3 := small l (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))
    hl hr (by omega) twelve
  omega

def rate (n d : ℕ) := room n 2 d + 2*room n 3 d + 14*room n 4 d +
  15*room n 8 d + 28*room n 12 d

theorem rate_total (n : ℕ) : 8*(∑ d ∈ Icc 1 n, rate n d) ≤ 71*(n-1) := by
  unfold rate
  simp only [sum_add_distrib,← mul_sum]
  have r2 := room_total n (by decide : 0 < 2)
  have r3 := room_total n (by decide : 0 < 3)
  have r4 := room_total n (by decide : 0 < 4)
  have r8 := room_total n (by decide : 0 < 8)
  have r12 := room_total n (by decide : 0 < 12)
  omega

private theorem fee_le (h : Grid V l r) (hw : (l+r)*d < n) :
    fee (l+r) ≤ rate n d := by
  have hr : ∀ k ≤ l+r, room n k d = 1 := fun k hk =>
    ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hw)
  have r2 := hr 2 (grid_long h)
  unfold fee rate
  split
  · omega
  have r3 := hr 3 (by omega)
  split
  · omega
  have r4 := hr 4 (by omega)
  split
  · omega
  have r8 := hr 8 (by omega)
  split
  · omega
  have r12 := hr 12 (by omega)
  omega

/-- The 11:10 count for a pure rooted family applies on every board. -/
theorem pure_root (hb : Inside n G) (hc : Star G c) :
    11*(regular G).card ≤ 10*(covered (regular G) c).card + 9*n := by
  have bound (d : ℕ) (hd : d ∈ Icc 1 n) :
      11*(byStep (regular G) d).card ≤
      10*(tokens (byStep (regular G) d) c d).card + rate n d := by
    by_cases he : (byStep (regular G) d).Nonempty
    · have s := regular_slice hc d
      obtain ⟨l,r,hg⟩ := s.grid he
      have sub : byStep (regular G) d ⊆ G := (byStep_sub _ _).trans (regular_sub _)
      have hw := (s.bounds (hb.sub sub) hg).2.2
      have hp := grid_cost hg
      rw [s.count] at hp
      have ht := s.bill_le (mem_Icc.mp hd).1 l r
      exact hp.trans (Nat.add_le_add (Nat.mul_le_mul_left 10 ht) (fee_le hg hw))
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
    exact Nat.zero_le _
  have sum := sum_le_sum bound
  rw [sum_add_distrib,← mul_sum,← mul_sum,← steps_count hb] at sum
  have tokens := tokens_sum (regular G) c n ∅
  simp at tokens
  have cost := rate_total n
  omega

end
end Conjectures.Erdos272.Middle.OpeningPure
