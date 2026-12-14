module

public import Conjectures.Erdos272.Cross

/-! Few large members can differ substantially from a longest progression. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {P : Block}
open scoped Classical

theorem wide_penalty (h : Longest S P) (hp : Line P d) (hz : z ∉ P)
    (hq : 0 < k) (hm : 8*k ≤ P.card) :
    50*k^2 ≤ 50*(rowTriples S z).card + 46*k^2 + 100*(P.card+1) := by
  obtain ⟨L,R,hl,hr,hL,hR,h1,h2,hsep⟩ := hp.ends hq hm
  let H := fun p => hits P d z L p ×ˢ hits P d z R p
  let B := (sieve P.card).biUnion H
  have hb : B.card ≤ ∑ p ∈ sieve P.card, (k/p+1)^2 := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hpp
    have hpp' : 0 < p := by have := sieve_lb hpp; omega
    have hL' := hits_count hp hL hl hpp' z
    have hR' := hits_count hp hR hr hpp' z
    rw [h1] at hL'
    rw [h2] at hR'
    rw [show H p = _ ×ˢ _ from rfl,card_product,sq]
    exact Nat.mul_le_mul hL' hR'
  have he : (L ×ˢ R).card ≤ (rowTriples S z).card + B.card := by
    apply count_union
    intro p hp'
    obtain ⟨hx,hy⟩ := mem_product.mp hp'
    by_cases ha : Spans S z p.1 p.2
    · have hs := hsep _ hx _ hy
      obtain ⟨j,hj,hx',hy'⟩ := h.hit hp (hl hx) (hr hy) hz hs.1 hs.2 ha
      exact .inr (mem_biUnion.mpr ⟨j,hj,mem_product.mpr
        ⟨mem_filter.mpr ⟨hx,hx'⟩,mem_filter.mpr ⟨hy,hy'⟩⟩⟩)
    exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨h.sub (hl hx),h.sub (hr hy)⟩,ha⟩)
  rw [card_product,h1,h2,← sq] at he
  have := sieve_cross P.card k
  omega

theorem long_row (h : Longest S P) (hn : Size n t) (hm : t^38 ≤ P.card)
    (hz : z ∉ P) : t^73 ≤ (rowTriples S z).card := by
  let q := P.card/8
  have h1 : t^37 ≤ q := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [mul_comm]; exact (hn.gap (by decide) (by decide)).trans hm)
  have h2 : 10^40 ≤ q := hn.big.trans ((Nat.le_self_pow (by decide) _).trans h1)
  have he := wide_penalty h h.ap.line hz (show 0 < q by omega)
    (show 8*q ≤ P.card by dsimp [q]; omega)
  have ht : 50*t^73 ≤ q^2 := (hn.gap (by decide : 73 < 74) (by decide)).trans (by
    rw [show 74 = 37*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left h1 2)
  have hh : 1000*q ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
  have ha : P.card+1 ≤ 8*q+8 := by dsimp [q]; omega
  omega

def far (F : Family) (t : ℕ) := (heavy F t).filter (fun S => t^34 ≤ (fringe S).card)
def close (F : Family) (t : ℕ) := (heavy F t).filter (fun S => (fringe S).card < t^34)

@[simp] theorem mem_far : S ∈ far F t ↔ S ∈ heavy F t ∧ t^34 ≤ (fringe S).card := mem_filter
@[simp] theorem mem_close : S ∈ close F t ↔ S ∈ heavy F t ∧ (fringe S).card < t^34 := mem_filter

theorem heavy_sub (F : Family) (t : ℕ) : heavy F t ⊆ F :=
  fun _ hs => (mem_crooked.mp (mem_heavy.mp hs).1).1
theorem far_sub (F : Family) (t : ℕ) : far F t ⊆ F :=
  (filter_subset _ _).trans (heavy_sub ..)
theorem close_sub (F : Family) (t : ℕ) : close F t ⊆ F :=
  (filter_subset _ _).trans (heavy_sub ..)

theorem far_many (hb : Inside n F) (hn : Size n t) (hs : S ∈ far F t) :
    t^107 ≤ (privateTriples S).card := by
  obtain ⟨he,hk⟩ := mem_far.mp hs
  have hm := (mem_heavy.mp he).2
  have h := core_longest (card_pos.mp (Nat.zero_lt_of_lt hm))
  by_cases hlarge : t^38 ≤ (core S).card
  · rw [show 107 = 34+73 by decide,pow_add]
    apply (Nat.mul_le_mul_right _ hk).trans
    exact pack_rows sdiff_subset (fun _ hx => long_row h hn hlarge (mem_sdiff.mp hx).2)
  exact (Nat.pow_le_pow_right hn.pos (by decide)).trans
    (short_spine h (hb (far_sub _ _ hs)) hn hm (lt_of_not_ge hlarge))

theorem far_count (hf : Good F) (hb : Inside n F) (hn : Size n t) :
    t^6*(far F t).card ≤ n^2 := by
  have h := pack_triples (hf.sub (far_sub F t)) (hb.sub (far_sub F t))
    (fun _ hs => far_many hb hn hs)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n by have := hn.huge; omega)
  calc
    _ = (far F t).card * (t^6*n) := by ring
    _ ≤ (far F t).card * (t^6*t^101) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn.upper)
    _ ≤ n^3 := by rw [← pow_add]; exact h
    _ = n^2*n := by ring

end
end Conjectures.Erdos272
