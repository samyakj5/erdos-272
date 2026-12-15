module

public import LeanNext.TripleInnerPair

/-! Extend the endpoint count to the smaller boards. Only the two
outer strips need a new estimate. We keep the same middle interval,
the same contact prices and the inner bound from TripleInnerStep.
A board of at least 25 points suffices for the strip estimate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyStep
open Finset WorstPoint
open TripleInnerStep (D at_pair)
open scoped Classical BigOperators
noncomputable section

variable {n d : ℕ} {F G A : Family} {W : Block} {c x y p : ℤ}

theorem index_of {x y : ℤ} (h : x ≤ y) (v : (d:ℤ) ∣ y-x) :
    ((y-x).toNat/d)*d = (y-x).toNat := by
  have dv := Int.natCast_dvd.mp v
  rw [show (y-x).natAbs = (y-x).toNat by omega] at dv
  exact Nat.div_mul_cancel dv

theorem endpoints (line : ∀ S ∈ G, Line S d) (left : Star G x) (right : Star G y)
    {R : Finset (ℕ × ℕ)}
    (into : ∀ S ∈ G, ((x-lo S).toNat/d, (hi S-y).toNat/d) ∈ R) :
    G.card ≤ R.card := by
  apply count_inj (fun S => ((x-lo S).toNat/d, (hi S-y).toNat/d)) into
  intro S hs T ht e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have l1 := lo_le (left hs)
  have l2 := lo_le (left ht)
  have r1 := le_hi (right hs)
  have r2 := le_hi (right ht)
  have s := line S hs
  have t := line T ht
  have u := index_of l1 (s.divides (lo_mem s.ne) (left hs))
  have v := index_of l2 (t.divides (lo_mem t.ne) (left ht))
  have i := index_of r1 (s.divides (right hs) (hi_mem s.ne))
  have j := index_of r2 (t.divides (right ht) (hi_mem t.ne))
  rw [a] at u
  rw [b] at i
  exact s.ext t (by omega) (by omega)

theorem short {a b m k : ℕ} (fit : a+b ≤ m) (wide : 2*k ≤ m) (ha : a ≤ k) :
    a*b+k*k ≤ k*m := by
  have h : a+k ≤ m := by omega
  have u := Nat.mul_le_mul_left a fit
  have v := Nat.mul_le_mul_right (m-(a+k)) ha
  have sa := Nat.mul_le_mul_left a h
  have sk := Nat.mul_le_mul_left k h
  rw [Nat.mul_sub,Nat.mul_sub] at v
  simp only [Nat.mul_add,Nat.mul_comm k a] at u v sa sk
  omega

private theorem strips {a b m k : ℕ} (fit : a+b ≤ m) (wide : 2*k ≤ m) :
    a*b-(a-k)*(b-k) + (m-2*k)^2/4 ≤ m^2/4 := by
  have bound : a*b-(a-k)*(b-k) + k*k ≤ k*m := by
    rcases le_total a k with h|ha
    · have := short fit wide h
      omega
    rcases le_total b k with h|hb
    · have := short (by omega : b+a ≤ m) wide h
      rw [Nat.mul_comm b a] at this
      omega
    have eq : a*b+k*k = (a-k)*(b-k)+k*(a+b) := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
      rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      ring
    have := Nat.mul_le_mul_left k fit
    have small := Nat.mul_le_mul (Nat.sub_le a k) (Nat.sub_le b k)
    omega
  have eq : m^2 + 4*(k*k) = (m-2*k)^2 + 4*(k*m) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le wide
    rw [Nat.add_sub_cancel_left]
    ring
  omega

set_option maxHeartbeats 1000000 in
private theorem outer (hn : 25 ≤ n) (steps : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) (hb : Inside n G)
    (line : ∀ S ∈ G, Line S d) (star : Star G p) (point : p ∈ board n)
    (out : ∀ S ∈ G, ¬ S ⊆ D n) :
    G.card + ((n-1)/d+2-24/d)^2/4 ≤ ((n-1)/d+2)^2/4 := by
  let a := (p-1).toNat/d+1
  let b := ((n:ℤ)-p).toNat/d+1
  let k := 12/d
  let R := range a ×ˢ range b
  let I := range (a-k) ×ˢ range (b-k)
  have sub : I ⊆ R := by
    intro q hq
    obtain ⟨l,r⟩ := mem_product.mp hq
    exact mem_product.mpr ⟨range_mono (Nat.sub_le a k) l,range_mono (Nat.sub_le b k) r⟩
  have ext : G.card ≤ (R \ I).card := by
    apply endpoints line star star
    intro S hs
    have bounds := (line S hs).bounds (hb hs)
    have lo1 := lo_le (star hs)
    have hi1 := le_hi (star hs)
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega :
        (p-lo S).toNat ≤ (p-1).toNat))
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega :
        (hi S-p).toNat ≤ ((n:ℤ)-p).toNat))
    intro hi
    simp only [I,mem_product,mem_range,a,b,k] at hi
    apply out S hs
    intro z hz
    have left := lo_le hz
    have right := le_hi hz
    have exactLeft := index_of lo1 ((line S hs).divides (lo_mem (line S hs).ne) (star hs))
    have exactRight := index_of hi1 ((line S hs).divides (star hs) (hi_mem (line S hs).ne))
    apply mem_Icc.mpr
    rcases steps with rfl|rfl|rfl|rfl <;> omega
  rw [card_sdiff_of_subset sub] at ext
  simp only [R,I,card_product,card_range] at ext
  have h := mem_board.mp point
  have fit : a+b ≤ (n-1)/d+2 := by unfold a b; rcases steps with rfl|rfl|rfl|rfl <;> omega
  have wide : 2*k ≤ (n-1)/d+2 := by unfold k; rcases steps with rfl|rfl|rfl|rfl <;> omega
  rw [show 24/d = 2*k by unfold k; rcases steps with rfl|rfl|rfl|rfl <;> decide]
  exact (Nat.add_le_add_right ext _).trans (strips fit wide)

theorem account (w : Witness F n c W) (hn : 25 ≤ n)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) {allow : ℕ}
    (local_bound : ∀ A ⊆ byStep (regular F) d, (∀ S ∈ A, S ⊆ D n) → A.card ≤ allow) :
    (longProgressions F 3 d).card + (((n-1)/d+2-24/d)^2/4 - allow - 3) ≤
      TripleEnd.stepCost (n-1) d := by
  let V := longProgressions F 3 d
  let A := V.filter fun S => S ⊆ D n
  let B := V.filter fun S => ¬ S ⊆ D n
  have totals : V.card ≤ A.card + B.card := by
    apply count_union
    intro S hs
    by_cases h : S ⊆ D n
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    exact .inr (mem_filter.mpr ⟨hs,h⟩)
  have steps : V ⊆ byStep (regular F) d := filter_subset ..
  have sub : A ⊆ byStep (regular F) d := (filter_subset ..).trans steps
  have inside (S : Block) (hs : S ∈ A) : S ⊆ D n := (mem_filter.mp hs).2
  have core := local_bound A sub inside
  have border : B.card + ((n-1)/d+2-24/d)^2/4 ≤ ((n-1)/d+2)^2/4 := by
    by_cases many : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp many,card_empty,zero_add,sq,sq]
      exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
    have sb : B ⊆ byStep (regular F) d := (filter_subset ..).trans steps
    obtain ⟨p,hp⟩ := byStep_anchor w.good Subset.rfl (many.mono sb)
    obtain ⟨S,hs⟩ := many
    have hb := w.inside.sub (sb.trans (step_sub Subset.rfl d))
    exact outer hn hd hb (fun _ h => hp.line (sb h)) (hp.star.sub sb)
      (hb hs (hp.star (sb hs))) (fun _ h => (mem_filter.mp h).2)
  have base := TripleEnd.step_price w (show 0 < d by omega)
  unfold TripleEnd.stepCost at base ⊢
  change V.card + _ ≤ _
  change V.card ≤ _ at base
  omega

theorem one (w : Witness F n c W) (hn : 52 ≤ n)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) (hx : x ∈ D n) (hy : y ∈ D n) (ne : x ≠ y)
    (fixed : ∀ S ∈ regular F, S ⊆ D n → x ∈ S ∧ y ∈ S) :
    (longProgressions F 3 d).card + TripleInnerStep.loss n (y-x).natAbs d ≤ TripleEnd.stepCost (n-1) d := by
  unfold TripleInnerStep.loss
  apply account w (by omega) hd
  intro A sub inside
  have both (S : Block) (hs : S ∈ A) :=
    fixed S (byStep_sub _ _ (sub hs)) (inside S hs)
  exact at_pair hd (fun _ hs => byStep_line (F := F) Subset.rfl (sub hs))
    inside hx hy ne (fun {_} h => (both _ h).1) (fun {_} h => (both _ h).2)

private def rate (n d : ℕ) (e : ℤ × ℤ) :=
  if d ∣ (e.2-e.1).natAbs then ((n-1)/d+2-24/d-(e.2-e.1).natAbs/d)^2/4 else 0

private def rows (A : Family) (e : ℤ × ℤ) :=
  A.filter fun S => e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

private theorem charge (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6)
    (sub : A ⊆ byStep (regular F) d) (inside : ∀ S ∈ A, S ⊆ D n) (e : ℤ × ℤ) :
    (rows A e).card ≤ rate n d e := by
  by_cases many : (rows A e).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp many,card_empty]
    exact Nat.zero_le _
  obtain ⟨S,hS⟩ := many
  obtain ⟨hs,hl,hr,ne⟩ := mem_filter.mp hS
  have incl : rows A e ⊆ A := filter_subset ..
  exact TripleInnerStep.at_pair hd
    (fun _ h => byStep_line (F := F) Subset.rfl (sub (incl h)))
    (fun T h => inside T (incl h)) (inside S hs hl) (inside S hs hr) ne
    (fun {_} h => (mem_filter.mp h).2.1) (fun {_} h => (mem_filter.mp h).2.2.1)

theorem two (w : Witness F n c W) (hn : 52 ≤ n)
    (hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) {e f : ℤ × ℤ}
    (fixed : ∀ S ∈ regular F, S ⊆ D n → TripleSteps.hits {e,f} S) :
    (longProgressions F 3 d).card + TripleInnerPair.loss n (e.2-e.1).natAbs (f.2-f.1).natAbs d ≤
      TripleEnd.stepCost (n-1) d := by
  have eq : TripleInnerPair.loss n (e.2-e.1).natAbs (f.2-f.1).natAbs d =
      ((n-1)/d+2-24/d)^2/4 - (rate n d e + rate n d f) - 3 := by
    simp only [TripleInnerPair.loss,rate,Nat.sub_sub]
  rw [eq]
  apply account w (by omega) hd
  intro A sub inside
  refine le_trans ?_ (Nat.add_le_add (charge hd sub inside e) (charge hd sub inside f))
  apply count_union
  intro S hs
  obtain ⟨p,hp,hit⟩ := fixed S (byStep_sub _ _ (sub hs)) (inside S hs)
  rw [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact .inl (mem_filter.mpr ⟨hs,hit⟩)
  exact .inr (mem_filter.mpr ⟨hs,hit⟩)

end
end Conjectures.Erdos272.Middle.TripleTinyStep
