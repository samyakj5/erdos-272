module

public import LeanNext.StarRangeLow

/-!
paper/tex/pairs.tex, (eq:pairs-budget) and Proposition pairs-pre.
Use the entire marked progression, of length A, in the fixed charge.
After contracting its endpoints to one point, a step d dividing g
has lost g*(A−1)/d grid intervals. Count extensions on each diagonal.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExactSpan
open Finset ReserveGrid WorstPoint StarLeaves
open scoped Classical BigOperators
noncomputable section

variable {n m g A d : ℕ} {c x y z : ℤ} {L : List ℕ}

/-- The minimum remaining length includes the shared contracted point. -/
def bill (n m g A d : ℕ) : ℕ :=
  let H := g*(A-1)/d
  capacity (max 1 (m-H)) ((n-1)/d-H) / 4

def amount (n m g A : ℕ) (L : List ℕ) : ℕ :=
  StarRangeLow.total (fun d =>
    if d ∣ g ∧ L.any (fun i => decide (i ∣ d)) = true then bill n m g A d else 0) n

private theorem recover (hd : 0 ≤ z) (div : (d:ℤ) ∣ z) :
    (d:ℤ) * ((z.toNat/d : ℕ) : ℤ) = z := by
  have dvd : d ∣ z.toNat := Int.natCast_dvd_natCast.mp (by
    rw [Int.toNat_of_nonneg hd]
    exact div)
  rw [mul_comm,← Nat.cast_mul,Nat.div_mul_cancel dvd,Int.toNat_of_nonneg hd]

/-- Symmetric counting along a diagonal. Its two bounds come from
the total length used and the total unused room, respectively. -/
private theorem contraction {S : Pool} {a b : Pair → ℕ} {l r k w : ℕ}
    (fit : l+r ≤ w) (pos : 1 ≤ k)
    (size : ∀ e ∈ S, a e ≤ l ∧ b e ≤ r ∧ k-1 ≤ a e + b e)
    (inj : ∀ e ∈ S, ∀ f ∈ S, a e = a f → b e = b f → e = f) :
    S.card ≤ capacity k w / 4 := by
  let T (i : ℕ) := S.filter fun e => a e + b e = i
  have cover : S.card ≤ ∑ i ∈ Icc (k-1) w, (T i).card := by
    apply count_cover
    intro e he
    obtain ⟨ha,hb,hk⟩ := size e he
    exact ⟨a e+b e,mem_Icc.mpr ⟨hk,by omega⟩,mem_filter.mpr ⟨he,rfl⟩⟩
  have line (i : ℕ) (_ : i ∈ Icc (k-1) w) : (T i).card ≤ spanCount w i := by
    have used : (T i).card ≤ (range (i+1)).card := by
      apply count_inj a
      · intro e he
        have := (mem_filter.mp he).2
        exact mem_range.mpr (by omega)
      intro e he f hf h
      obtain ⟨he,ee⟩ := mem_filter.mp he
      obtain ⟨hf,ef⟩ := mem_filter.mp hf
      exact inj e he f hf h (by omega)
    have free : (T i).card ≤ (range (w+1-i)).card := by
      apply count_inj (fun e => l-a e)
      · intro e he
        obtain ⟨he,ee⟩ := mem_filter.mp he
        obtain ⟨ha,hb,_⟩ := size e he
        exact mem_range.mpr (by omega)
      intro e he f hf h
      obtain ⟨he,ee⟩ := mem_filter.mp he
      obtain ⟨hf,ef⟩ := mem_filter.mp hf
      have hu := (size e he).1
      have hv := (size f hf).1
      exact inj e he f hf (by omega) (by omega)
    rw [card_range] at used free
    exact le_min used free
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left 4 (cover.trans (sum_le_sum line))).trans (interval_count pos w)

set_option maxHeartbeats 800000 in
theorem boxes_bound (h : StarSaturated.Canonical n m g c x y)
    (len : StarSaturated.lengthOn g x y = A) (hd : 0 < d) (dg : d ∣ g) :
    (boxes n m g d x y z).card ≤ bill n m g A d := by
  have first := h.first
  have last := h.last
  have order := h.order
  have high := h.high
  have width := StarSaturated.width h
  rw [len] at width
  have span : ((g*(A-1) : ℕ) : ℤ) = y-x := by omega
  have div : d ∣ g*(A-1) := dvd_mul_of_dvd_left dg _
  have div' : (d:ℤ) ∣ y-x := by
    rw [← span]
    exact Int.natCast_dvd_natCast.mpr div
  let H := g*(A-1)/d
  let l := (x-1).toNat/d
  let r := ((n:ℤ)-y).toNat/d
  let a (e : Pair) := (x-e.1).toNat/d
  let b (e : Pair) := (e.2-y).toNat/d
  have fit : l+r+H ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have hl : l*d ≤ (x-1).toNat := Nat.div_mul_le_self _ _
    have hr : r*d ≤ ((n:ℤ)-y).toNat := Nat.div_mul_le_self _ _
    have hH : H*d = g*(A-1) := Nat.div_mul_cancel div
    rw [Nat.add_mul,Nat.add_mul,hH]
    omega
  have grid (e : Pair) (he : e ∈ boxes n m g d x y z) :
      a e ≤ l ∧ b e ≤ r ∧ (d:ℤ)*(a e : ℤ) = x-e.1 ∧
      (d:ℤ)*(b e : ℤ) = e.2-y ∧ ((m:ℤ)-1)*d ≤ e.2-e.1 := by
    obtain ⟨hb,_,left,_,right,ha,hb',size⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    have := (mem_board.mp h1).1
    have := (mem_board.mp h2).2
    refine ⟨Nat.div_le_div_right (by omega : (x-e.1).toNat ≤ (x-1).toNat),
      Nat.div_le_div_right (by omega : (e.2-y).toNat ≤ ((n:ℤ)-y).toNat),
      recover (by omega) ha,recover (by omega) ?_,size⟩
    rw [show e.2-y = (e.2-x)-(y-x) by omega]
    exact dvd_sub hb' div'
  refine contraction (a := a) (b := b) (l := l) (r := r)
    (w := (n-1)/d-H) (k := max 1 (m-H)) (by omega) (le_max_left ..) ?_ ?_
  · intro e he
    obtain ⟨ha,hb,la,lb,size⟩ := grid e he
    refine ⟨ha,hb,?_⟩
    have scaled : (d:ℤ)*(H:ℤ) = y-x := by
      rw [mul_comm,← Nat.cast_mul,show H*d = g*(A-1) from Nat.div_mul_cancel div,span]
    have enough : m-1 ≤ a e+b e+H := by
      apply Int.ofNat_le.mp
      apply le_of_mul_le_mul_left _ (by omega : 0 < (d:ℤ))
      rw [Nat.cast_sub (by omega),Nat.cast_one,mul_comm _ ((m:ℤ)-1),Nat.cast_add,
        Nat.cast_add,mul_add,mul_add,la,lb,scaled]
      exact size.trans (by omega)
    omega
  intro e he f hf ha hb
  obtain ⟨_,_,ea,eb,_⟩ := grid e he
  obtain ⟨_,_,fa,fb,_⟩ := grid f hf
  rw [ha,fa] at ea
  rw [hb,fb] at eb
  exact Prod.ext (by omega) (by omega)

theorem marked_bound (h : StarSaturated.Canonical n m g c x y)
    (len : StarSaturated.lengthOn g x y = A) (L : List ℕ) (z : ℤ) :
    markedCost n m g x y z L.toFinset ≤ amount n m g A L := by
  unfold markedCost amount
  rw [StarRangeLow.total_eq,sum_filter]
  apply sum_le_sum
  intro d hd
  by_cases blocked : Blocked L.toFinset d
  case neg =>
    rw [ite_eq_right blocked]
    exact Nat.zero_le _
  rw [ite_eq_left blocked]
  obtain ⟨i,hi,dv⟩ := blocked
  have listed : L.any (fun j => decide (j ∣ d)) = true :=
    List.any_eq_true.mpr ⟨i,List.mem_toFinset.mp hi,decide_eq_true dv⟩
  by_cases dg : d ∣ g
  · rw [ite_eq_left (show d ∣ g ∧ L.any (fun j => decide (j ∣ d)) = true from ⟨dg,listed⟩)]
    exact boxes_bound h len (mem_Icc.mp hd).1 dg
  have empty : boxes n m g d x y z = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨e,he⟩
    exact dg (mem_filter.mp he).2.1
  rw [empty,card_empty]
  exact Nat.zero_le _

end
end Conjectures.Erdos272.Middle.StarExactSpan
