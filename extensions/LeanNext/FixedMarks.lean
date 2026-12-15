module

public import LeanNext.StarLow

/-! A blocked interval covers two marks separated by at least g.
Delete the gap of g/d grid intervals, retaining the two outside
lengths. On each diagonal of their rectangle we count from both ends,
which gives the interval capacity on the shortened grid. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedMarks
open Finset ReserveGrid StarLeaves WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n m g d : ℕ} {c x y p : ℤ} {B : Finset ℕ}

def markedBill (n m g d : ℕ) :=
  WorstPoint.capacity (max 1 (m - g/d)) ((n-1)/d - g/d) / 4

def amount (n m g : ℕ) (B : Finset ℕ) :=
  ∑ d ∈ Icc 1 (PairBlockers.limit n m), if Blocked B d ∧ d ∣ g then markedBill n m g d else 0

private theorem recover (v : ℤ) (hv : 0 ≤ v) (h : (d:ℤ) ∣ v) :
    (d:ℤ) * ((v.toNat/d : ℕ) : ℤ) = v := by
  have dv : d ∣ v.toNat := Int.natCast_dvd_natCast.mp (by
    rw [Int.toNat_of_nonneg hv]
    exact h)
  rw [mul_comm,← Nat.cast_mul,Nat.div_mul_cancel dv,Int.toNat_of_nonneg hv]

private theorem rectangle {S : Pool} {a b : Pair → ℕ} {L R w k : ℕ}
    (hw : L+R ≤ w) (hk : 1 ≤ k)
    (bounds : ∀ e ∈ S, a e ≤ L ∧ b e ≤ R ∧ k-1 ≤ a e + b e)
    (unique : ∀ e ∈ S, ∀ v ∈ S, a e = a v → b e = b v → e = v) :
    S.card ≤ WorstPoint.capacity k w / 4 := by
  let D (i : ℕ) := S.filter fun e => a e+b e=i
  have cover : S.card ≤ ∑ i ∈ Icc (k-1) w, (D i).card := by
    apply count_cover
    intro e he
    obtain ⟨ha,hb,hk⟩ := bounds e he
    exact ⟨a e+b e,mem_Icc.mpr ⟨hk,by omega⟩,mem_filter.mpr ⟨he,rfl⟩⟩
  have line (i : ℕ) (_ : i ∈ Icc (k-1) w) : (D i).card ≤ spanCount w i := by
    have left : (D i).card ≤ (range (i+1)).card := by
      apply count_inj a
      · intro e he
        have := (mem_filter.mp he).2
        exact mem_range.mpr (by omega)
      intro e he v hv h
      obtain ⟨he,ee⟩ := mem_filter.mp he
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      exact unique e he v hv h (by omega)
    have right : (D i).card ≤ (range (w+1-i)).card := by
      apply count_inj (fun e => L-a e)
      · intro e he
        obtain ⟨he,ee⟩ := mem_filter.mp he
        obtain ⟨ha,hb,_⟩ := bounds e he
        exact mem_range.mpr (by omega)
      intro e he v hv h
      obtain ⟨he,ee⟩ := mem_filter.mp he
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      have he' := (bounds e he).1
      have hv' := (bounds v hv).1
      exact unique e he v hv (by omega) (by omega)
    rw [card_range] at left right
    exact le_min left right
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left 4 (cover.trans (sum_le_sum line))).trans (interval_count hk w)

theorem boxes_bound (h : StarSaturated.Canonical n m g c x y)
    (hd : 0 < d) (dg : d ∣ g) :
    (boxes n m g d x y p).card ≤ markedBill n m g d := by
  have first := h.first
  have last := h.last
  have span := h.span
  have count := h.pairs
  have size := h.high
  have gap : x+(g:ℤ) ≤ y := by
    have := mul_le_mul_of_nonneg_right
      (show (1:ℤ) ≤ (StarSaturated.lengthOn g x y : ℤ)-1 by omega) (Int.natCast_nonneg g)
    omega
  let L := (x-1).toNat/d
  let R := ((n:ℤ)-x-g).toNat/d
  let a (e : Pair) := (x-e.1).toNat/d
  let b (e : Pair) := (e.2-x-g).toNat/d
  have fit : L+R+g/d ≤ (n-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_add,Nat.mul_comm d (g/d),Nat.div_mul_cancel dg]
    have hL : d*L ≤ (x-1).toNat := Nat.mul_div_le _ _
    have hR : d*R ≤ ((n:ℤ)-x-g).toNat := Nat.mul_div_le _ _
    omega
  have grid (e : Pair) (he : e ∈ boxes n m g d x y p) :
      a e ≤ L ∧ b e ≤ R ∧ (d:ℤ)*(a e : ℤ) = x-e.1 ∧
      (d:ℤ)*(b e : ℤ) = e.2-x-g ∧ ((m:ℤ)-1)*d ≤ e.2-e.1 := by
    obtain ⟨hb,_,left,_,right,ha,hb',len⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    have := (mem_board.mp h1).1
    have := (mem_board.mp h2).2
    refine ⟨Nat.div_le_div_right (by omega : (x-e.1).toNat ≤ (x-1).toNat),
      Nat.div_le_div_right (by omega : (e.2-x-g).toNat ≤ ((n:ℤ)-x-g).toNat),
      recover _ (by omega) ha, recover _ (by omega) ?_, len⟩
    exact dvd_sub hb' (Int.natCast_dvd_natCast.mpr dg)
  refine rectangle (a := a) (b := b) (L := L) (R := R)
    (w := (n-1)/d-g/d) (k := max 1 (m-g/d)) (by omega) (le_max_left ..) ?_ ?_
  · intro e he
    obtain ⟨ha,hb,la,lb,len⟩ := grid e he
    refine ⟨ha,hb,?_⟩
    have lg : (d:ℤ)*((g/d : ℕ):ℤ) = g := by rw [mul_comm,← Nat.cast_mul,Nat.div_mul_cancel dg]
    have enough : m-1 ≤ a e+b e+g/d := by
      apply Int.ofNat_le.mp
      apply le_of_mul_le_mul_left _ (by omega : 0 < (d:ℤ))
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_comm _ ((m:ℤ)-1), Nat.cast_add,
        Nat.cast_add, mul_add, mul_add, la, lb, lg]
      exact len.trans (by omega)
    omega
  intro e he v hv ha hb
  obtain ⟨_,_,ea,eb,_⟩ := grid e he
  obtain ⟨_,_,va,vb,_⟩ := grid v hv
  rw [ha,va] at ea
  rw [hb,vb] at eb
  exact Prod.ext (by omega) (by omega)

theorem marked_bound (h : StarSaturated.Canonical n m g c x y)
    (B : Finset ℕ) (p : ℤ) :
    markedCost n m g x y p B ≤ amount n m g B := by
  let D := (Icc 1 n).filter (Blocked B)
  have sub : D.filter (fun d => d ∣ g ∧ d ≤ PairBlockers.limit n m) ⊆
      (Icc 1 (PairBlockers.limit n m)).filter (fun d => Blocked B d ∧ d ∣ g) := by
    intro d hd
    obtain ⟨hd,dg,hh⟩ := mem_filter.mp hd
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hh⟩,hb,dg⟩
  unfold amount
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_filter]
  unfold markedCost
  apply sum_le_sum
  intro d hd
  have pd := (mem_Icc.mp (mem_filter.mp hd).1).1
  split
  next hyes => exact boxes_bound h pd hyes.1
  next hno =>
    by_cases ne : (boxes n m g d x y p).Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    obtain ⟨e,he⟩ := ne
    obtain ⟨hb,dg,_,_,_,_,_,len⟩ := mem_filter.mp he
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    have := (mem_board.mp h1).1
    have := (mem_board.mp h2).2
    have := h.high
    exfalso
    apply hno
    refine ⟨dg,(Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr ?_⟩
    rw [Nat.mul_comm]
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    omega

end
end Conjectures.Erdos272.Middle.FixedMarks
