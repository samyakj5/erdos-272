module

public import Conjectures.Erdos272.ReduceRegular24Short

/-! Count short progressions through two prescribed points. For gap g
and index separation r the step must be g/r. Bound the possible first
indices both by the separation and by the space left on the board.
The version with step at least four lets the three funded grids take
all their rows before charging the remaining short progressions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ShortPairSixteen
open Finset WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {S W Y : Block} {c x y : ℤ} {n d g k r s t : ℕ}

private def indices (x : ℤ) (d r t : ℕ) :=
  Ico (t-1-(299-x).toNat/d) (min (t-r) ((x-1).toNat/d+1))

private theorem room (h : 1 ≤ x ∧ x ≤ 299) (hd : 0 < d) (r t : ℕ) :
    (indices x d r t).card ≤ min (t-r) (298/d+2-t) := by
  have span : (x-1).toNat/d + (299-x).toNat/d ≤ 298/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self (x-1).toNat d
    have := Nat.div_mul_le_self (299-x).toNat d
    omega
  rw [indices,Nat.card_Ico]
  omega

private theorem index (hb : S ⊆ board n) (hu : n ≤ 299) (line : Line S d)
    (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) (gap : (y-x).natAbs = r*d)
    (size : S.card = t) : ∃ i ∈ indices x d r t, lo S + (i:ℤ)*d = x := by
  obtain ⟨m,endpt,eq⟩ := line.exact
  have count : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  rw [eq,mem_seqAP] at hx hy
  obtain ⟨i,ih,xi⟩ := hx
  obtain ⟨j,hj,yj⟩ := hy
  have mul : (r:ℤ)*d = y-x := by
    rw [← Nat.cast_mul,← gap]
    omega
  have ij : (i:ℤ)+r = j := by
    have pos := line.pos
    apply mul_right_cancel₀ (show (d:ℤ) ≠ 0 by omega)
    rw [add_mul,mul]
    omega
  have bounds := line.bounds hb
  have left : i ≤ (x-1).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑(i*d : ℕ) : ℤ) = x-lo S := by rw [Nat.cast_mul]; omega
    omega
  have right : m-i ≤ (299-x).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑((m-i)*d : ℕ) : ℤ) = hi S-x := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ m),sub_mul]
      omega
    omega
  exact ⟨i,mem_Ico.mpr (by omega),xi⟩

private theorem fixed (hb : Inside n G) (hu : n ≤ 299) (line : ∀ S ∈ G, Line S d)
    (left : Star G x) (right : Star G y) (lt : x < y) (gap : (y-x).natAbs = r*d)
    (size : ∀ S ∈ G, S.card = t) :
    G.card ≤ min (t-r) (298/d+2-t) := by
  by_cases he : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨U,hU⟩ := he
  have point := mem_board.mp (hb hU (left hU))
  refine le_trans ?_ (room (x := x) (by omega) (line U hU).pos r t)
  apply count_cert (fun S (i : ℕ) => lo S + (i:ℤ)*d = x)
  · exact fun S hs => index (hb hs) hu (line S hs) (left hs) (right hs) lt gap (size S hs)
  intro S hs T ht i _ a b
  have loeq : lo S = lo T := by omega
  have same := (size S hs).trans (size T ht).symm
  have width := (line S hs).width
  rw [same,loeq] at width
  exact (line S hs).ext (line T ht) loeq (by have := (line T ht).width; omega)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f (i+1)

theorem total_eq (f : ℕ → ℕ) (t : ℕ) : total f t = ∑ j ∈ Icc 1 t, f j := by
  induction t with
  | zero => simp [total]
  | succ t ih => rw [total,ih,sum_Icc_succ_top (by omega)]

def sizeCost (w r j : ℕ) := min (j+2-r) (w+2-(j+2))

def charge (k s g r : ℕ) :=
  if r ∣ g ∧ s ≤ g/r then total (sizeCost (298/(g/r)) r) (k-3) else 0

def price (k s g : ℕ) := total (charge k s g) (k-2)

private theorem group (hb : Inside n G) (hu : n ≤ 299)
    (reg : ∀ S ∈ G, AP S ∧ 3 ≤ S.card ∧ S.card < k ∧ s ≤ step S)
    (left : Star G x) (right : Star G y) (lt : x < y) (hr : 0 < r)
    (same : ∀ S ∈ G, (y-x).natAbs = r*step S) :
    G.card ≤ charge k s (y-x).natAbs r := by
  by_cases he : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨U,hU⟩ := he
  let d := (y-x).natAbs/r
  have div : r ∣ (y-x).natAbs := ⟨step U,same U hU⟩
  have step_eq (S : Block) (hs : S ∈ G) : d = step S := by
    unfold d
    rw [same S hs,Nat.mul_div_cancel_left _ hr]
  have enough : s ≤ d := (reg U hU).2.2.2.trans_eq (step_eq U hU).symm
  have gap : (y-x).natAbs = r*d := by rw [step_eq U hU]; exact same U hU
  have line (S : Block) (hs : S ∈ G) : Line S d := by
    rw [step_eq S hs]
    exact (reg S hs).1.line
  let rows (j : ℕ) := G.filter fun S => S.card = j+2
  rw [charge,ite_eq_left (And.intro div enough),total_eq]
  refine le_trans (count_cover (B := Icc 1 (k-3)) rows ?_) (sum_le_sum ?_)
  · intro S hs
    have := reg S hs
    exact ⟨S.card-2,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,by omega⟩⟩
  intro j _
  have sub : rows j ⊆ G := filter_subset ..
  exact fixed (hb.sub sub) hu (fun S h => line S (sub h)) (left.sub sub) (right.sub sub)
    lt gap (fun _ h => (mem_filter.mp h).2)

theorem ordered (hb : Inside n G) (hu : n ≤ 299)
    (reg : ∀ S ∈ G, AP S ∧ 3 ≤ S.card ∧ S.card < k ∧ s ≤ step S)
    (left : Star G x) (right : Star G y) (lt : x < y) :
    G.card ≤ price k s (y-x).natAbs := by
  let rows (r : ℕ) := G.filter fun S => (y-x).natAbs = r*step S
  rw [price,total_eq]
  refine le_trans (count_cover (B := Icc 1 (k-2)) rows ?_) (sum_le_sum ?_)
  · intro S hs
    have info := reg S hs
    have line := info.1.line
    have div := Int.natCast_dvd.mp (line.divides (left hs) (right hs))
    let r := (y-x).natAbs / step S
    have gap : r*step S = (y-x).natAbs := Nat.div_mul_cancel div
    have pos : 0 < r := by
      by_contra! h
      rw [show r = 0 from le_antisymm h (Nat.zero_le _),zero_mul] at gap
      omega
    have top : r ≤ S.card-1 := by
      apply Nat.le_of_mul_le_mul_right _ line.pos
      have width := line.width_ge (left hs) (right hs)
      have cast : (↑((S.card-1)*step S : ℕ) : ℤ) = ((S.card:ℤ)-1)*step S := by
        rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one]
      omega
    exact ⟨r,mem_Icc.mpr (by omega),mem_filter.mpr ⟨hs,gap.symm⟩⟩
  intro r hr
  have sub : rows r ⊆ G := filter_subset ..
  exact group (hb.sub sub) hu (fun S h => reg S (sub h)) (left.sub sub) (right.sub sub) lt
    (mem_Icc.mp hr).1 (fun _ h => (mem_filter.mp h).2)

theorem checked (w : Witness F n c W) (second : Second F c x Y)
    (hk : k ≤ Y.card) (hu : n ≤ 299) (sub : G ⊆ smallProgressions F k)
    (low : ∀ S ∈ G, s ≤ step S) {a : ℕ}
    (check : ∀ i ∈ range 298, price k s (i+1) ≤ a) : G.card ≤ a := by
  have regulars : G ⊆ regular F := sub.trans (filter_subset ..)
  have base := regulars.trans (regular_sub F)
  have reg (S : Block) (hs : S ∈ G) :
      AP S ∧ 3 ≤ S.card ∧ S.card < k ∧ s ≤ step S :=
    ⟨(mem_regular.mp (regulars hs)).2.1,(mem_regular.mp (regulars hs)).2.2,
      (mem_filter.mp (sub hs)).2,low S hs⟩
  obtain ⟨U,hU,hx,small⟩ := w.others x
  have top := second.lower U (mem_avoids.mpr ⟨hU,hx⟩)
  have hc : Star G c := by
    intro S hs
    by_contra miss
    have := w.lower S (mem_avoids.mpr ⟨base hs,miss⟩)
    have := reg S hs
    omega
  have hx : Star G x := by
    intro S hs
    by_contra miss
    have := second.lower S (mem_avoids.mpr ⟨base hs,miss⟩)
    have := reg S hs
    omega
  by_cases he : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨S,hs⟩ := he
  have left := mem_board.mp (w.inside (base hs) (hc hs))
  have right := mem_board.mp (w.inside (base hs) (hx hs))
  have pay := check ((x-c).natAbs-1) (mem_range.mpr (by omega))
  have ne := second.diff
  rw [Nat.sub_add_cancel (show 1 ≤ (x-c).natAbs by omega)] at pay
  rcases lt_or_gt_of_ne ne with h|h
  · exact (ordered (w.inside.sub base) hu reg hc hx h).trans pay
  rw [show (x-c).natAbs = (c-x).natAbs by omega] at pay
  exact (ordered (w.inside.sub base) hu reg hx hc h).trans pay

section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem all16 : ∀ i ∈ range 298, price 16 1 (i+1) ≤ 386 := by decide +kernel
theorem high16 : ∀ i ∈ range 298, price 16 4 (i+1) ≤ 319 := by decide +kernel
theorem high15 : ∀ i ∈ range 298, price 15 4 (i+1) ≤ 276 := by decide +kernel

end

theorem bound (w : Witness F n c W) (r : Second F c x Y) (hk : 16 ≤ Y.card)
    (hu : n ≤ 299) : (smallProgressions F 16).card ≤ 386 :=
  checked w r hk hu Subset.rfl
    (fun _ h => (mem_regular.mp (mem_filter.mp h).1).2.1.line.pos) all16

theorem rest (w : Witness F n c W) (r : Second F c x Y) (hk : 16 ≤ Y.card)
    (hu : n ≤ 299) :
    ((smallProgressions F 16).filter fun S => 4 ≤ step S).card ≤ 319 :=
  checked w r hk hu (filter_subset ..) (fun _ h => (mem_filter.mp h).2) high16

theorem rest15 (w : Witness F n c W) (r : Second F c x Y) (hk : 15 ≤ Y.card)
    (hu : n ≤ 299) :
    ((smallProgressions F 15).filter fun S => 4 ≤ step S).card ≤ 276 :=
  checked w r hk hu (filter_subset ..) (fun _ h => (mem_filter.mp h).2) high15

end
end Conjectures.Erdos272.Middle.ShortPairSixteen
