module

public import LeanNext.FixedBridgeDoubled
public import LeanNext.SmallBridgeFans

/-!
Section lg:one, multiplicities at an individual core step. The third
and fourth occurrences use one residue and bounded exceptions. In
the deficient class the first two occurrences can use only the
common doubled residue. For odd steps, cancel the factor two.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridgeTiers
open Finset CloseRows ShortBound WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k d j : ℕ} {G F A : Family} {B V U Z : Block} {a c : ℤ}

def tier (n k d j : ℕ) :=
  if d ≤ SevenBridge.limit n k j then min n (n/d+3) else 0

def extras (n k d : ℕ) := tier n k d 2 + tier n k d 3 + 44

def second (n k d v : ℕ) := if d ≤ SevenBridge.limit n k 1 then v else 0

def stepCost (n k d v : ℕ) := v + second n k d v + extras n k d

def width (n d : ℕ) := if d%2 = 1 then n/d+1 else min n ((2*n)/d+1)

def lowCost (n k d : ℕ) := stepCost n k d (width n d)

def total (n k : ℕ) := ADFinal.total (fun d => stepCost n k d n) (n/(k-2))

def reduced (n k : ℕ) := ADFinal.total (lowCost n k) (n/(k-2))

theorem charge_le (n k d j : ℕ) (A : Family) :
    SmallBridgeFans.charge n k d j A ≤ tier n k d j := by
  rw [SmallBridgeFans.charge,tier,SevenBridge.marks]
  split
  · have room : (Holes.allowed n A ((k-5+j*(k-3))*d)).card ≤ n :=
      (card_filter_le ..).trans_eq (card_board n)
    exact min_le_min room (Nat.add_le_add_right (Nat.div_le_div_right room) _)
  simp

theorem counted (w : Witness F n c B) (top : B.card ≤ 21) (sub : G ⊆ F)
    (l : Data n k A G a) (lo : 6 ≤ k) (hd : 0 < d)
    (first : ∀ S ∈ atStep G 1 d, fringe S ⊆ V)
    (again : ∀ x r, 2 ≤ (fans (column (atStep G 1 d) d r) x).card → x ∈ U) :
    (atStep G 1 d).card ≤ V.card + U.card + extras n k d := by
  have batch := l.make (by omega : 3*1+2 ≤ k) hd
  have cap := SevenBridge.avoider_fan w ((filter_subset ..).trans ((filter_subset ..).trans sub)) batch
  have cost := SmallBridgeFans.step_generic l lo hd cap first again
  have left := charge_le n k d 2 A
  have right := charge_le n k d 3 A
  unfold extras
  omega

theorem one_step {v : ℕ} (w : Witness F n c B) (top : B.card ≤ 21) (sub : G ⊆ F)
    (l : Data n k A G a) (lo : 6 ≤ k) (hd : 0 < d)
    (first : ∀ S ∈ atStep G 1 d, fringe S ⊆ V) (size : V.card ≤ v) :
    (atStep G 1 d).card ≤ stepCost n k d v := by
  let U := if d ≤ SevenBridge.limit n k 1 then V else ∅
  have cap : U.card ≤ second n k d v := by
    unfold U second
    split
    · exact size
    exact le_rfl
  have again (x r : ℤ) (many : 2 ≤ (fans (column (atStep G 1 d) d r) x).card) :
      x ∈ U := by
    have h := l.make (by omega : 3*1+2 ≤ k) hd
    have part : atStep G 1 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
    have mark := SmallBridgeFans.repeat_mark (j := 1) l h part lo r many
    rw [SevenBridge.marks] at mark
    unfold U
    split
    next yes =>
      obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (fans (column (atStep G 1 d) d r) x).card by omega)
      obtain ⟨inCol,label⟩ := mem_filter.mp hs
      exact first S (column_sub _ _ _ inCol) label
    next no => rw [ite_eq_right no] at mark; exact (notMem_empty x mark).elim
  exact (counted w top sub l lo hd first again).trans
    (Nat.add_le_add_right (Nat.add_le_add size cap) _)

private theorem cancel (odd : d%2 = 1) {z : ℤ} (dv : (d : ℤ) ∣ 2*z) :
    (d : ℤ) ∣ z := by
  have eq : (d:ℤ) = 1 + 2*((d/2 : ℕ):ℤ) := by omega
  have val : z = (d:ℤ)*z-(2*z)*((d/2 : ℕ):ℤ) := by
    conv => rhs; lhs; lhs; rw [eq]
    ring
  conv => rhs; rw [val]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left dv _)

theorem cheap_set (h : Batch n k 1 d Z G) (low : ∀ X ∈ G, FixedBridgeDoubled.cheap k X) :
    ∃ V : Block, V.card ≤ width n d ∧ ∀ X ∈ G, fringe X ⊆ V := by
  by_cases ne : G.Nonempty
  case neg =>
    exact ⟨∅,Nat.zero_le _,fun X hx => (ne ⟨X,hx⟩).elim⟩
  obtain ⟨S,hs⟩ := ne
  obtain ⟨z,hz⟩ := h.ne hs
  have label (X : Block) (hx : X ∈ G) (x : ℤ) (tx : x ∈ fringe X) :
      x ∈ board n ∧ (d : ℤ) ∣ 2*x-2*z := by
    obtain ⟨y,ys,yx⟩ := h.good.hits hs hx (h.ne hs)
    have xx := (mem_sdiff.mp tx).1
    exact ⟨h.inside hx xx,CloseRows.across
      (FixedBridgeDoubled.aligned h hs (low S hs) hz ys)
      (FixedBridgeDoubled.aligned h hx (low X hx) yx xx)⟩
  have bound (m : ℕ) (x : ℤ) : (stripe m d x).card ≤ m/d+1 := by
    have cost := stripe_bound m h.step_pos x
    have one : (stripe m d x).card-1 ≤ m/d := by
      apply (Nat.le_div_iff_mul_le h.step_pos).mpr
      rw [Nat.sub_mul,one_mul]
      omega
    omega
  rw [width]
  split
  next odd =>
    refine ⟨stripe n d z,bound n z,?_⟩
    intro X hx x tx
    obtain ⟨mem,dv⟩ := label X hx x tx
    apply mem_stripe.mpr
    exact ⟨mem,cancel odd (by rw [mul_sub]; exact dv)⟩
  let V := (board n).filter fun x => (d : ℤ) ∣ 2*x-2*z
  refine ⟨V,le_min ((card_filter_le ..).trans_eq (card_board n)) ?_,
    fun X hx _ tx => mem_filter.mpr (label X hx _ tx)⟩
  apply le_trans _ (bound (2*n) (2*z))
  apply card_le_card_of_injOn (fun x : ℤ => 2*x)
  · intro x hx
    obtain ⟨mem,dv⟩ := mem_filter.mp hx
    have := mem_board.mp mem
    change 2*x ∈ stripe (2*n) d (2*z)
    exact mem_stripe.mpr ⟨mem_board.mpr ⟨by omega,by omega⟩,dv⟩
  intro x _ y _ eq
  change 2*x = 2*y at eq
  omega

theorem sum_steps (p : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, p (i+1)) = ADFinal.total p m := by
  induction m with
  | zero => simp [ADFinal.total]
  | succ m ih => rw [sum_range_succ,ih,ADFinal.total]

theorem data (w : Witness F n c B) (sub : G ⊆ F) (cr : ∀ X ∈ G, ¬ AP X)
    (sz : ∀ X ∈ G, k ≤ X.card) : ∃ p, Data n k (ordinary F) G p := by
  obtain ⟨p,main⟩ := w.data
  have os : ordinary F ⊆ F := step_sub (A:=regular F) Subset.rfl 1
  have both := union_subset sub os
  exact ⟨p,main.atlas,w.inside.sub both,w.good.sub both,fun X => cr X,fun X => sz X⟩

theorem family (w : Witness F n c B) (top : B.card ≤ 21) (lo : 6 ≤ k) (sub : G ⊆ F)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, k ≤ X.card) :
    (near G 1).card ≤ total n k := by
  obtain ⟨p,l⟩ := data w sub cr sz
  have cover := l.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  rw [total,← sum_steps]
  refine cover.trans (sum_le_sum ?_)
  intro i _
  refine one_step w top sub l lo (Nat.succ_pos i) ?_ (card_board n).le
  intro S hs x hx
  have part : atStep G 1 (i+1) ⊆ G := (filter_subset ..).trans (filter_subset ..)
  exact w.inside (sub (part hs)) (mem_sdiff.mp hx).1

theorem thin (w : Witness F n c B) (top : B.card ≤ 21) (lo : 6 ≤ k) (sub : G ⊆ F)
    (cr : ∀ X ∈ G, ¬ AP X) (sz : ∀ X ∈ G, k ≤ X.card) :
    (near (G.filter (FixedBridgeDoubled.cheap k)) 1).card ≤ reduced n k := by
  let U := G.filter (FixedBridgeDoubled.cheap k)
  have inc : U ⊆ G := filter_subset ..
  obtain ⟨p,l⟩ := data w (inc.trans sub) (fun X hx => cr X (inc hx)) (fun X hx => sz X (inc hx))
  have cover := l.range_cover (by omega : 3*1+2 ≤ k)
  rw [show k-1-1 = k-2 by omega] at cover
  rw [reduced,← sum_steps]
  refine cover.trans (sum_le_sum ?_)
  intro i _
  have part : atStep U 1 (i+1) ⊆ U := (filter_subset ..).trans (filter_subset ..)
  have h := l.make (by omega : 3*1+2 ≤ k) (Nat.succ_pos i)
  obtain ⟨V,size,first⟩ := cheap_set h (fun _ hx => (mem_filter.mp (part hx)).2)
  exact one_step w top (inc.trans sub) l lo (Nat.succ_pos i) first size

end
end Conjectures.Erdos272.Middle.FixedBridgeTiers
