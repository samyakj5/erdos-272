module

public import LeanNext.ADPin
public import LeanNext.ADSeries

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular and
Lemma lem:pairs-graph. For the direct estimates it suffices to exhibit
aligned avoiding members at the two given steps. Neither step has to
belong to the initial six. Both bounds below use the same index count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADExtended
open Finset WorstPoint ReserveGrid
open ADSeries (Occupied)
open ADMultiDirect (reach)
open ADPin (part)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {S W Y : Block} {n t k d i a b : ℕ} {c u : ℤ}

theorem meeting (w : Witness F n c W) (hr : Right F c)
    (act : Occupied F c i) (hs : S ∈ F) :
    ∃ x ∈ S, c < x ∧ (i:ℤ) ∣ x-c := by
  obtain ⟨D,hd⟩ := card_pos.mp (show 0 < (visitors F c i).card from act.2)
  obtain ⟨row,miss⟩ := mem_avoids.mp hd
  have on := act.1 D row
  obtain ⟨reg,step_eq⟩ := mem_byStep.mp row
  have line := byStep_line (F := F) Subset.rfl row
  have first := hr D reg (by rw [step_eq]; exact on) miss
  obtain ⟨x,hit,hx⟩ := w.good.hits hs (regular_sub _ reg) (w.good.ne w.many hs)
  exact ⟨x,hit,first.trans_le (lo_le hx),on.divides line hx⟩

theorem index (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (hs : S ∈ F) (line : Line S d) (size : S.card = t) (hc : c ∈ S) :
    ∃ i ∈ ADWidth.indices c n d t a b, lo S + (i:ℤ)*d = c := by
  obtain ⟨m,endpt,eq⟩ := line.exact
  have count : S.card = m+1 := by conv => lhs; rw [eq,seqAP_card _ line.pos]
  rw [eq,mem_seqAP] at hc
  obtain ⟨j,hindex,cj⟩ := hc
  have offset (g : ℕ) (hg : Occupied F c g) : j + Nat.lcm g d / d < t := by
    obtain ⟨x,hx,far,mult⟩ := meeting w hr hg hs
    rw [eq,mem_seqAP] at hx
    obtain ⟨l,hl,xl⟩ := hx
    have hd : (0:ℤ) < d := by exact_mod_cast line.pos
    have jl : (j:ℤ) < l := (mul_lt_mul_iff_left₀ hd).mp (by omega)
    have hcast : (↑((l-j)*d : ℕ) : ℤ) = x-c := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ l),sub_mul]
      omega
    have div : g ∣ (l-j)*d := Int.natCast_dvd_natCast.mp (by rw [hcast]; exact mult)
    have common : Nat.lcm g d ∣ (l-j)*d := Nat.lcm_dvd div (dvd_mul_left ..)
    have least := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < l-j) line.pos) common
    have bound := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self (Nat.lcm g d) d).trans least) line.pos
    omega
  have one := offset a ha
  have two := offset b hb
  have bounds := line.bounds (w.inside hs)
  have left : j ≤ (c-1).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑(j*d : ℕ) : ℤ) = c-lo S := by rw [Nat.cast_mul]; omega
    omega
  have right : m-j ≤ ((n:ℤ)-c).toNat/d := by
    apply (Nat.le_div_iff_mul_le line.pos).mpr
    have cast : (↑((m-j)*d : ℕ) : ℤ) = hi S-c := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : j ≤ m),sub_mul]
      omega
    omega
  unfold ADWidth.indices reach
  exact ⟨j,mem_Ico.mpr (by omega),cj⟩

theorem step_indices (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (top : t < W.card) (d : ℕ) :
    (byStep (part F t) d).card ≤ (ADWidth.indices c n d t a b).card := by
  have info (S : Block) (hs : S ∈ byStep (part F t) d) : Line S d ∧ S.card = t ∧ S ∈ F := by
    obtain ⟨ht,step⟩ := mem_byStep.mp hs
    obtain ⟨reg,sz⟩ := mem_filter.mp ht
    exact ⟨byStep_line (F := F) Subset.rfl (mem_byStep.mpr ⟨reg,step⟩),sz,regular_sub _ reg⟩
  apply count_cert (fun (S : Block) (j : ℕ) => lo S + (j:ℤ)*d = c)
  · intro S hs
    obtain ⟨line,sz,hf⟩ := info S hs
    have hc : c ∈ S := by
      by_contra miss
      have := w.lower S (mem_avoids.mpr ⟨hf,miss⟩)
      omega
    exact index w hr ha hb hf line sz hc
  intro S hs T ht j _ cs ct
  obtain ⟨ls,ns,_⟩ := info S hs
  obtain ⟨lt,nt,_⟩ := info T ht
  have ws := ls.width
  have wt := lt.width
  rw [ns] at ws
  rw [nt] at wt
  exact ls.ext lt (by omega) (by omega)

theorem indexed (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (lo : 3 ≤ t) (top : t < W.card) {f : ℕ → ℕ}
    (cost : ∀ d, 0 < d → (ADWidth.indices c n d t a b).card ≤ f d) :
    (part F t).card ≤ ADFinal.total f ((n-1)/(t-1)) := by
  rw [ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 1 ((n-1)/(t-1))) (byStep (part F t)) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    rw [sz] at width
    have bound : step S ≤ (n-1)/(t-1) := by
      apply (Nat.le_div_iff_mul_le (show 0 < t-1 by omega)).mpr
      rw [Nat.mul_comm]
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,bound⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  exact sum_le_sum (fun d hd => (step_indices w hr ha hb top d).trans
    (cost d (mem_Icc.mp hd).1))

theorem one_size (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (lo : 3 ≤ t) (top : t < k) (high : k ≤ W.card) :
    (part F t).card ≤ ADWidth.sizeCost n k a b t := by
  rw [ADWidth.sizeCost,ite_eq_left lo]
  apply indexed w hr ha hb lo (top.trans_le high)
  intro d hd
  rw [ADWidth.cost,ite_eq_right top.ne]
  exact ADWidth.width w.point hd t a b

theorem add_sizes {low : ℕ} {f : ℕ → ℕ}
    (pos : 1 ≤ low) (pay : ∀ t, low ≤ t → t < k → (part F t).card ≤ f t) :
    (smallProgressions F k).card ≤ (smallProgressions F low).card +
      ADFinal.total f (k-1) := by
  let G := (smallProgressions F k).filter fun S => low ≤ S.card
  have pieces : (smallProgressions F k).card ≤ (smallProgressions F low).card + G.card := by
    apply count_union
    intro S hs
    rcases lt_or_ge S.card low with l|l
    · exact .inl (mem_filter.mpr ⟨(mem_filter.mp hs).1,l⟩)
    exact .inr (mem_filter.mpr ⟨hs,l⟩)
  rw [ADFinal.total_eq]
  refine pieces.trans (Nat.add_le_add_left ?_ _)
  refine le_trans (count_cover (B := Icc low (k-1)) (part F) ?_) ?_
  · intro S hs
    obtain ⟨mem,sz⟩ := mem_filter.mp hs
    obtain ⟨reg,top⟩ := mem_filter.mp mem
    exact ⟨S.card,mem_Icc.mpr (by omega),mem_filter.mpr ⟨reg,rfl⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset
    (show Icc low (k-1) ⊆ Icc 1 (k-1) from
      fun _ h => mem_Icc.mpr (by have := mem_Icc.mp h; omega)))
  apply sum_le_sum
  intro t ht
  obtain ⟨lo,top⟩ := mem_Icc.mp ht
  exact pay t lo (by omega)

theorem regular_width (w : Witness F n c W) (hr : Right F c)
    (ha : Occupied F c a) (hb : Occupied F c b) (low : 3 ≤ k) (high : k ≤ W.card) :
    (regular F).card ≤ ADWidth.budget n k a b := by
  have empty : smallProgressions F 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨reg,small⟩ := mem_filter.mp hs
    exact (not_lt.mpr (mem_regular.mp reg).2.2) small
  have short := add_sizes (f := ADWidth.sizeCost n k a b) (F := F) (k := k)
    (by decide : 1 ≤ 3) (fun _ lo top => one_size w hr ha hb lo top high)
  rw [empty,card_empty,zero_add] at short
  have last : ADWidth.cost n k a b k = StarEarly.fee n k := by
    funext d
    rw [ADWidth.cost,ite_eq_left rfl]
  have final : ADWidth.sizeCost n k a b k = ADNine.longCost n k := by
    rw [ADWidth.sizeCost,ite_eq_left low,last,ADNine.longCost]
  have eq : ADWidth.budget n k a b =
      ADFinal.total (ADWidth.sizeCost n k a b) (k-1+1) :=
    congrArg (ADFinal.total (ADWidth.sizeCost n k a b)) (Nat.sub_add_cancel (by omega)).symm
  rw [eq,ADFinal.total,Nat.sub_add_cancel (by omega : 1 ≤ k),final]
  exact (ADNine.long_bound w (show 2 ≤ k by omega)).trans (Nat.add_le_add_right short _)

theorem width (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 100 ≤ n) (hm : 5 ≤ W.card)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (low : 3 ≤ k) (high : k ≤ W.card) (pass : ADWidth.test n W.card k a b = true) :
    F.card ≤ szabo n := by
  simp only [ADWidth.test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have reg := regular_width w hr ha hb low high
  have avoid := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w hm) (by omega)).1
  have roots := PairRay.rooted w.good w.inside w.point w.misses
  have partn := UnequalHigh.partition w r hk
  have decomp := base_decomp w.point
  rw [links_card w.point,card_board] at decomp
  unfold szabo
  omega

theorem pin (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 5 ≤ W.card) (room : 2*W.card+6 ≤ n)
    (ha : Occupied F c a) (hb : Occupied F c b)
    (pass : ADPin.test n W.card a b = true) : F.card ≤ szabo n := by
  have s : (smallProgressions F W.card).card ≤ (smallProgressions F 4).card +
      ADFinal.total (ADPin.portion n W.card a b) (W.card-1) := by
    apply add_sizes (by decide : 1 ≤ 4)
    intro t lo top
    rw [ADPin.portion,ite_eq_left lo]
    exact le_min (ADNine.fixed w top) (one_size w hr ha hb (by omega) top le_rfl)
  rw [ADPin.test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  have t := ADNine.long_bound (k := W.card) w (by omega)
  have g := ADNine.matching w r hk hm room
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADExtended
