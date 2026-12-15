module

public import LeanNext.SevenBridgeApply

/-!
Proposition lg:seven, first short-member reduction. Use both the witness
for the second minimum k and any member of size at most m < k. Count
their common hits first. The remaining pairs can be paid using at most
h + (m-1)(k-1) slots with exclusion floor(k/2) per slot.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset WorstPoint PairRay.DescentArm PairRay.Hit
open scoped Classical BigOperators
noncomputable section
variable {F G : Family} {B Y S : Block} {c u : ℤ} {n m k Q t E : ℕ}

def budget (k h m : ℕ) := h+(m-1)*(k-1)

private theorem rebate {a b j h C : ℕ}
    (hp : 1 ≤ j) (ha : 1 ≤ a) (hj : j+b = k) (hm : j+a ≤ m)
    (hs : m < k) (hh : k ≤ h) (hc : k ≤ 2*C) :
    2*budget k h m*(k/2)+2*(h+(j-1)*k+a*b)*C ≤
      j*k*(k+j)+2*k*(h-k)+a*b*(b+a+2*j)+2*budget k h m*C := by
  let U := h+(j-1)*k+a*b
  have first : U ≤ budget k h m := by
    have h1 : (j-1)*k+a*b ≤ (j+a-1)*(k-1) := by
      zify [hp,show 1 ≤ j+a by omega,show 1 ≤ k by omega] at hj ⊢
      nlinarith only [mul_nonneg (show 0 ≤ (j:ℤ)-1 by omega) (show 0 ≤ (a:ℤ)-1 by omega),
        congrArg (fun v => v*(a:ℤ)) hj]
    unfold U budget
    rw [add_assoc]
    exact Nat.add_le_add_left (h1.trans
      (Nat.mul_le_mul_right (k-1) (Nat.sub_le_sub_right hm 1))) h
  have second : U*k ≤ j*k*(k+j)+2*k*(h-k)+a*b*(b+a+2*j) := by
    have h1 := Nat.mul_le_mul_left (a*b) (show k ≤ b+a+2*j by omega)
    have h2 := Nat.mul_le_mul_left (j*k) (show k ≤ k+j by omega)
    unfold U
    linarith only [h1,h2,congrArg (fun v => v*k) (Nat.sub_add_cancel hh),
      congrArg (fun v => v*k*k) (Nat.sub_add_cancel hp),Nat.zero_le (k*(h-k))]
  have advance : budget k h m*k + 2*U*C ≤ U*k + 2*budget k h m*C := by
    have p := Nat.mul_le_mul_left (budget k h m-U) hc
    linarith only [p,congrArg (fun v => v*k) (Nat.sub_add_cancel first),
      congrArg (fun v => 2*v*C) (Nat.sub_add_cancel first)]
  unfold U at second advance
  linarith only [second,advance,
    Nat.mul_le_mul_left (budget k h m) (show 2*(k/2) ≤ k by omega)]

set_option maxHeartbeats 1200000 in
theorem short_hit (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (hs : S ∈ F) (bound : S.card ≤ m) (small : m < Y.card) (seven : m ≤ 7)
    (room : 2*Y.card ≤ n) (hg : G ⊆ F) (hd : PairRay.Ridge.Price n t Q E) :
    ∃ D : Block, D.card ≤ 7 ∧
      totalHit D G t + budget Y.card B.card m*(Y.card/2) ≤
        budget Y.card B.card m*(n+1+Q)+7*E := by
  let I := S ∩ Y
  let X := S \ Y
  let T := Y \ I
  let P := G.filter (Hits I)
  let L := G.filter (fun R => ¬Hits I R)
  have y := (mem_avoids.mp r.misses).1
  have us : u ∈ S := by
    by_contra no
    have := r.lower S (mem_avoids.mpr ⟨hs,no⟩)
    omega
  have ip : 1 ≤ I.card := by
    obtain ⟨z,zs,zy⟩ := w.good.hits hs y (w.good.ne w.many hs)
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨zs,zy⟩⟩
  have xp : 1 ≤ X.card := card_pos.mpr ⟨u,mem_sdiff.mpr ⟨us,(mem_avoids.mp r.misses).2⟩⟩
  have xi : X.card+I.card = S.card := card_sdiff_add_card_inter S Y
  have iy : I ⊆ Y := inter_subset_right
  have ti : T.card+I.card = Y.card := card_sdiff_add_card_eq_card iy
  have ib := iy.trans (w.inside y)
  have xb : X ⊆ board n \ I := sdiff_subset_sdiff (w.inside hs) iy
  have hp : P ⊆ F := (filter_subset ..).trans hg
  have hl : L ⊆ F := (filter_subset ..).trans hg
  have wl : ∀ R ∈ L, R ⊆ board n \ I := by
    intro R hr z hz
    exact mem_sdiff.mpr ⟨w.inside (hl hr) hz,fun hi => (mem_filter.mp hr).2 ⟨z,hi,hz⟩⟩
  have hi : (board n \ I).card + I.card = n := by
    rw [card_sdiff_add_card_eq_card ib,card_board]
  have hn := (card_le_card (w.inside (mem_avoids.mp w.misses).1)).trans_eq (card_board n)
  have common := WorstPoint.Gram.lagoonCommon (D:=I ∪ X) w r hd hp ib ip
    (by omega) hk hn room (fun _ hr => (mem_filter.mp hr).2) subset_union_left
  have separate := PairRay.Ridge.double (D:=I ∪ X) (k:=T.card) hd
    (w.good.sub hl) (w.inside.sub hl) wl (sdiff_subset ..) xb subset_union_right
    (by
      intro R hr
      obtain ⟨z,zs,zr⟩ := w.good.hits hs (hl hr) (w.good.ne w.many hs)
      exact ⟨z,mem_sdiff.mpr ⟨zs,fun zy =>
        (mem_filter.mp hr).2 ⟨z,mem_inter.mpr ⟨zs,zy⟩,zr⟩⟩,zr⟩)
    (fun _ hx => ⟨T,fun ht => (mem_sdiff.mp hx).2 (mem_sdiff.mp ht).1,le_rfl,fun _ hr _ =>
      hit_diff (w.good.hits y (hl hr) (w.good.ne w.many y)) (mem_filter.mp hr).2⟩) (by omega)
  have mass : totalHit (I ∪ X) P t + totalHit (I ∪ X) L t = totalHit (I ∪ X) G t :=
    sum_filter_add_sum_filter_not G (Hits I) (PairRay.Hit.raised (I ∪ X) t)
  have bill := rebate ip xp (by omega : I.card+T.card = Y.card)
    (by omega : I.card+X.card ≤ m) small hk (by omega : Y.card ≤ 2*(n+1+Q))
  have len : I.card+X.card ≤ 7 := by omega
  refine ⟨I ∪ X,(card_union_le ..).trans len,?_⟩
  rw [← mass]
  linarith only [common,separate,bill,congrArg (fun v => v*X.card*T.card) hi,
    Nat.mul_le_mul_right E len]

def shortGate (n k h m : ℕ) := gate n h k (regularCap n k+4) (budget k h m) (k/2) (n-2)

theorem short_gate (w : Witness F n c B) (r : Second F c u Y) (order : Y.card ≤ B.card)
    (hs : S ∈ F) (bound : S.card ≤ m) (small : m < Y.card) (seven : m ≤ 7)
    (low : 8 ≤ Y.card) (room : 2*Y.card ≤ n) (hi : n ≤ 299)
    (pass : shortGate n Y.card B.card m = true) : F.card ≤ szabo n := by
  have sub : crooked F ⊆ F := filter_subset ..
  let H := (crooked F).filter fun R => R.card < Y.card
  have loss : H.card ≤ n-2 := by
    by_cases live : H.Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp live,card_empty]; exact Nat.zero_le _
    have hf : H ⊆ F := (filter_subset ..).trans sub
    have both (R : Block) (hr : R ∈ H) : c ∈ R ∧ u ∈ R :=
      WitnessSplit.short_points w r (hf hr) (mem_filter.mp hr).2
    have := PairRay.fixed_pair (w.good.sub hf) (w.inside.sub hf)
      (fun {_} hr => (both _ hr).1) (fun {_} hr => (both _ hr).2) r.diff
      (fun _ hr => (mem_crooked.mp (mem_filter.mp hr).1).2) live
    omega
  unfold shortGate at pass
  have paid := apply_gate w (show crooked F ⊆ crooked F from Subset.rfl)
    (by omega : 6 ≤ Y.card) (by omega) (by omega) hi loss
    (fun hd => short_hit w r order hs bound small seven room sub hd) pass
  have cap := r.regular_cap w (by omega : 2 ≤ Y.card) le_rfl order
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := split_regular F
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
