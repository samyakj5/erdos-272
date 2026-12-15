module

public import LeanNext.SmallHeight
public import LeanNext.SmallHeightFans
public import Conjectures.Erdos272.LagoonFees

/-! A single inequality for the weighted bound, with no descent in the
ordinary deficit. Its affine coefficient is maximized at one endpoint. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes CoverGraph
open scoped Classical
noncomputable section

def scalar (n a b j P T R U : ℕ) : Bool :=
  let V := P+4*U-R
  let q := 2*n-V/n
  decide (0 < q ∧ a*q*(P+2*T+4*b*j)+(4*q+8*a*j-a*q)*V ≤ a*q*R)

set_option maxHeartbeats 1200000 in
theorem scalar_sound {n a b j P T R U D o A : ℕ} (hn : 0 < n) (ha : 0 < a)
    (small : A ≤ U) (ho : o ≤ n) (area : o*(2*n-o) ≤ D)
    (weight : a*(2*A) ≤ a*T+(2*D+4*a*j*o+2*b*a*j))
    (ok : scalar n a b j P T R U = true) : P+4*A ≤ R+D := by
  let V := P+4*U-R
  let q := 2*n-V/n
  have check : 0 < q ∧ a*q*(P+2*T+4*b*j)+(4*q+8*a*j-a*q)*V ≤ a*q*R :=
    of_decide_eq_true ok
  by_contra! bad
  have hv : D ≤ V := by unfold V; omega
  have on : o*n ≤ D :=
    (Nat.mul_le_mul_left o (show n ≤ 2*n-o by omega)).trans area
  have ov : o ≤ V/n := (Nat.le_div_iff_mul_le hn).mpr (on.trans hv)
  have oq : o*q ≤ D :=
    (Nat.mul_le_mul_left o (show q ≤ 2*n-o by unfold q; omega)).trans area
  have mul := Nat.mul_lt_mul_of_pos_left bad (Nat.mul_pos ha check.1)
  have add := Nat.mul_le_mul_left (2*q) weight
  have save := Nat.mul_le_mul_left (8*a*j) oq
  have top : (4*q+8*a*j)*D ≤ a*q*D + (4*q+8*a*j-a*q)*V := by
    have slope : 4*q+8*a*j ≤ a*q+(4*q+8*a*j-a*q) := by omega
    have h := Nat.mul_le_mul_right D slope
    rw [add_mul (a*q)] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _)
  linarith only [mul,add,save,top,check.2]

def secondPrice (n b : ℕ) := b*(b*(n+3)+24) - b^3

variable {F : Family} {n : ℕ} {B Y : Block} {c u : ℤ}

theorem weighted_away (w : Witness F n c B) (r : Second F c u Y)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368) (lo : 6 ≤ B.card) :
    (B.card-5)*(2*(gaps F c).card) ≤ (B.card-5)*secondPrice n (Y.card-1) +
      (2*deficit n (ordinary F) +
       4*(B.card-5)*(n/(B.card-2))*(exterior n (ordinary F)).card +
       2*(Y.card-1-2)*(B.card-5)*(n/(B.card-2))) := by
  have sub : gaps F c ⊆ F := (filter_subset ..).trans (avoids_sub ..)
  have miss (S : Block) (hs : S ∈ gaps F c) : c ∉ S :=
    (mem_avoids.mp (mem_crooked.mp hs).1).2
  have hc : c ∈ Y := by
    by_contra no
    exact lt.not_ge (w.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,no⟩))
  have size : (Y.erase c).card ≤ Y.card-1 := (card_erase_of_mem hc).le
  obtain ⟨a,data⟩ := w.data
  have bill := clip_two data size lo
  have hd := PairRay.Channel.rates hi (by decide : 2 ≤ 2) (by decide)
  have cost := PairRay.Ridge.rest hd w r sub miss lt le_rfl (by omega)
  have bound : PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 ≤ secondPrice n (Y.card-1) := by
    change PairRay.Hit.totalHit (Y.erase c) (gaps F c) 2 + (Y.card-1)^3 ≤
      (Y.card-1)*((Y.card-1)*(n+3)+24) at cost
    unfold secondPrice
    omega
  exact bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

def weighted (n k h : ℕ) :=
  scalar n (h-5) (k-1-2) (n/(h-2))
    (regularCap n k + 4*(1 + ((n-1).choose 2 - (n-1-h).choose 2)))
    (secondPrice n (k-1)) (4*szabo n) (HighAvoid.layers (k-1) (k-1) (n-1))

theorem of_weighted (w : Witness F n c B) (r : Second F c u Y)
    (lt : Y.card < B.card) (room : 2*Y.card ≤ n) (hi : n ≤ 368)
    (lo : 6 ≤ B.card) (hk : 3 ≤ Y.card) (pass : weighted n Y.card B.card = true) :
    F.card ≤ szabo n := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp hk
  have reg := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl lt.le
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have bound := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,HighAvoid.width,ite_eq_left lt] at bound
  obtain ⟨a,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have bill := weighted_away w r lt room hi lo
  unfold weighted at pass
  have paid := scalar_sound (by omega : 0 < n) (by omega : 0 < B.card-5)
    bound (by omega) area bill pass
  have family := w.divide
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
