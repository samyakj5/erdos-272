module

public import Conjectures.Erdos272.DescentExcess

/-! Apply the two-stage partner discount to the normalized clipping bound. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Descent
open scoped Classical
open ShortBound WorstPoint

variable {n N i t Q E k : ℕ} {x c u : ℤ} {F G : Family} {Y B : Block}

/-- At level one each crooked row pays one point and every other row pays nothing. -/
theorem tiny_charge (ht : t ≤ 1) : PairCharge n t unit := by
  intro G x y hf hb hx hy hne
  have h (S : Block) (hs : S ∈ G) : clipped t S ≤ if ¬ AP S then 1 else 0 := by
    unfold clipped
    split
    · omega
    next h =>
      have ha : AP S := by tauto
      have hi := (core_longest (show S.Nonempty from ⟨x,hx hs⟩)).longest Subset.rfl ha
      have hc := core_card S
      omega
  have hi := sum_le_sum h
  rw [sum_boole] at hi
  have hs : G.filter (fun S => ¬ AP S) ⊆ G := filter_subset ..
  have hp := fixed_off_board (hf.sub hs) (hx.sub hs) (hy.sub hs) hne
    (fun _ h => (mem_filter.mp h).2)
    (show OffBoard _ (board n) x y from fun _ h _ hz _ _ => hb (hs h) hz)
  rw [card_board] at hp
  rw [mul_comm unit]
  exact Nat.mul_le_mul_right _ (hi.trans hp)

/-- The width i can be any positive lower bound on the actual number of partner slots. -/
def extra (i Q E : ℕ) := Q+1+up E i-i
def scaled (N i Q E : ℕ) := unit + up (extra i Q E*unit) N

theorem normalize {a L : ℕ} (h : a + L*k ≤ L*(n+1+Q)+k*E)
    (hL : k*k ≤ L) (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k) :
    a*unit ≤ L*scaled N i Q E*n := by
  have he : k*E ≤ L*up E i := by
    have hv := Nat.mul_le_mul_left k (up_ge (a:=E) hi)
    have hw := Nat.mul_le_mul_right (up E i) ((Nat.mul_le_mul_left k hi').trans hL)
    linarith only [hv,hw]
  have hm : Q+1+up E i ≤ extra i Q E + k := by unfold extra; omega
  have ha : a ≤ L*(n+extra i Q E) := by
    linarith only [he,h,Nat.mul_le_mul_left L hm]
  have hb : extra i Q E*unit ≤ up (extra i Q E*unit) N*n :=
    (up_ge hl).trans (Nat.mul_le_mul_left _ hn)
  unfold scaled
  linarith only [Nat.mul_le_mul_right unit ha,Nat.mul_le_mul_left L hb]

theorem Discount.all_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hk : Y.card ≤ B.card) (hw : B.card ≤ 2*Y.card)
    (hc : 2*Y.card ≤ n) (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ Y.card) :
    massSum G t*unit ≤ (Y.card^2+1)*scaled N i Q E*n :=
  normalize (hd.all h r hg hk hw hc) (by rw [sq]; omega) hl hn hi hi'

theorem Discount.rest_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n)
    (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k) :
    massSum G t*unit ≤ k^2*scaled N i Q E*n := by
  have hv := hd.rest h r hg hp hh hy hk
  apply normalize (k:=k) _ (le_of_eq (sq k).symm) hl hn hi hi'
  linarith only [hv,Nat.zero_le (k^2)]

end PairRay.Descent
end
end Conjectures.Erdos272
