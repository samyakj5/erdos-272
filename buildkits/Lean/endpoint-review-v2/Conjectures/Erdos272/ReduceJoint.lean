module

public import Conjectures.Erdos272.ReduceApply
public import Conjectures.Erdos272.ReduceLinear

/-! Two thresholds, one of two pair covers, and the sharp unrestricted maximum. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound Holes
namespace WorstPoint
open ShortBound.Mid
variable {a c u : ℤ} {Y : Block} {b₀ : Policy}

/-- The two largest minimum avoider sizes differ by at most a factor of two. -/
theorem Second.joint (h : Witness F n c B) (r : Second F c u Y) (hn : 3000 ≤ n)
    (hM : n ≤ 4999) (hs : 25*B.card ≤ n) (hk : Y.card ≤ B.card) (h₂ : 2 ≤ Y.card)
    (hl : B.card ≤ 2*Y.card) (tab : Table b₀) (ho : b₀.lone = false)
    (hc : b₀.cap = 85000) (hlo : 2000 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : 34750000 ≤ b₀.pt*n)
    (pay : ∀ t, PairCharge n t (fee b₀ t)) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have g : Inputs b₀ n Y.card (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l,hlo,hlo',hhi,?_,PairRay.linear_budget (by omega) hp⟩
    intro t
    have he := (pay t).all h r hk hl (G:=mainRows F Y.card)
      ((filter_subset ..).trans (filter_subset ..))
    simpa only [slots,ho,Bool.false_eq_true,ite_false,mul_assoc] using he
  have hw := g.finish tab ((Nat.mul_le_mul_left _ hk).trans hs) h₂ (by omega)
  rw [ho,hc] at hw
  simp only [Bool.false_eq_true,ite_false,mul_zero,zero_mul,add_zero] at hw
  have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1654*n^2 :=
    regular3000 h.good h.inside hn
  have hd := r.short h hk
  have ht := h.tiny_small
  have he := sq_base n
  unfold unit at hw
  have h₃ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₃
  unfold szabo
  omega

theorem from_table (hf : Good F) (hb : Inside n F) (hn : 3000 ≤ n)
    (hM : n ≤ 4999) (tab : Table b₀) (ho : b₀.lone = false)
    (hc : b₀.cap = 85000) (hlo : 2000 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : 34750000 ≤ b₀.pt*n) (pay : ∀ t, PairCharge n t (fee b₀ t)) :
    F.card ≤ szabo n := by
  by_cases hs : ∃ x, Star F x
  · obtain ⟨x,hx⟩ := hs
    exact sharp_star_bound hf hb hx
  by_cases hm : 2 ≤ F.card
  case neg =>
    unfold szabo base
    omega
  obtain ⟨c,B,h⟩ := exists_witness hf hb (by omega) hm hs
  by_cases hh : 25*B.card ≤ 2*n
  case neg => exact h.dominant (by omega) (by omega)
  by_cases hs' : 25*B.card ≤ n
  case neg => exact h.middle (by omega) (by omega) hh
  obtain ⟨u,Y,r,h₂,hk⟩ := h.choose_second (by omega)
  by_cases hl : B.card ≤ 2*Y.card
  · exact r.joint h hn hM hs' hk h₂ hl tab ho hc hlo hlo' hhi hp pay
  exact r.separate h (by omega) hM hs' (by omega)

end WorstPoint

end
end Conjectures.Erdos272
