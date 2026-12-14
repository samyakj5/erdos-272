module

public import Conjectures.Erdos272.ThreeThousand
public import Conjectures.Erdos272.ReduceFineCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Account for the regular progressions lost below the second avoider threshold. -/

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

theorem Second.tight (h : Witness F n c B) (r : Second F c u Y) (hn : 2200 ≤ n)
    (hM : n < 3000) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card)
    (tab : ∃ k H, k ≤ Y.card ∧ Y.card ≤ H ∧ Finer.Covers b₀ k H)
    (ho : b₀.lone = false) (hlo : 2000 ≤ b₀.N) (hlo' : b₀.N ≤ n) (hhi : n ≤ b₀.M)
    (hp : b₀.pt = 13000) (hfee : b₀.ep = 35000) (hhigh : b₀.high = 157000)
    (hc : b₀.cap = 84100 ∨ (24 ≤ Y.card ∧
        ((b₀.cap = 91900 ∧ n ≤ 2399) ∨ b₀.cap = 90700))) :
    F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have g : Inputs b₀ n Y.card (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l,hlo,hlo',hhi,?_,?_⟩
    · intro t
      have pay : PairCharge n t (fee b₀ t) := by
        unfold fee
        rw [hfee,hhigh]
        exact improved_pair hn (by omega) (by unfold unit; omega)
      have he := pay.all h r hk hl (G:=mainRows F Y.card)
        ((filter_subset ..).trans (filter_subset ..))
      simpa only [slots,ho,Bool.false_eq_true,ite_false,mul_assoc] using he
    refine ⟨_,_,PairRay.budget2200 hn,?_⟩
    have hi := Nat.div_mul_le_self (130*n^2) 10000
    rw [hp]
    unfold unit
    nlinarith only [hi]
  have hw := Finer.finish g tab ho
  have hd := r.short h hk
  have ht := h.tiny_small
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  rcases hc with hc | ⟨hh,hc⟩
  · have ha : 4000*(regular F).card+1000*deficit n (ordinary F) ≤ 1656*n^2 :=
      regular2200 h.good h.inside hn
    have h₃ := Nat.mul_le_mul_right n hn
    rw [← sq] at h₃
    rw [hc] at hw
    omega
  have ha : 4000*(regular F).card+1000*deficit n (ordinary F)+71000*n ≤ 1656*n^2 :=
    r.regular24 h hn hM hh hk
  rcases hc with ⟨hc,hu⟩|hc
  · have h₃ := Nat.mul_le_mul_right n hu
    rw [← sq] at h₃
    rw [hc] at hw
    omega
  have h₃ := Nat.mul_le_mul_right n hM.le
  rw [← sq] at h₃
  rw [hc] at hw
  omega

end WorstPoint

end
end Conjectures.Erdos272
