module

public import Conjectures.Erdos272.BayMini
public import Conjectures.Erdos272.WeldSmall

/-! A short witness and a distinct, substantially larger avoider. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Bay
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

open HitCheck (ceiling)
variable {mid low : ℕ}

def entry (k H v Δ low t q u α β : ℕ) : Bool :=
  let b := min β (Maple.exteriorCost Δ)
  decide (Basin.Valid Δ α b u ∧ 6 ≤ k ∧ 2 ≤ H ∧ H < v ∧ 6 ≤ v ∧
    3*t ≤ k+1 ∧ 1 ≤ t ∧ t ≤ 8 ∧ 3*q ≤ v+1 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    bridge k H v t q Δ α b u ≤ 78500+low)

structure Inputs (n k H v : ℕ) (A G : Family) (a : ℤ) : Prop extends Data n k A G a where
  boardLo : 450 ≤ n
  bound : ∀ t q u Δ α β, Basin.Valid Δ α β u → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 → 6 ≤ k → 2 ≤ H → H < v → 6 ≤ v →
    3*t ≤ k+1 → 1 ≤ t → t ≤ 8 → 3*q ≤ v+1 → 2 ≤ q → q ≤ 8 →
    G.card*unit ≤ bridge k H v t q Δ α β u*n^2

theorem one (hb : Pine.Band n A α β) (l : Inputs n k H v A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (he : entry k H v Δ low t q u α β = true) :
    G.card*unit ≤ (78500+low)*n^2 := by
  unfold entry at he
  dsimp only at he
  simp only [decide_eq_true_eq] at he
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := he
  have hh : Pine.Band n A α (min β (Maple.exteriorCost Δ)) := by
    refine ⟨hb.low,?_⟩
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min hb.high (Maple.outer l.atlas hu)
  exact (l.bound t q u Δ _ _ hr hh hu h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).trans
    (Nat.mul_le_mul_right _ h₁₁)

def ChainAt (k H v Δ α β : ℕ) :=
  ∀ {n A G a}, Inputs n k H v A G a → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 →
      ∃ low, G.card*unit ≤ (78500+low)*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit

theorem ChainAt.cons (he : entry k H v Δ low t q u α β = true)
    (next : ChainAt k H v low α β) : ChainAt k H v Δ α β := by
  intro n A G a l hb hu
  by_cases h₀ : 4*low*n^2 ≤ deficit n A*unit
  · exact ⟨low,one hb l hu he,h₀⟩
  exact next l hb (le_of_not_ge h₀)

theorem ChainAt.endAt (he : entry k H v Δ 0 t q u α β = true) :
    ChainAt k H v Δ α β := by
  intro n A G a l hb hu
  exact ⟨0,one hb l hu he,by simp⟩

theorem ChainAt.close (he : min β (Maple.exteriorCost Δ) < α) :
    ChainAt k H v Δ α β := by
  intro n A G a l hb hu
  have hne := l.boardLo
  have hi := Maple.outer l.atlas hu
  have hx : α*n ≤ min β (Maple.exteriorCost Δ)*n := by
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact hb.low.trans (le_min hb.high hi)
  exact ((Nat.mul_lt_mul_of_pos_right he (by omega : 0 < n)).not_ge hx).elim

theorem ChainAt.split (left : ChainAt k H v Δ α mid) (right : ChainAt k H v Δ mid β) :
    ChainAt k H v Δ α β := by
  intro n A G a l hb hu
  by_cases he : (exterior n A).card*unit ≤ mid*n
  · exact left l ⟨hb.low,he⟩ hu
  exact right l ⟨le_of_not_ge he,hb.high⟩ hu



def Covers (k H v : ℕ) := ChainAt k H v 254000 0 unit

theorem finish (h : Witness F n c B) (z : Second F c x Y)
    (hn : 450 ≤ n) (hM : n ≤ 499) (hk : Y.card ≤ B.card)
    (hs : B.card ≤ 36) (hv : v ≤ B.card) (h₁ : k ≤ Y.card) (h₂ : Y.card ≤ H)
    (h₃ : 2 < v) (hr : Covers k H v) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have hg : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have l' : Data n k (ordinary F) (mainRows F Y.card) a :=
    {l with big := fun _ hS => h₁.trans (l.big hS)}
  have hi : Inputs n k H v (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l',hn,?_⟩
    intro t q u Δ α β hR hb hu hK hH hh hV ht ht₀ ht₁ hq hq₀ hq₁
    exact bridge_bound hR hb h z hg l' hu hn hM hs hv hh h₂ hH hK ht ht₀ ht₁ hV hq hq₀ hq₁
  have hb : Pine.Band n (ordinary F) 0 unit := by
    refine ⟨by simp,?_⟩
    have he : (exterior n (ordinary F)).card ≤ n := by have := l.atlas.cut; omega
    exact (Nat.mul_le_mul_right _ he).trans_eq (mul_comm ..)
  obtain ⟨j,hj,hj'⟩ := hr hi hb (ceiling (by omega) (ordinary F))
  have hw : 4*(mainRows F Y.card).card*unit ≤ 4*78500*n^2+deficit n (ordinary F)*unit := by
    nlinarith only [hj,hj']
  have hd := z.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  have ht := h.tiny_large (by omega)
  have ha := h.regular450 hn hM
  have h₄ := Nat.mul_le_mul_right n hn
  rw [← sq] at h₄
  omega

end ShortBound.Bay

end
end Conjectures.Erdos272
