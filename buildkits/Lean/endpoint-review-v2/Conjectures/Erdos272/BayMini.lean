module

public import Conjectures.Erdos272.BayGate
public import Conjectures.Erdos272.PairRayRooted
public import Conjectures.Erdos272.FourFiftyRegular

/-! For small second witnesses, start with the unweighted fixed-pair estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Bay
set_option maxRecDepth 16000
set_option maxHeartbeats 1765340
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

theorem through_one (h : Witness F n c B) (hg : G ⊆ F) (l : Data n k A G a)
    (hn : 450 ≤ n) (hs : B.card ≤ 36) :
    (through G c).card*unit ≤ 76534*n^2 := by
  have hx : through G c ⊆ crooked (through F c) := by
    intro S hS
    obtain ⟨hS,hc⟩ := mem_through.mp hS
    exact mem_crooked.mpr ⟨mem_through.mpr ⟨hg hS,hc⟩,l.crooked hS⟩
  have he := (Nat.add_le_add (card_le_card hx)
    (Nat.choose_le_choose 2 (show n-1-36 ≤ n-1-B.card by omega))).trans (rooted h.good h.inside h.point h.misses)
  rw [Nat.choose_two_right,Nat.choose_two_right] at he
  have h₁ : (n-1)*(n-1-1) + 1404 = (n-1-36)*(n-1-36-1)+72*n := by
    zify [show 1 ≤ n by omega,show 1 ≤ n-1 by omega,show 36 ≤ n-1 by omega,
      show 1 ≤ n-1-36 by omega]
    ring
  have hh : 2*(through G c).card+1404 ≤ 72*n+0 := by omega
  have hp := normalize (by decide) hn (by decide) hh (by decide)
  simpa only [show rate 450 72 0 1404 2 = 76534 by decide] using hp

def throughMini (k t Δ α β u : ℕ) :=
  if t=1 then 76534 else
  up (center 450 36 t+coreCost 450 499 k t Δ α β u) t

def bridge (k H v t q Δ α β u : ℕ) :=
  throughMini k t Δ α β u +
    up (outer 450 (H-1) q + Weld.cost 450 499 v (H-1) q Δ α β u) q

theorem bridge_bound (hr : Basin.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hn : 450 ≤ n) (hM : n ≤ 499)
    (hs : B.card ≤ 36) (hV : v ≤ B.card) (hv : H < v) (hH : Y.card ≤ H) (h₀ : 2 ≤ H)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (ht₀ : 1 ≤ t) (ht₁ : t ≤ 8)
    (hv' : 6 ≤ v) (hq : 3*q ≤ v+1) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 8) :
    G.card*unit ≤ bridge k H v t q Δ α β u*n^2 := by
  have he : (through G c).card*unit ≤ throughMini k t Δ α β u*n^2 := by
    unfold throughMini
    split
    · exact through_one h hg l hn hs
    exact center_cost hr hb h hg l hu (by omega) hn hM hM hs (by omega) hk ht (by omega) ht₁
  have hx := outer_cost hr hb h z hg l hu (by omega) hn hM hM hV (by omega)
    (Nat.sub_le_sub_right hH 1) (by omega) (by omega) hv' hq hq₀ hq₁
  rw [← split_through G c,add_mul,bridge,add_mul]
  exact Nat.add_le_add he hx

end ShortBound.Bay

end
end Conjectures.Erdos272
