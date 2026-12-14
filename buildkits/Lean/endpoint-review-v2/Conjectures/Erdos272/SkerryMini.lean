module

public import Conjectures.Erdos272.SkerrySplit
public import Conjectures.Erdos272.PairRayRooted
public import Conjectures.Erdos272.DockSmall

/-! For small second witnesses, start with the unweighted fixed-pair estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Skerry
set_option maxRecDepth 16000
set_option maxHeartbeats 1765340
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Quay (coreCost)
open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

theorem through_one (h : Witness F n c B) (hg : G ⊆ F) (l : Data n k A G a)
    (hN : 300 ≤ N) (hn : N ≤ n) (hm : m ≤ 44) (hs : B.card ≤ m) :
    (through G c).card*unit ≤ rate N (2*m) 0 (m*(m+3)) 2*n^2 := by
  have hx : through G c ⊆ crooked (through F c) := by
    intro S hS
    obtain ⟨hS,hc⟩ := mem_through.mp hS
    exact mem_crooked.mpr ⟨mem_through.mpr ⟨hg hS,hc⟩,l.crooked hS⟩
  have he := (Nat.add_le_add (card_le_card hx)
    (Nat.choose_le_choose 2 (show n-1-m ≤ n-1-B.card by omega))).trans (rooted h.good h.inside h.point h.misses)
  rw [Nat.choose_two_right,Nat.choose_two_right] at he
  have h₁ : (n-1)*(n-1-1) + m*(m+3) = (n-1-m)*(n-1-m-1)+2*m*n := by
    zify [show 1 ≤ n by omega,show 1 ≤ n-1 by omega,show m ≤ n-1 by omega,
      show 1 ≤ n-1-m by omega]
    ring
  have even : 2 ∣ (n-1-m)*(n-1-m-1) := by
    rcases show 2 ∣ (n-1-m) ∨ 2 ∣ (n-1-m-1) by omega with hh|hh
    · exact dvd_mul_of_dvd_left hh _
    exact dvd_mul_of_dvd_right hh _
  have heq := Nat.mul_div_cancel' even
  have hh : 2*(through G c).card+m*(m+3) ≤ 2*m*n+0 := by omega
  have hh' : 2*(m*(m+3)) ≤ 2*m*N := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact normalize (by omega) hn (by decide) hh hh'

def throughMini (N M m k t Δ α β u : ℕ) :=
  if t=1 then rate N (2*m) 0 (m*(m+3)) 2 else
  up (center N m t+coreCost N M k t Δ α β u) t

def bridge (N M m k H v t q Δ α β u : ℕ) :=
  throughMini N M m k t Δ α β u +
    up (outer N (H-1) q + Surf.cost N M v (H-1) q Δ α β u) q

theorem bridge_bound (hr : Atoll.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hM' : M ≤ 399)
    (hm : m ≤ 44) (hs : B.card ≤ m) (hV : v ≤ B.card) (hv : H < v) (hH : Y.card ≤ H) (h₀ : 2 ≤ H)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (ht₀ : 1 ≤ t) (ht₁ : t ≤ 8)
    (hv' : 6 ≤ v) (hq : 3*q ≤ v+1) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 8) :
    G.card*unit ≤ bridge N M m k H v t q Δ α β u*n^2 := by
  have he : (through G c).card*unit ≤ throughMini N M m k t Δ α β u*n^2 := by
    unfold throughMini
    split
    · exact through_one h hg l hN hn hm hs
    exact center_cost hr hb h hg l hu hN hn hM (by omega) hs (by omega) hk ht (by omega) ht₁
  have hx := outer_cost hr hb h z hg l hu hN hn hM (by omega) hV (by omega)
    (Nat.sub_le_sub_right hH 1) (by omega) (by omega) hv' hq hq₀ hq₁
  rw [← split_through G c,add_mul,bridge,add_mul]
  exact Nat.add_le_add he hx

end ShortBound.Skerry



end
end Conjectures.Erdos272
