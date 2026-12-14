module

public import Conjectures.Erdos272.CoastPoint
public import Conjectures.Erdos272.Pond
public import Conjectures.Erdos272.QuayRate
public import Conjectures.Erdos272.Sleet

/-! Split the rows at the selected point, with separate clipping parameters. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Coast
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

open Atoll (Valid)
open Quay (coreCost through_core)
open PairRay.Hit (totalHit touching)

theorem center_cost (hr : Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 399)
    (hB : B.card ≤ m) (hB' : m ≤ N)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8) :
    (through G c).card*unit ≤ up (center N m t+coreCost N M k t Δ α β u) t*n^2 := by
  have sub {W : Family} (hw : W ⊆ G) : Data n k A W a :=
    ⟨l.atlas,l.inside.sub (union_subset_union hw Subset.rfl),l.good.sub (union_subset_union hw Subset.rfl),
      fun _ hs => l.crooked (hw hs),fun _ hs => l.big (hw hs)⟩
  have hT := sub (through_sub G c)
  have hU := sub ((show PairRay.Hit.touching {c} (through G c) ⊆ through G c from filter_subset ..).trans (through_sub G c))
  have hcore (S : Block) (hs : S ∈ PairRay.Hit.touching {c} (through G c)) : c ∈ core S := by
    obtain ⟨z,hz,hz'⟩ := (mem_filter.mp hs).2
    rwa [mem_singleton.mp hz] at hz'
  have hs := through_core hr hb hU hu hN hn hM hk ht hcore
  have hv := center_le h hg (by omega) hn hm hB hB' ht₀ ht₁
  apply mul_cancel (by omega : 0 < t)
  have hh := up_ge (a:=center N m t+coreCost N M k t Δ α β u) (by omega : 0 < t)
  rw [running_eq] at hs
  nlinarith only [hv,hs,Nat.mul_le_mul_right (n^2) hh,congrArg (fun x => x*unit) (PairRay.Hit.split hT ht {c})]

theorem outer_cost (hr : Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 399)
    (hB : v ≤ B.card) (hh : Y.card < B.card) (hy : Y.card-1 ≤ j) (hj : 2*j ≤ N) (hj' : 0 < j)
    (hk : 6 ≤ v) (ht : 3*t ≤ v+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8) :
    (avoids G c).card*unit ≤ up (outer N j t+Sleet.cost N M v j t Δ α β u) t*n^2 := by
  have hp := avoids_sub G c
  have hU : Data n v A (avoids G c) a :=
    ⟨l.atlas,l.inside.sub (union_subset_union hp Subset.rfl),l.good.sub (union_subset_union hp Subset.rfl),
      fun _ hs => l.crooked (hp hs),fun S hs => hB.trans (h.lower S
        (mem_avoids.mpr ⟨hg (hp hs),(mem_avoids.mp hs).2⟩))⟩
  have hc : c ∈ Y := by
    by_contra h'
    exact hh.not_ge (h.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp z.misses).1,h'⟩))
  have hd : (Y.erase c).card ≤ j := by rw [card_erase_of_mem hc]; exact hy
  have hs := Sleet.full_hit hr hN hb hU hk hn hM hu ht hj' hd
  have hv := outer_le h z hg (by omega) hn hm hh hy hj ht₀ ht₁
  have hx := hs.trans (Nat.add_le_add_right hv _)
  change _ ≤ outer N j t*n^2 + Sleet.cost N M v j t Δ α β u*n^2 at hx
  apply mul_cancel (by omega : 0 < t)
  have hh := up_ge (a:=outer N j t+Sleet.cost N M v j t Δ α β u) (by omega : 0 < t)
  nlinarith only [hx,Nat.mul_le_mul_right (n^2) hh]

def total (N M k j m v t q Δ α β u : ℕ) :=
  up (center N m t+coreCost N M k t Δ α β u) t +
  up (outer N j q+Sleet.cost N M v j q Δ α β u) q

theorem total_bound (hr : Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 399)
    (hB : B.card ≤ m) (hB' : m ≤ N) (hV : v ≤ B.card) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ j) (hj : 2*j ≤ N) (hj' : 0 < j)
    (hk : 6 ≤ k) (ht : 3*t ≤ k+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8)
    (hv : 6 ≤ v) (hq : 3*q ≤ v+1) (hq₀ : 2 ≤ q) (hq₁ : q ≤ 8) :
    G.card*unit ≤ total N M k j m v t q Δ α β u*n^2 := by
  have hs := center_cost hr hb h hg l hu hN hn hM hm hB hB' hk ht ht₀ ht₁
  have hx := outer_cost hr hb h z hg l hu hN hn hM hm hV hh hy hj hj' hv hq hq₀ hq₁
  have hz : (through G c).card + (avoids G c).card = G.card := card_filter_add_card_filter_not _
  rw [← hz,add_mul,total,add_mul]
  exact Nat.add_le_add hs hx

end ShortBound.Coast


end
end Conjectures.Erdos272
