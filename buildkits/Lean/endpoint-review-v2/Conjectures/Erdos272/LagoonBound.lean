module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.BarOverlap
public import Conjectures.Erdos272.LagoonWitness

/-! The separated support estimate for the larger witness alternative. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.LagoonShift
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P : Block}


open PairRay PairRay.DescentArm WorstPoint
open PairRay.Hit (totalHit raised double)
variable {X B Y I D : Block} {p r m v L R b Q E : ℕ}

open Lagoon (rate center_cost center normalize)
open Quay (coreCost)
open Bar (slots frame slot_mono lagoonCombine Short)

def outer (N k H r t : ℕ) :=
  let L := slots H r
  Lagoon.rate N (2*L) (2*L*PairRay.Channel.channelBase t+2*(H-1)*PairRay.Channel.channelExcess t) (L*(k-1)) 2

theorem outer_le (hc : Short F Y.card r) (hr : r=1 ∨ r=2)
    (h : Witness F n c B) (z : Second F c x Y)
    (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S)
    (hh : Y.card < B.card) (hk : 4 ≤ k) (hl : k ≤ Y.card) (hy : Y.card ≤ H)
    (hN : 0 < N) (hn : N ≤ n) (hM : n ≤ 368) (hH : 2*H ≤ N)
    (ht : 2 ≤ t) (ht' : t ≤ 8) :
    ∃ D : Block, D.card ≤ H-1 ∧ totalHit D G t*unit ≤ outer N k H r t*n^2 := by
  obtain ⟨I,X,T,f⟩ := frame h hg hp hc (by omega) hr hh
  have hd : (I ∪ X).card ≤ H-1 :=
    (card_union_le ..).trans (f.cap.trans (Nat.sub_le_sub_right hy 1))
  refine ⟨_,hd,?_⟩
  have he := lagoonCombine h z (PairRay.Channel.rates hM ht ht') hg hp hh (by omega) f
  let L := slots H r
  let Q := PairRay.Channel.channelBase t
  let E := PairRay.Channel.channelExcess t
  have hu : slots Y.card r ≤ L := slot_mono hy
  have hm : 2*totalHit (I ∪ X) G t + L*(k-1) ≤ (2*L)*n + (2*L*Q+2*(H-1)*E) := by
    have h₁ := Nat.mul_le_mul_left (L-slots Y.card r) (show k-1 ≤ 2*(n+Q) by omega)
    have h₂ := Nat.mul_le_mul_right E (Nat.sub_le_sub_right hy 1)
    have h₃ := Nat.mul_le_mul_left (slots Y.card r) (Nat.sub_le_sub_right hl 1)
    have h₄ := Nat.sub_add_cancel hu
    change 2*totalHit _ _ _ + _ ≤ 2*slots Y.card r*(n+Q)+2*(Y.card-1)*E at he
    nlinarith only [he,h₁,h₂,h₃,congrArg (fun d => d*(k-1)) h₄,congrArg (fun d => d*(n+Q)) h₄]
  unfold outer
  exact Lagoon.normalize hN hn (by decide) hm (by
    nlinarith only [Nat.mul_le_mul_left L (show k-1 ≤ N by omega)])

theorem outer_cost (hc : Short F Y.card r) (hr : r=1 ∨ r=2)
    (hR : Atoll.Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 368)
    (hB : v ≤ B.card) (hh : Y.card < B.card) (hk : 4 ≤ k) (hl : k ≤ Y.card)
    (hy : Y.card ≤ H) (hH : 2*H ≤ N)
    (hv : 6 ≤ v) (ht : 3*t ≤ v+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8) :
    (avoids G c).card*unit ≤ up (outer N k H r t+Surf.cost N M v (H-1) t Δ α β u) t*n^2 := by
  have hp := avoids_sub G c
  have hU : Data n v A (avoids G c) a :=
    ⟨l.atlas,l.inside.sub (union_subset_union hp Subset.rfl),l.good.sub (union_subset_union hp Subset.rfl),
      fun _ hs => l.crooked (hp hs),fun S hs => hB.trans (h.lower S
        (mem_avoids.mpr ⟨hg (hp hs),(mem_avoids.mp hs).2⟩))⟩
  obtain ⟨D,hd,hx⟩ := outer_le hc hr h z (hp.trans hg) (fun _ hS => (mem_avoids.mp hS).2)
    hh hk hl hy (by omega) hn hm hH ht₀ ht₁
  have hs := Surf.full_hit hR hN hb hU hv hn hM hu ht (by omega : 0 < H-1) hd
  have ht' := hs.trans (Nat.add_le_add_right hx _)
  apply mul_cancel (by omega : 0 < t)
  have hh := up_ge (a:=outer N k H r t+Surf.cost N M v (H-1) t Δ α β u) (by omega : 0 < t)
  nlinarith only [ht',Nat.mul_le_mul_right (n^2) hh]

def total (N M k H r m v t q Δ α β u : ℕ) :=
  up (Lagoon.center N m t+coreCost N M k t Δ α β u) t +
  up (outer N k H r q+Surf.cost N M v (H-1) q Δ α β u) q

end ShortBound.LagoonShift

end
end Conjectures.Erdos272
