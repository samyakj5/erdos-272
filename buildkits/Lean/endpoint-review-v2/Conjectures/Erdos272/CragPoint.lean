module

public import Conjectures.Erdos272.SkerrySplit
public import Conjectures.Erdos272.CragHit

/-! Separate estimates for crooked rows meeting or avoiding the selected point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Cliff
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

open Skerry (rate normalize)

def base368 : ℕ → ℕ
  | 2 => 3
  | 3 => 11
  | 4 => 19
  | 5 => 26
  | 6 => 33
  | 7 => 41
  | 8 => 48
  | _ => 0

def extra368 : ℕ → ℕ
  | 2 => 24
  | 3 => 34
  | 4 => 62
  | 5 => 116
  | 6 => 144
  | 7 => 142
  | 8 => 162
  | _ => 0

def Rates : Prop :=
  ∀ (n t : ℕ), n ≤ 368 → 2 ≤ t → t ≤ 8 → Nonempty (Ridge.Price n t (base368 t) (extra368 t))

def center (N m t : ℕ) :=
  Skerry.rate N (2*m) (m*(1+2*base368 t)+2*extra368 t) (m^2) 2

def outer (N j t : ℕ) :=
  Skerry.rate N (j^2) (j*(j*base368 t+extra368 t)) (j^3) 1

theorem center_le (hp : Rates) (h : Witness F n c B) (hg : G ⊆ F)
    (hN : 0 < N) (hn : N ≤ n) (hn' : n ≤ 368)
    (hm : B.card ≤ m) (hm' : m ≤ N) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    PairRay.Hit.totalHit {c} (through G c) t*unit ≤ center N m t*n^2 := by
  have hs := (through_sub G c).trans hg
  obtain ⟨hB,hx⟩ := mem_avoids.mp h.misses
  have he := Ridge.hit (hp n t hn' ht ht').some (h.good.sub hs) (h.inside.sub hs)
    (W:=board n) (fun _ hS => h.inside (hs hS)) Subset.rfl (star_through G c)
    (mem_singleton_self c) h.point hx (fun _ hS => h.good.hits hB (hs hS) (h.good.ne h.many hB))
    hm (by rw [card_board]; omega)
  rw [card_board] at he
  unfold center
  apply Skerry.normalize hN hn (by decide : 0 < 2)
  · linarith only [he]
  nlinarith only [Nat.mul_le_mul_left m hm']

theorem outer_le (hp : Rates) (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F)
    (hN : 0 < N) (hn : N ≤ n) (hn' : n ≤ 368)
    (hh : Y.card < B.card) (hy : Y.card-1 ≤ j) (hj : 2*j ≤ N) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    PairRay.Hit.totalHit (Y.erase c) (avoids G c) t*unit ≤ outer N j t*n^2 := by
  have he := Ridge.rest (hp n t hn' ht ht').some h z ((avoids_sub G c).trans hg)
    (fun _ hS => (mem_avoids.mp hS).2) hh hy (hj.trans hn)
  unfold outer
  apply Skerry.normalize hN hn (by decide : 0 < 1)
  · linarith only [he]
  nlinarith only [Nat.mul_le_mul_left (j^2) hj]

open Atoll (Valid)
open Quay (coreCost through_core)
open PairRay.Hit (totalHit touching)

theorem center_cost (hp' : Rates) (hr : Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 368)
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
  have hv := center_le hp' h hg (by omega) hn hm hB hB' ht₀ ht₁
  apply mul_cancel (by omega : 0 < t)
  have hh := up_ge (a:=center N m t+coreCost N M k t Δ α β u) (by omega : 0 < t)
  rw [running_eq] at hs
  nlinarith only [hv,hs,Nat.mul_le_mul_right (n^2) hh,congrArg (fun x => x*unit) (PairRay.Hit.split hT ht {c})]

theorem outer_cost (hp' : Rates) (hr : Valid Δ α β u) (hb : Pine.Band n A α β)
    (h : Witness F n c B) (z : Second F c x Y) (hg : G ⊆ F) (l : Data n k A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hm : n ≤ 368)
    (hB : v ≤ B.card) (hh : Y.card < B.card) (hy : Y.card-1 ≤ j) (hj : 2*j ≤ N) (hj' : 0 < j)
    (hk : 6 ≤ v) (ht : 3*t ≤ v+1) (ht₀ : 2 ≤ t) (ht₁ : t ≤ 8) :
    (avoids G c).card*unit ≤ up (outer N j t+Surf.cost N M v j t Δ α β u) t*n^2 := by
  have hp := avoids_sub G c
  have hU : Data n v A (avoids G c) a :=
    ⟨l.atlas,l.inside.sub (union_subset_union hp Subset.rfl),l.good.sub (union_subset_union hp Subset.rfl),
      fun _ hs => l.crooked (hp hs),fun S hs => hB.trans (h.lower S
        (mem_avoids.mpr ⟨hg (hp hs),(mem_avoids.mp hs).2⟩))⟩
  have hc : c ∈ Y := by
    by_contra h'
    exact hh.not_ge (h.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp z.misses).1,h'⟩))
  have hd : (Y.erase c).card ≤ j := by rw [card_erase_of_mem hc]; exact hy
  have hs := Surf.full_hit hr hN hb hU hk hn hM hu ht hj' hd
  have hv := outer_le hp' h z hg (by omega) hn hm hh hy hj ht₀ ht₁
  have hx := hs.trans (Nat.add_le_add_right hv _)
  change _ ≤ outer N j t*n^2 + Surf.cost N M v j t Δ α β u*n^2 at hx
  apply mul_cancel (by omega : 0 < t)
  have hh := up_ge (a:=outer N j t+Surf.cost N M v j t Δ α β u) (by omega : 0 < t)
  nlinarith only [hx,Nat.mul_le_mul_right (n^2) hh]

end ShortBound.Cliff
end
end Conjectures.Erdos272
