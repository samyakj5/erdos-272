module

public import Conjectures.Erdos272.DescentHitCount

/-! The witness restriction for the subfamily that misses the center. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm Holes
variable {n N M i k t Q E v : ℕ} {x c u a : ℤ} {F G A : Family} {X Y B W : Block}

theorem two_hits (hd : Discount n t Q E)
    (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hw : W ⊆ board n) (hX : X ⊆ W)
    (he : ∀ S ∈ G, ∃ y ∈ X, y ∈ S)
    (hy : ∀ x ∈ X, ∃ Y : Block, x ∉ Y ∧ Y.card ≤ k ∧ ∀ S ∈ G, x ∈ S → ∃ y ∈ Y, y ∈ S)
    (hXk : X.card ≤ k) (hk : 2*k ≤ W.card+1) :
    totalHit X G t + k^3 ≤ k*(k*(W.card+1+Q)+E) := by
  have hu := double hd hf hb hs hw hX Subset.rfl he hy (by omega)
  have hi : k*(2*k+X.card) ≤ 2*(k*(W.card+1+Q)+E) := by
    have hq : 2*k+X.card ≤ 2*(W.card+1+Q) := by omega
    linarith only [Nat.mul_le_mul_left k hq,Nat.zero_le E]
  have h₁ := Nat.mul_le_mul_left (k-X.card) hi
  have h₂ := Nat.sub_add_cancel hXk
  linarith only [hu,h₁,congrArg (fun a => a*(k*(W.card+1+Q)+E)) h₂,
    congrArg (fun a => a*k*(2*k+X.card)) h₂]

theorem rest (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n) :
    totalHit (Y.erase c) G t + k^3 ≤ k*(k*(n+Q)+E) := by
  have hcB (S : Block) (hs : S ∈ F) (hl : S.card ≤ Y.card) : c ∈ S := by
    by_contra hn
    exact hh.not_ge ((h.lower S (mem_avoids.mpr ⟨hs,hn⟩)).trans hl)
  have meet (T : Block) (ht : T ∈ F) (S : Block) (hs : S ∈ G) :
      ∃ y ∈ T.erase c, y ∈ S := by
    obtain ⟨y,hy,hy'⟩ := h.good.hits ht (hg hs) (h.good.ne h.many ht)
    exact ⟨y,mem_erase.mpr ⟨by rintro rfl; exact hp S hs hy',hy⟩,hy'⟩
  have hY := (mem_avoids.mp r.misses).1
  have hs (S : Block) (hs : S ∈ G) : S ⊆ (board n).erase c :=
    fun _ hz => mem_erase.mpr ⟨fun he => hp S hs (he ▸ hz),h.inside (hg hs) hz⟩
  have hW : ((board n).erase c).card+1=n := by
    rw [card_erase_add_one h.point,card_board]
  have hi := two_hits hd (h.good.sub hg) (h.inside.sub hg) hs (erase_subset ..)
    (erase_subset_erase c (h.inside hY)) (meet Y hY) (k:=k) (by
      intro x hx
      obtain ⟨T,ht,hn,hl⟩ := r.rest x (mem_erase.mp hx).1
      refine ⟨T.erase c,fun he => hn (mem_erase.mp he).2,?_,fun S hS _ => meet T ht S hS⟩
      rw [card_erase_of_mem (hcB T ht hl)]
      omega) (by rw [card_erase_of_mem (hcB Y hY le_rfl)]; exact hy) (by omega)
  rwa [hW] at hi

theorem rest_scaled (hd : Discount n t Q E) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ k) (hk : 2*k ≤ n)
    (hl : 0 < N) (hn : N ≤ n) (hi : 0 < i) (hi' : i ≤ k) :
    totalHit (Y.erase c) G t*unit ≤ k^2*Descent.scaled N i Q E*n := by
  have hv := rest hd h r hg hp hh hy hk
  apply Descent.normalize (k:=k) _ (le_of_eq (sq k).symm) hl hn hi hi'
  linarith only [hv,Nat.zero_le (k^2)]


variable {Δ : ℕ}

theorem lone_count (h : Witness F n c B) (r : Second F c u Y) (hg : G ⊆ F)
    (hp : ∀ S ∈ G, c ∉ S) (l : Data n k A G a) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ v) (hv : 2*v ≤ n) (hi : 0 < i) (hi' : i ≤ v)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hn' : n ≤ 1319)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ v^2 * Descent.scaled N i (base1319 t) (excess1319 t)*n +
      ShortBound.Hit.cost N M k v t Δ*n^2 := by
  have he := rest_scaled (discount1319 hn' ht ht') h r hg hp hh hy hv (by omega : 0 < N) hn hi hi'
  have hc : c ∈ Y := by
    by_contra h'
    exact hh.not_ge (h.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,h'⟩))
  have hd : (Y.erase c).card ≤ v := by rw [card_erase_of_mem hc]; exact hy
  exact (full l hN hn hM hu hk' (by omega : 0 < v) hd).trans (Nat.add_le_add_right he _)

theorem lone_count_upper {w : ℕ} (h : Witness F n c B) (r : Second F c u Y) (hg : G ⊆ F)
    (hp : ∀ S ∈ G, c ∉ S) (l : Data n k A G a) (hh : Y.card < B.card)
    (hy : Y.card-1 ≤ v) (hv : 2*v ≤ n) (hi : 0 < i) (hi' : i ≤ v) (hw : v ≤ w)
    (hN : 150 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hn' : n ≤ 1319)
    (ht : 2 ≤ t) (ht' : t ≤ 8) (hk' : 3*t ≤ k+1)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    G.card*unit*t ≤ w^2 * Descent.scaled N i (base1319 t) (excess1319 t)*n +
      ShortBound.Hit.cost N M k w t Δ*n^2 := by
  have he := rest_scaled (discount1319 hn' ht ht') h r hg hp hh hy hv (by omega : 0 < N) hn hi hi'
  have hc : c ∈ Y := by
    by_contra h'
    exact hh.not_ge (h.lower _ (mem_avoids.mpr ⟨(mem_avoids.mp r.misses).1,h'⟩))
  have hd : (Y.erase c).card ≤ v := by rw [card_erase_of_mem hc]; exact hy
  exact (full l hN hn hM hu hk' (by omega : 0 < w) (hd.trans hw)).trans
    (Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)))) _)

end PairRay.Hit

end
end Conjectures.Erdos272
