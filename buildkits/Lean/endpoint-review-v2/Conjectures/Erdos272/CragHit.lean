module

public import Conjectures.Erdos272.DescentHitRest

/-! First hits preserve the elevated charge for a given selection of witness points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Ridge
open scoped Classical
open ShortBound WorstPoint
open Hit (totalHit raised small_mass split_mass)
variable {n t Q E k : ℕ} {x y : ℤ} {F G : Family} {X Y W D : Block}

structure Price (n t Q E : ℕ) where
  fee : ℤ → ℤ → ℕ
  pair : ∀ {G : Family} {W D : Block} {x y : ℤ}, Good G → Inside n G → (∀ S ∈ G, S ⊆ W) →
    Star G x → Star G y → x ≠ y → (x ∈ D ∨ y ∈ D) → totalHit D G t ≤ W.card + fee x y
  sum : ∀ x ∈ board n, ∀ Y ⊆ board n, x ∉ Y → ∑ y ∈ Y, fee x y ≤ Y.card*Q+E

theorem first_hit (hd : Price n t Q E) (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W) (hx : Star G x) (hxD : x ∈ D)
    (hy : Y ⊆ W) (hn : x ∉ Y) (he : ∀ S ∈ G, ∃ y ∈ Y, y ∈ S) :
    2*totalHit D G t + Y.card^2 ≤
      Y.card*(2*W.card+1) + 2*∑ y ∈ Y, hd.fee x y := by
  induction Y using Finset.induction_on generalizing G W with
  | empty => simp [small_mass (D:=D) he]
  | @insert y Y hy' ih =>
    have hyW := hy (mem_insert_self ..)
    have hv : x ≠ y := fun h => hn (h ▸ mem_insert_self y Y)
    have hT := through_sub G y
    have hA := avoids_sub G y
    have hp := hd.pair (D:=D) (hf.sub hT) (hb.sub hT) (fun S hS => hs S (hT hS))
      (hx.sub hT) (star_through G y) hv (Or.inl hxD)
    have hi := ih (W:=W.erase y) (hf.sub hA) (hb.sub hA)
      (fun S hS z hz => mem_erase.mpr ⟨fun h => (mem_avoids.mp hS).2 (h ▸ hz),hs S (hA hS) hz⟩)
      (hx.sub hA)
      (fun z hz => mem_erase.mpr ⟨fun h => hy' (h ▸ hz),hy (mem_insert_of_mem hz)⟩)
      (fun h => hn (mem_insert_of_mem h)) (by
        intro S hS
        obtain ⟨z,hz,hz'⟩ := he S (hA hS)
        exact ⟨z,(mem_insert.mp hz).resolve_left (fun h => (mem_avoids.mp hS).2 (h ▸ hz')),hz'⟩)
    rw [split_mass (D:=D) G y,card_insert_of_notMem hy',sum_insert hy']
    have hw := card_erase_add_one hyW
    linarith only [hi,hp,congrArg (fun a => Y.card*a) hw]

theorem hit (hd : Price n t Q E)
    (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hw : W ⊆ board n) (hx : Star G x) (hxD : x ∈ D) (hx' : x ∈ board n)
    (hn : x ∉ Y) (he : ∀ S ∈ G, ∃ y ∈ Y, y ∈ S)
    (hk : Y.card ≤ k) (hk' : k ≤ W.card) :
    2*totalHit D G t + k^2 ≤ k*(2*W.card+1+2*Q)+2*E := by
  let Z := Y ∩ W
  have hZ : Z ⊆ W := inter_subset_right
  have hY : Z ⊆ Y := inter_subset_left
  have hc := (card_le_card hY).trans hk
  have hh : x ∉ Z := fun h => hn (hY h)
  have hi := first_hit hd hf hb hs hx hxD hZ hh (by
    intro S hS
    obtain ⟨z,hz,hz'⟩ := he S hS
    exact ⟨z,mem_inter.mpr ⟨hz,hs S hS hz'⟩,hz'⟩)
  have hv := hd.sum x hx' Z (hZ.trans hw) hh
  have h₁ : Z.card+k ≤ 2*W.card+1+2*Q := by omega
  have h₅ := Nat.sub_add_cancel hc
  have h₆ := Nat.mul_le_mul_left (k-Z.card) h₁
  linarith only [hv,hi,h₆,congrArg (fun a => a*(2*W.card+1+2*Q)) h₅,
    congrArg (fun a => a*(Z.card+k)) h₅]

theorem double (hd : Price n t Q E)
    (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hw : W ⊆ board n) (hX : X ⊆ W) (hX' : X ⊆ D)
    (he : ∀ S ∈ G, ∃ y ∈ X, y ∈ S)
    (hy : ∀ x ∈ X, ∃ Y : Block, x ∉ Y ∧ Y.card ≤ k ∧ ∀ S ∈ G, x ∈ S → ∃ y ∈ Y, y ∈ S)
    (hk : k + X.card ≤ W.card+1) :
    2*totalHit D G t + X.card*k*(k+X.card) ≤ 2*X.card*(k*(W.card+1+Q)+E) := by
  induction X using Finset.induction_on generalizing G W with
  | empty => simp [small_mass (D:=D) he]
  | @insert x X hx ih =>
    have hxW := hX (mem_insert_self ..)
    have hT := through_sub G x
    have hA := avoids_sub G x
    obtain ⟨Y,hny,hk',hmeet⟩ := hy x (mem_insert_self ..)
    rw [card_insert_of_notMem hx] at hk ⊢
    have hp := hit hd (hf.sub hT) (hb.sub hT) (fun S hS => hs S (hT hS)) hw
      (star_through G x) (hX' (mem_insert_self ..)) (hw hxW) hny
      (fun S hS => hmeet S (hT hS) (mem_through.mp hS).2) hk' (by omega)
    have hw' := card_erase_add_one hxW
    have hi := ih (W:=W.erase x) (hf.sub hA) (hb.sub hA)
      (fun S hS z hz => mem_erase.mpr ⟨fun h => (mem_avoids.mp hS).2 (h ▸ hz),hs S (hA hS) hz⟩)
      ((erase_subset ..).trans hw)
      (fun z hz => mem_erase.mpr ⟨fun h => hx (h ▸ hz),hX (mem_insert_of_mem hz)⟩)
      ((subset_insert ..).trans hX')
      (by
        intro S hS
        obtain ⟨z,hz,hz'⟩ := he S (hA hS)
        exact ⟨z,(mem_insert.mp hz).resolve_left (fun h => (mem_avoids.mp hS).2 (h ▸ hz')),hz'⟩)
      (by
        intro z hz
        obtain ⟨Z,hZ,hZ',hZ''⟩ := hy z (mem_insert_of_mem hz)
        exact ⟨Z,hZ,hZ',fun S hS => hZ'' S (hA hS)⟩) (by omega)
    rw [split_mass (D:=D) G x]
    linarith only [hi,hp,congrArg (fun a => X.card*k*a) hw']

variable {u c : ℤ} {B : Block}

theorem two_hits (hd : Price n t Q E)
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

theorem rest (hd : Price n t Q E) (h : Witness F n c B)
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

end PairRay.Ridge

end
end Conjectures.Erdos272
