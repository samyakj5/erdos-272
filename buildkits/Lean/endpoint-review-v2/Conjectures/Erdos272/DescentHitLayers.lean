module

public import Conjectures.Erdos272.DescentHitPair

/-! First hits preserve the elevated charge for a given selection of witness points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm
variable {n t Q E k : ℕ} {x y : ℤ} {F G : Family} {X Y W D : Block}

theorem split_mass (G : Family) (x : ℤ) (t : ℕ) :
    totalHit D G t = totalHit D (through G x) t + totalHit D (avoids G x) t :=
  (sum_filter_add_sum_filter_not G (fun S => x ∈ S) (raised D t)).symm

theorem small_mass (he : ∀ S ∈ G, ∃ y ∈ (∅ : Block), y ∈ S) (t : ℕ) : totalHit D G t = 0 := by
  have hg : G = ∅ := eq_empty_iff_forall_notMem.mpr (fun S hS => by simpa using he S hS)
  simp [totalHit,hg]

theorem first_hit (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W) (hx : Star G x) (hxD : x ∈ D)
    (hy : Y ⊆ W) (hn : x ∉ Y) (he : ∀ S ∈ G, ∃ y ∈ Y, y ∈ S) (t : ℕ) :
    2*totalHit D G t + Y.card^2 ≤
      Y.card*(2*W.card+1) + 2*∑ y ∈ Y, fee n t x y := by
  induction Y using Finset.induction_on generalizing G W with
  | empty => simp [small_mass (D:=D) he]
  | @insert y Y hy' ih =>
    have hyW := hy (mem_insert_self ..)
    have hv : x ≠ y := fun h => hn (h ▸ mem_insert_self y Y)
    have hT := through_sub G y
    have hA := avoids_sub G y
    have hp := pair (t:=t) (hf.sub hT) (hb.sub hT) (fun S hS => hs S (hT hS))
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

theorem hit (hd : Discount n t Q E)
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
  have hi := first_hit hf hb hs hx hxD hZ hh (by
    intro S hS
    obtain ⟨z,hz,hz'⟩ := he S hS
    exact ⟨z,mem_inter.mpr ⟨hz,hs S hS hz'⟩,hz'⟩) t
  have hv := hd x hx' Z (hZ.trans hw) hh
  have h₁ : Z.card+k ≤ 2*W.card+1+2*Q := by omega
  have h₅ := Nat.sub_add_cancel hc
  have h₆ := Nat.mul_le_mul_left (k-Z.card) h₁
  linarith only [hv,hi,h₆,congrArg (fun a => a*(2*W.card+1+2*Q)) h₅,
    congrArg (fun a => a*(Z.card+k)) h₅]

theorem double (hd : Discount n t Q E)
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

end PairRay.Hit

end
end Conjectures.Erdos272
