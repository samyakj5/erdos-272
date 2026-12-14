module

public import Conjectures.Erdos272.ChannelRaised

/-! A transferable estimate on clipping through any prescribed pair. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


def Fixed (n t : ℕ) (x y : ℤ) (c : ℕ) : Prop :=
  ∀ {G : Family} {W D : Block}, Good G → Inside n G → (∀ S ∈ G, S ⊆ W) →
    Star G x → Star G y → x ≠ y → x ∈ D ∨ y ∈ D → Hit.totalHit D G t ≤ W.card + c

theorem fallback (n t : ℕ) (x y : ℤ) : Fixed n t x y (DescentArm.fee n t x y) :=
  fun {_ _ _} hf hb hs hx hy he hD => Hit.pair hf hb hs hx hy he hD

theorem exists_fixed (n t : ℕ) (x y : ℤ) : ∃ c, Fixed n t x y c := ⟨_,fallback n t x y⟩

def fee (n t : ℕ) (x y : ℤ) := Nat.find (exists_fixed n t x y)

theorem original (n t : ℕ) (x y : ℤ) : fee n t x y ≤ DescentArm.fee n t x y :=
  Nat.find_min' (exists_fixed n t x y) (fallback n t x y)

theorem hitPair {D : Block} (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) (hD : x ∈ D ∨ y ∈ D) :
    Hit.totalHit D G t ≤ W.card + fee n t x y :=
  (Nat.find_spec (exists_fixed n t x y)) hf hb hs hx hy hne hD

theorem pair (hf : Good G) (hb : Inside n G) (hs : ∀ S ∈ G, S ⊆ W)
    (hx : Star G x) (hy : Star G y) (hne : x ≠ y) :
    massSum G t ≤ W.card + fee n t x y :=
  (sum_le_sum (s:=G) fun S _ => le_raised {x} t S).trans (hitPair hf hb hs hx hy hne (by simp))

theorem fixed_lt {P : Plan} {c : ℕ} (hxy : x < y) (hm : n ≤ m)
    (hP : P.Proves m t (y-x).natAbs c) : Fixed n t x y c := by
  intro G W D hf hb hs hx hy _ hD
  by_cases hg : G.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hg,Hit.totalHit]
  obtain ⟨S,hS⟩ := hg
  have hx' := hb hS (hx hS)
  have hy' := hb hS (hy hS)
  choose! w hw' using (fun T hT => buildRaised hxy (G:=G) (S:=T) hT (hx hT) (hy hT) hD t)
  have hw : ∀ T ∈ G, Row x y t T (w T) := fun T hT => (hw' T hT).row
  let A := occupied G x y
  have h : Ledger m t (y-x).natAbs (fun i => (collect G w i).card)
      (fun q => (classAt A x y q).card) (present G x y) (absent G x y) := by
    refine ⟨fun _ _ hc => chain_bound hf hxy hw hc,?_,?_,fun _ hi => closed hf hxy hi,
      fun _ hi => (individual hf hxy hb hx' hy' hw hi hm).1,
      fun _ hi => (individual hf hxy hb hx' hy' hw hi hm).2⟩
    · intro u
      unfold present
      split <;> omega
    intro u hu
    by_cases hd : u ∈ DescentArm.missing G x y
    · exact (DescentArm.missing_spec hxy hd).2.1
    simp [absent,hd] at hu
  have h₁ := h.bound hP
  have h₂ := resources (G:=G) hxy
  have h₃ := duesRaised hf hxy hw'
  have h₄ := Descent.private_domain hf hs hx hy
  unfold A at h₁
  omega

def Rate (m t g c : ℕ) : Prop :=
  ∀ {n : ℕ} {x y : ℤ}, n ≤ m → (y-x).natAbs = g → fee n t x y ≤ c

theorem Plan.rate {P : Plan} {c : ℕ} (hP : P.Proves m t g c) : Rate m t g c := by
  intro n x y hm hg
  apply Nat.find_min'
  rcases lt_trichotomy x y with h|h|h
  · exact fixed_lt h hm (hg.symm ▸ hP)
  · intro _ _ _ _ _ _ _ _ hn; contradiction
  have hh : (x-y).natAbs=g := by omega
  exact fun {_ _ _} hf hb hs hx hy he hD =>
    fixed_lt h hm (hh.symm ▸ hP) hf hb hs hy hx he.symm hD.symm

theorem backup (hg : 0 < g) : Rate m t g (DescentArm.estimate m t g) := by
  intro n x y hn he
  apply (original ..).trans
  rw [DescentArm.fee,he]
  exact DescentArm.estimate_bound hg hn

end PairRay.Channel

end
end Conjectures.Erdos272
