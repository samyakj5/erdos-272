module

public import Conjectures.Erdos272.ReserveGridModuli

/-! A purely blocked crooked set and the supports of its nonzero offsets. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {c : ℤ} {i j : ℕ} {e : Pair}

open scoped Classical

def Supports (B : Finset ℕ) (c x y : ℤ) : Prop :=
  ∃ m ∈ B, (m:ℤ) ∣ x-c ∧ (m:ℤ) ∣ y-c

def PureBlocked (B : Finset ℕ) (c : ℤ) (S : Block) : Prop :=
  ∀ e, Free S c e → Blocked B (spanStep c e)

def Complete (B : Finset ℕ) (c : ℤ) (S : Block) : Prop :=
  ∀ x ∈ S, x ≠ c → ∀ y ∈ S, y ≠ c → Supports B c x y

theorem blocked_iff : Blocked B (spanStep c e) ↔ Supports B c e.1 e.2 := by
  constructor
  · rintro ⟨m,hm,hd⟩
    have h := Int.natCast_dvd_natCast.mpr hd
    exact ⟨m,hm,dvd_trans h (Int.gcd_dvd_left _ _),dvd_trans h (Int.gcd_dvd_right _ _)⟩
  · rintro ⟨m,hm,hx,hy⟩
    exact ⟨m,hm,Int.dvd_gcd hx hy⟩

theorem PureBlocked.support (h : PureBlocked B c S) (hc : c ∈ S)
    (hx : x ∈ S) (xn : x ≠ c) (hy : y ∈ S) (yn : y ≠ c)
    (hn : ¬ Spans S c x y) : Supports B c x y := by
  obtain ⟨he,hs⟩ := sort_private hc hx hy xn yn hn
  have hh := blocked_iff.mp (h _ ⟨he,hs⟩)
  rcases le_total x y with l|l
  · simpa only [tie,min_eq_left l,max_eq_right l] using hh
  · simp only [tie,min_eq_right l,max_eq_left l] at hh
    obtain ⟨m,hm,h1,h2⟩ := hh
    exact ⟨m,hm,h2,h1⟩

theorem nearest_step (_hx : x ∈ S) (xn : x ≠ c)
    (hmin : ∀ z ∈ S, z ≠ c → (x-c).natAbs ≤ (z-c).natAbs)
    (hsp : Spans S c x y) :
    ∃ T ⊆ S, Line T (x-c).natAbs ∧ c ∈ T ∧ y ∈ T := by
  obtain ⟨T,s,⟨d,L⟩,ct,xt,yt⟩ := hsp
  obtain ⟨z,zt,hz⟩ := L.neighbour ct xt xn
  have hpos := L.pos
  have h1 := hmin z (s zt) (by omega)
  have h2 := Nat.le_of_dvd (show 0 < (x-c).natAbs by omega)
    (Int.natCast_dvd.mp (L.divides ct xt))
  have he : d = (x-c).natAbs := by omega
  exact ⟨T,s,he ▸ L,ct,yt⟩

theorem PureBlocked.each (h : PureBlocked B c S) (hc : c ∈ S)
    (hn : ¬ AP S) (hy : y ∈ S) (yn : y ≠ c) : ∃ i ∈ B, (i:ℤ) ∣ y-c := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image (S.erase c) (fun z => (z-c).natAbs)
    ⟨y,mem_erase.mpr ⟨yn,hy⟩⟩
  obtain ⟨xn,xs⟩ := mem_erase.mp hx
  have hm := fun z hz hz' => hmin z (mem_erase.mpr ⟨hz',hz⟩)
  have he : ∃ i ∈ B, (i:ℤ) ∣ x-c := by
    by_contra hbad
    apply hn
    apply (line_of_centre (show 0 < (x-c).natAbs by omega) hc _).ap
    intro z hz zn
    apply nearest_step xs xn hm
    by_contra hsp
    obtain ⟨i,hi,hd,-⟩ := h.support hc xs xn hz zn hsp
    exact hbad ⟨i,hi,hd⟩
  obtain ⟨i,hi,hd⟩ := he
  by_cases hsp : Spans S c x y
  · obtain ⟨T,-,L,ct,yt⟩ := nearest_step xs xn hm hsp
    exact ⟨i,hi,dvd_trans (Int.natCast_dvd_natCast.mpr (Int.natCast_dvd.mp hd)) (L.divides ct yt)⟩
  · obtain ⟨j,hj,-,hd⟩ := h.support hc xs xn hy yn hsp
    exact ⟨j,hj,hd⟩

theorem PureBlocked.complete (h : PureBlocked B c S) (hc : c ∈ S)
    (hn : ¬ AP S) : Complete B c S := by
  intro x hx xn y hy yn
  by_cases hsp : Spans S c x y
  · obtain ⟨T,s,⟨d,L⟩,ct,xt,yt⟩ := hsp
    obtain ⟨z,hz,hz'⟩ := L.neighbour ct xt xn
    have := L.pos
    obtain ⟨i,hi,id⟩ := h.each hc hn (s hz) (by omega)
    rw [Int.natCast_dvd,hz'] at id
    exact ⟨i,hi,dvd_trans (Int.natCast_dvd_natCast.mpr id) (L.divides ct xt),
      dvd_trans (Int.natCast_dvd_natCast.mpr id) (L.divides ct yt)⟩
  exact h.support hc hx xn hy yn hsp

end ReserveGrid

end
end Conjectures.Erdos272
