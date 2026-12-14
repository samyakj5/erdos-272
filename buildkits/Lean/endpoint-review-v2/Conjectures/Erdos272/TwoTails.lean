module

public import Conjectures.Erdos272.ThinLabels

/-! Fringe labels force missing gaps even across the union of every interval containing them. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes
variable {a u v : ℤ} {L : ℕ}

theorem SameGrid.sub (h : SameGrid S d) (ht : T ⊆ S) : SameGrid T d :=
  fun _ _ hx hy => h (ht hx) (ht hy)

theorem two_tails (hg : SameGrid T d) (hs : T ⊆ S) (hd : 0 < d)
    (hl : Solid (S.filter (· ≤ a))) (hr : Solid (S.filter (fun x => ¬ x ≤ a))) :
    T.card*d ≤ S.card+2*d := by
  have h₁ := count_residue hl (hg.sub (filter_subset (· ≤ a) T))
    (filter_subset_filter (· ≤ a) hs) hd
  have h₂ := count_residue hr (hg.sub (filter_subset (fun x => ¬ x ≤ a) T))
    (filter_subset_filter (fun x => ¬ x ≤ a) hs) hd
  have h := Nat.add_le_add h₁ h₂
  rw [← add_mul,card_filter_add_card_filter_not,add_add_add_comm,card_filter_add_card_filter_not] at h
  omega

theorem Atlas.per_grid (h : Atlas n A a) (hg : SameGrid T d) (hd : 0 < d)
    (hs : T ⊆ allowed n A L) :
    T.card*d ≤ (allowed n A L).card + 2*d := by
  apply two_tails (a:=a) hg hs hd
  · intro x y z hx hy h₁ h₂
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have hz := solid_board n (mem_allowed.mp hx).1 (mem_allowed.mp hy).1 h₁ h₂
    exact mem_filter.mpr ⟨h.left hy hl hz h₂,h₂.trans hl⟩
  intro x y z hx hy h₁ h₂
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  have hz := solid_board n (mem_allowed.mp hx).1 (mem_allowed.mp hy).1 h₁ h₂
  exact mem_filter.mpr ⟨h.right hx (by omega) hz h₁,by omega⟩

theorem uncovered_tails (hg : SameGrid T d) (hd : 0 < d) (hs : T ⊆ away n A x)
    (hl : ∀ I ∈ A, Line I 1) : T.card*d ≤ (away n A x).card+2*d := by
  apply two_tails (a:=x) hg hs hd
  · intro y w z hy hw hyz hzw
    obtain ⟨hy,_⟩ := mem_filter.mp hy
    obtain ⟨hw,h₁⟩ := mem_filter.mp hw
    obtain ⟨hw,hb⟩ := mem_away.mp hw
    have hz := solid_board n (mem_away.mp hy).1 hw hyz hzw
    exact mem_filter.mpr ⟨mem_away.mpr ⟨hz,fun I hi hx hz =>
      hb I hi hx (segment (hl I hi) hz hx hzw h₁)⟩,hzw.trans h₁⟩
  intro y w z hy hw hyz hzw
  obtain ⟨hy,h₁⟩ := mem_filter.mp hy
  obtain ⟨hw,_⟩ := mem_filter.mp hw
  obtain ⟨hy,hb⟩ := mem_away.mp hy
  have hz := solid_board n hy (mem_away.mp hw).1 hyz hzw
  exact mem_filter.mpr ⟨mem_away.mpr ⟨hz,fun I hi hx hz =>
    hb I hi hx (segment (hl I hi) hx hz (by omega) hyz)⟩,by omega⟩

theorem pay_gap {P : Block} (hf : Good F) (hs : S ∈ F) (hn : ¬ AP S)
    (hp : Longest S P) (hd : Line P d) (hz : z ∈ S \ P)
    (hx : x ∈ P) (hy : x+d ∈ P) (hi : T ∈ F) (ht : Line T 1)
    (htx : x ∈ T) (hty : x+d ∈ T) (htz : z ∈ T) :
    ∃ w ∈ S \ P, x < w ∧ w < x+d := by
  have hne : S ≠ T := by rintro rfl; exact hn ht.ap
  obtain ⟨e,he⟩ := hf hs hi hne
  have hh : x ∈ S ∩ T := mem_inter.mpr ⟨hp.sub hx,htx⟩
  have hh' : x+d ∈ S ∩ T := mem_inter.mpr ⟨hp.sub hy,hty⟩
  have h₀ : (e:ℤ) ∣ d := by simpa using he.divides hh hh'
  have hl : e < d := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd hd.pos (Int.natCast_dvd_natCast.mp h₀)) with eq|lt
    · subst e
      exact ((mem_sdiff.mp hz).2 (hp.no_extend hd he inter_subset_left hx hh
        (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,htz⟩))).elim
    exact lt
  have h₁ := he.pos
  have h₂ := he.next hh hh' (by omega)
  refine ⟨x+e,mem_sdiff.mpr ⟨(mem_inter.mp h₂).1,?_⟩,by omega,by omega⟩
  intro h
  have := hd.sep hx h (by omega)
  omega


theorem outside_pair {P : Block} (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hl : ∀ I ∈ A, Line I 1) (hs : S ∈ F) (hn : ¬ AP S)
    (hp : Longest S P) (hd : Line P d) (hz : z ∈ S \ P)
    (hx : x ∈ P \ away n A z) (hy : y ∈ P \ away n A z) (hlt : x < y) :
    ∃ w ∈ S \ P, x < w ∧ w < x+d := by
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  have hp' := hd.next hx hy hlt
  have ha' := hd.sep hx hy hlt
  have hd' := hd.pos
  by_cases h : z ≤ x
  · have hq : ¬ Blank A z y := fun hh => hy' (mem_away.mpr ⟨hb hs (hp.sub hy),hh⟩)
    unfold Blank at hq
    push Not at hq
    obtain ⟨I,hI,hzI,hyI⟩ := hq
    exact pay_gap hf hs hn hp hd hz hx hp' (ha hI) (hl I hI)
      (segment (hl I hI) hzI hyI h hlt.le) (segment (hl I hI) hzI hyI (by omega) (by omega)) hzI
  by_cases h' : x+d ≤ z
  · have hq : ¬ Blank A z x := fun hh => hx' (mem_away.mpr ⟨hb hs (hp.sub hx),hh⟩)
    unfold Blank at hq
    push Not at hq
    obtain ⟨I,hI,hzI,hxI⟩ := hq
    exact pay_gap hf hs hn hp hd hz hx hp' (ha hI) (hl I hI) hxI
      (segment (hl I hI) hxI hzI (by omega) h') hzI
  exact ⟨z,hz,by omega,by omega⟩

theorem outside_card {P : Block} (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hl : ∀ I ∈ A, Line I 1) (hs : S ∈ F) (hn : ¬ AP S)
    (hp : Longest S P) (hd : Line P d) (hz : z ∈ S \ P) :
    (P \ away n A z).card ≤ (S \ P).card + 1 := by
  let Q := P \ away n A z
  have ht : (Q.erase (hi Q)).card ≤ (S \ P).card := by
    apply count_cert (fun x w : ℤ => x < w ∧ w < x+d)
    · intro x hx
      obtain ⟨he,hx⟩ := mem_erase.mp hx
      exact outside_pair hf hb ha hl hs hn hp hd hz hx (hi_mem ⟨_,hx⟩)
        (lt_of_le_of_ne (le_hi hx) he)
    intro x hx y hy w _ h₁ h₂
    have hu : x ∈ P := (mem_sdiff.mp (mem_erase.mp hx).2).1
    have hv : y ∈ P := (mem_sdiff.mp (mem_erase.mp hy).2).1
    rcases lt_trichotomy x y with h|h|h
    · have := hd.sep hu hv h; omega
    · exact h
    have := hd.sep hv hu h; omega
  rw [card_erase_eq_ite] at ht
  change Q.card ≤ _
  split at ht <;> omega

theorem allowed_label (hf : Good F) (hb : Inside n F)
    (ha : A ⊆ F) (hl : ∀ I ∈ A, Line I 1) (hs : S ∈ F) (hn : ¬ AP S)
    (hd : Line (core S) d) (hz : z ∈ fringe S)
    (hk : k ≤ S.card) (he : (fringe S).card ≤ s) :
    z ∈ allowed n A ((k-2*s-3)*d) := by
  have hz' : z ∈ S := (mem_sdiff.mp hz).1
  refine mem_allowed.mpr ⟨hb hs hz',?_⟩
  have hs' := core_longest (show S.Nonempty from ⟨_,hz'⟩)
  have hu := outside_card hf hb ha hl hs hn hs' hd hz
  change _ ≤ (fringe S).card + 1 at hu
  have hi := card_sdiff_add_card_inter (core S) (away n A z)
  have hp : k-2*s-3+2 ≤ (core S ∩ away n A z).card ∨ k-2*s-3 = 0 := by
    have := core_card S
    omega
  rcases hp with hp|hp
  · have hh : SameGrid (core S) d := fun _ _ => hd.divides
    have hw := uncovered_tails (hh.sub (inter_subset_left (s₂:=away n A z))) hd.pos
      inter_subset_right hl
    have := (Nat.mul_le_mul_right d hp).trans hw
    rw [add_mul] at this
    omega
  simp [hp]

end Holes

end
end Conjectures.Erdos272
