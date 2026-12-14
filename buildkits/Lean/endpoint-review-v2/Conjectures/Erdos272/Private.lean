module

public import Conjectures.Erdos272.Basic

/-! Unspanned triples and the private-pair lemma. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


/-- The three points lie together in some progression contained in S. -/
def Spans (S : Block) (a b c : ℤ) : Prop :=
  ∃ T ⊆ S, AP T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T

theorem AP.spans (h : AP S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    Spans S a b c := ⟨S,Subset.rfl,h,ha,hb,hc⟩

theorem Spans.mono (h : Spans S a b c) (hs : S ⊆ T) : Spans T a b c := by
  obtain ⟨U,hu,rest⟩ := h
  exact ⟨U,Subset.trans hu hs,rest⟩

theorem Spans.flip (h : Spans S a b c) : Spans S a c b := by
  obtain ⟨T,ht,hp,ha,hb,hc⟩ := h
  exact ⟨T,ht,hp,ha,hc,hb⟩

theorem Spans.swap (h : Spans S a b c) : Spans S b a c := by
  obtain ⟨T,ht,hp,ha,hb,hc⟩ := h
  exact ⟨T,ht,hp,hb,ha,hc⟩

theorem Spans.restrict (h : Spans S a b c) (hu : AP U) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) : Spans (S ∩ U) a b c := by
  obtain ⟨T,ht,hp,ta,tb,tc⟩ := h
  have k : a ∈ T ∩ U := mem_inter.mpr ⟨ta,ha⟩
  exact ⟨T ∩ U,inter_subset_inter ht Subset.rfl,hp.inter hu ⟨_,k⟩,k,
    mem_inter.mpr ⟨tb,hb⟩,mem_inter.mpr ⟨tc,hc⟩⟩

theorem Good.unique (h : Good F) (hs : S ∈ F) (ht : T ∈ F)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (kta : a ∈ T) (ktb : b ∈ T) (ktc : c ∈ T)
    (hn : ¬ Spans S a b c) : S = T := by
  by_contra hne
  exact hn ⟨S ∩ T,inter_subset_left,h hs ht hne,mem_inter.mpr ⟨ha,kta⟩,
    mem_inter.mpr ⟨hb,ktb⟩,mem_inter.mpr ⟨hc,ktc⟩⟩

theorem span_repeat (hc : c ∈ S) (hx : x ∈ S) : Spans S c x x := by
  have s : ({c,x} : Block) ⊆ S := insert_subset hc (singleton_subset_iff.mpr hx)
  have h : ({c,x} : Block).card ≤ 2 := by
    by_cases he : c = x <;> simp [he]
  exact ⟨{c,x},s,small_ap (by simp) h,by simp⟩

/-- If each point can be reached from c on the same filled grid, all of S is a line. -/
theorem line_of_centre (hd : d > 0) (hc : c ∈ S)
    (all : ∀ x ∈ S, x ≠ c → ∃ T ⊆ S, Line T d ∧ c ∈ T ∧ x ∈ T) :
    Line S d := by
  have mult : ∀ x ∈ S, (d : ℤ) ∣ x - c := by
    intro x hx
    by_cases h : x = c
    · simp [h]
    obtain ⟨T,_,ht,k,q⟩ := all x hx h
    exact ht.divides k q
  refine ⟨hd,⟨_,hc⟩,?_,?_⟩
  · intro x y hx hy
    simpa using dvd_sub (mult y hy) (mult x hx)
  intro x y z hx hy h1 h2 h3
  have dz : (d : ℤ) ∣ z - c := by simpa using dvd_add h3 (mult x hx)
  rcases lt_trichotomy z c with zl|rfl|zr
  · obtain ⟨T,ts,t,ct,xt⟩ := all x hx (by omega)
    exact ts (t.fills xt ct h1 zl.le h3)
  · exact hc
  · obtain ⟨T,ts,t,ct,yt⟩ := all y hy (by omega)
    exact ts (t.fills ct yt zr.le h2 dz)

theorem Line.neighbour (h : Line S d) (hc : c ∈ S) (hx : x ∈ S) (hne : x ≠ c) :
    ∃ z ∈ S, (z-c).natAbs = d := by
  rcases lt_or_gt_of_ne hne with hl|hr
  · exact ⟨c-d,h.prev hx hc hl,by omega⟩
  · exact ⟨c+d,h.next hc hx hr,by omega⟩

theorem ap_of_spans (hc : c ∈ S)
    (all : ∀ x ∈ S, x ≠ c → ∀ y ∈ S, y ≠ c → x ≠ y → Spans S c x y) : AP S := by
  by_cases h : (S.erase c).Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image _ (fun x : ℤ => (x-c).natAbs) h
    obtain ⟨xn,xs⟩ := mem_erase.mp hx
    have hp : 0 < (x-c).natAbs := by omega
    refine ⟨_,line_of_centre hp hc ?_⟩
    intro y hy yn
    have s : Spans S c x y := by
      by_cases xy : x = y
      · exact xy ▸ span_repeat hc xs
      · exact all x xs xn y hy yn xy
    obtain ⟨T,ts,⟨d,ht⟩,ct,xt,yt⟩ := s
    obtain ⟨z,hz,hz'⟩ := ht.neighbour ct xt xn
    have hle := hmin z (mem_erase.mpr ⟨by have := ht.pos; omega,ts hz⟩)
    have hge := Nat.le_of_dvd hp (Int.natCast_dvd.mp (ht.divides ct xt))
    have eq : (x-c).natAbs = d := by omega
    exact ⟨T,ts,eq.symm ▸ ht,ct,yt⟩
  · have k := card_erase_of_mem hc
    have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    exact small_ap ⟨c,hc⟩ (by omega)

theorem private_pair (hc : c ∈ S) (h : ¬ AP S) :
    ∃ x ∈ S, x ≠ c ∧ ∃ y ∈ S, y ≠ c ∧ x < y ∧ ¬ Spans S c x y := by
  by_contra! H
  apply h
  apply ap_of_spans hc
  intro x hx hxc y hy hyc hxy
  rcases lt_or_gt_of_ne hxy with k|k
  · exact H x hx hxc y hy hyc k
  · exact (H y hy hyc x hx hxc k).flip

end
end Conjectures.Erdos272
