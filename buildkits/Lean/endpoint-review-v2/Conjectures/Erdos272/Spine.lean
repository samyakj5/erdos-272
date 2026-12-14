module

public import Conjectures.Erdos272.Trace

/-! A longest progression in a member and maximal filled grids through a point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {P Q : Block}
open scoped Classical

structure Longest (S P : Block) : Prop where
  sub : P ⊆ S
  ap : AP P
  longest : ∀ ⦃T⦄, T ⊆ S → AP T → T.card ≤ P.card

theorem exists_longest (hs : S.Nonempty) : ∃ P, Longest S P := by
  obtain ⟨x,hx⟩ := hs
  let A := S.powerset.filter AP
  have ha : A.Nonempty := ⟨{x},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),small_ap (by simp) (by simp)⟩⟩
  obtain ⟨P,hp,h⟩ := exists_max_image A card ha
  exact ⟨P,mem_powerset.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2,
    fun T ht ht' => h T (mem_filter.mpr ⟨mem_powerset.mpr ht,ht'⟩)⟩

def core (S : Block) : Block :=
  if h : S.Nonempty then (exists_longest h).choose else ∅

def fringe (S : Block) := S \ core S

theorem core_longest (hs : S.Nonempty) : Longest S (core S) := by
  rw [core,dite_eq_left hs]; exact (exists_longest hs).choose_spec

theorem core_sub (S : Block) : core S ⊆ S := by
  by_cases h : S.Nonempty
  · exact (core_longest h).sub
  simp [core,h]

theorem core_card (S : Block) : (core S).card + (fringe S).card = S.card := by
  rw [add_comm,fringe,card_sdiff_add_card_eq_card (core_sub S)]

theorem fringe_ne (hs : S.Nonempty) (ha : ¬ AP S) : (fringe S).Nonempty := by
  have h := core_longest hs
  apply sdiff_nonempty.mpr
  intro h'
  exact ha ((Subset.antisymm h.sub h') ▸ h.ap)

theorem Line.join (hp : Line P d) (hq : Line Q d) (hx : x ∈ P) (hy : x ∈ Q) :
    Line (P ∪ Q) d := by
  apply line_of_centre hp.pos (mem_union_left _ hx)
  intro y h _
  rcases mem_union.mp h with h|h
  · exact ⟨P,subset_union_left,hp,hx,h⟩
  exact ⟨Q,subset_union_right,hq,hy,h⟩

theorem Longest.no_extend (h : Longest S P) (hp : Line P d) (hq : Line Q d)
    (hq' : Q ⊆ S) (hx : x ∈ P) (hy : x ∈ Q) : Q ⊆ P := by
  have hk := h.longest (union_subset h.sub hq') (hp.join hq hx hy).ap
  calc
    Q ⊆ P ∪ Q := subset_union_right
    _ = P := (eq_of_subset_of_card_le subset_union_left hk).symm

def reachable (S : Block) (x : ℤ) (d : ℕ) : Block :=
  S.filter (fun y => joins S x y d)

theorem reachable_max (h : Longest S P) (hd : 0 < d) (hx : x ∈ S) :
    (reachable S x d).card ≤ P.card := by
  have hu : reachable S x d ⊆ S := filter_subset ..
  have hx' : x ∈ reachable S x d := by
    have hh : Line {x} d := by
      refine ⟨hd,by simp,?_,?_⟩
      · simp
      intro y z w hy hz h1 h2 _
      simp only [mem_singleton] at hy hz ⊢
      omega
    exact mem_filter.mpr ⟨hx,{x},singleton_subset_iff.mpr hx,hh,by simp⟩
  apply h.longest hu
  apply Line.ap (d := d)
  apply line_of_centre hd hx'
  intro y hy _
  obtain ⟨_,T,ht,ht',ha,hb⟩ := mem_filter.mp hy
  exact ⟨T,fun z hz => mem_filter.mpr ⟨ht hz,T,ht,ht',ha,hz⟩,ht',ha,hb⟩

theorem reachable_many (h : Longest S P) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hb : S ⊆ board n) (hn : Size n t) :
    (S.filter (Spans S x y)).card ≤ t*P.card := by
  have hxy' : 0 < (y-x).natAbs ∧ (y-x).natAbs ≤ n := by
    have := mem_board.mp (hb hx)
    have := mem_board.mp (hb hy)
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ (hn.tau _ hxy'.2))
  apply count_cover_le (reachable S x)
  · intro z hz
    obtain ⟨hz,T,ht,⟨d,hd⟩,tx,ty,tz⟩ := mem_filter.mp hz
    exact ⟨d,Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (hd.divides tx ty),hxy'.1.ne'⟩,
      mem_filter.mpr ⟨hz,T,ht,hd,tx,tz⟩⟩
  · exact fun _ hd => reachable_max h (Nat.pos_of_mem_divisors hd) hx

/-- Count points in an interval that are all in one residue. -/
theorem residue_width (hd : 0 < d) (h : ∀ x ∈ S, ∀ y ∈ S, (d:ℤ) ∣ y-x)
    (hs : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hab : a ≤ b) :
    ((S.card : ℤ)-1)*d ≤ b-a := by
  by_cases hm : S.Nonempty
  · let f := fun x => idx (lo S) d x
    have sub : ∀ x ∈ S, f x ∈ Icc 0 (f (hi S)) := by
      intro x hx
      have hx' : pix (lo S) d (f x) = x := pix_idx (h _ (lo_mem hm) x hx)
      have hh : pix (lo S) d (f (hi S)) = hi S := pix_idx (h _ (lo_mem hm) _ (hi_mem hm))
      rw [mem_Icc,← pix_le (c := lo S) hd,← pix_le (c := lo S) (x := f x) hd,pix_zero,hx',hh]
      exact ⟨lo_le hx,le_hi hx⟩
    have hc := count_inj f sub (by
      intro x hx y hy he
      have h1 : pix (lo S) d (f x) = x := pix_idx (h _ (lo_mem hm) x hx)
      have h2 : pix (lo S) d (f y) = y := pix_idx (h _ (lo_mem hm) y hy)
      exact h1.symm.trans ((congrArg (pix (lo S) d) he).trans h2))
    rw [Int.card_Icc] at hc
    have hh : pix (lo S) d (f (hi S)) = hi S := pix_idx (h _ (lo_mem hm) _ (hi_mem hm))
    have lo' := hs _ (lo_mem hm)
    have hi' := hs _ (hi_mem hm)
    have := card_pos.mpr hm
    have hc' : (S.card:ℤ)-1 ≤ f (hi S) := by omega
    unfold pix at hh
    have := mul_le_mul_of_nonneg_right hc' (Int.natCast_nonneg d)
    linarith
  rw [not_nonempty_iff_eq_empty.mp hm,card_empty]
  simp only [Nat.cast_zero,zero_sub,neg_mul,one_mul]
  omega

def residue (n : ℕ) (d : ℕ) (c : ℤ) : Block := (board n).filter fun x => (d:ℤ) ∣ x-c

theorem residue_count (n : ℕ) (hd : 0 < d) (c : ℤ) : (residue n d c).card ≤ n/d+1 := by
  have h := residue_width (S := residue n d c) (a := 0) (b := n) hd
    (by
      intro x hx y hy
      simpa using dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2)
    (by
      intro x hx
      have := mem_board.mp (mem_filter.mp hx).1
      omega) (by omega)
  by_cases hc : 1 ≤ (residue n d c).card
  · have hp : ((residue n d c).card-1)*d ≤ n := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul,Nat.cast_sub hc,Nat.cast_one]
      simpa using h
    have := (Nat.le_div_iff_mul_le hd).mpr hp
    omega
  exact (show (residue n d c).card ≤ 1 by omega).trans (Nat.succ_pos _)

end
end Conjectures.Erdos272
