module

public import LeanNext.SmallHeightSix

/-! When the second minimum k is strictly smaller than the first,
and the wide alternative fails, regular members of size k have
multiplicity at most two at each point of the first witness. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {S T B Y : Block} {F G : Family} {c u : ℤ}

private theorem drop_step (p : AP S) (q : AP T) (sub : T ⊆ S)
    (many : 4 ≤ S.card) (close : S.card ≤ T.card + 1) :
    step T = step S := by
  have hd := p.line.dvd_of_subset q.line sub (by omega)
  have dv := Int.natCast_dvd_natCast.mpr hd
  have sp := p.line.pos
  have tp := q.line.pos
  have le := Nat.le_of_dvd tp hd
  by_contra no
  have ge := Int.le_of_dvd (show 0 < (step T:ℤ)-step S by omega)
    (dvd_sub dv (dvd_refl (step S:ℤ)))
  have bound := p.line.width_ge (sub (lo_mem q.ne)) (sub (hi_mem q.ne))
  rw [q.line.width] at bound
  have lo := mul_le_mul_of_nonneg_left ge (show 0 ≤ (T.card:ℤ)-1 by omega)
  have size := mul_le_mul_of_nonneg_right (show (S.card:ℤ) ≤ T.card+1 by omega)
    (show 0 ≤ (step S:ℤ) by omega)
  have pos := mul_pos (show 0 < (T.card:ℤ)-2 by omega) (show 0 < (step S:ℤ) by omega)
  linarith only [bound,lo,size,pos]

private theorem starts (p : AP S) (q : AP T) (low : 4 ≤ S.card)
    (same : T.card = S.card) (close : S.card ≤ (S ∩ T).card+1)
    (order : lo S ≤ lo T) :
    step T = step S ∧ lo T ∈ ({lo S,lo S+step S} : Block) := by
  have h := p.inter q (card_pos.mp (show 0 < (S ∩ T).card by omega))
  have d := drop_step p h inter_subset_left low close
  have e := drop_step q h inter_subset_right (by omega) (by omega)
  have cap := h.line.width
  rw [d] at cap
  have bound := p.line.width
  have diff := mul_le_mul_of_nonneg_right
    (show (S.card:ℤ) ≤ (S ∩ T).card+1 by omega)
    (show 0 ≤ (step S:ℤ) by omega)
  have le := lo_le (show lo (S ∩ T) ∈ T from (mem_inter.mp (lo_mem h.ne)).2)
  have right := le_hi (show hi (S ∩ T) ∈ S from (mem_inter.mp (hi_mem h.ne)).1)
  have upper : lo T ≤ lo S + step S := by linarith only [bound,cap,diff,le,right]
  refine ⟨e.symm.trans d,?_⟩
  rw [mem_insert,mem_singleton]
  rcases eq_or_lt_of_le order with eq|lt
  · exact .inl eq.symm
  have dist := p.line.divides (lo_mem p.ne) (mem_inter.mp (lo_mem h.ne)).1
  have dist' := q.line.divides (lo_mem q.ne) (mem_inter.mp (lo_mem h.ne)).2
  rw [e.symm.trans d] at dist'
  have lower := Int.le_of_dvd (show 0 < lo T - lo S by omega)
    (show (step S:ℤ) ∣ lo T - lo S by simpa using dvd_sub dist dist')
  exact .inr (by omega)

theorem two_starts (allAP : ∀ S ∈ G, AP S) (size : ∀ S ∈ G, S.card = k)
    (low : 4 ≤ k) (meet : ∀ S ∈ G, ∀ T ∈ G, k ≤ (S ∩ T).card+1) :
    G.card ≤ 2 := by
  by_cases live : G.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp live,card_empty]; decide
  obtain ⟨S,hs,minimal⟩ := exists_min_image G lo live
  have facts (T : Block) (ht : T ∈ G) := starts (allAP _ hs) (allAP _ ht)
    (low.trans_eq (size _ hs).symm) ((size _ ht).trans (size _ hs).symm)
    ((size _ hs).le.trans (meet _ hs _ ht)) (minimal T ht)
  have count : ({lo S,lo S+step S} : Block).card ≤ 2 :=
    (card_insert_le ..).trans (by rw [card_singleton])
  refine le_trans (count_inj lo (fun T ht => (facts T ht).2) ?_) count
  intro T ht U hu eq
  have line := (allAP _ ht).line
  rw [(facts T ht).1] at line
  have line' := (allAP _ hu).line
  rw [(facts U hu).1] at line'
  have one := line.width
  have two := line'.width
  rw [size _ ht] at one
  rw [size _ hu] at two
  exact line.ext line' eq (by omega)

theorem short_count (w : Witness F n c B) (r : Second F c u Y)
    (lt : Y.card < B.card) (low : 4 ≤ Y.card) (room : 2*Y.card ≤ n)
    (notwide : ¬WorstPoint.Gram.Wide F n Y.card) :
    (smallProgressions F (Y.card+1)).card ≤ 2*B.card := by
  let G := smallProgressions F (Y.card+1)
  have sub : G ⊆ F := (filter_subset ..).trans (regular_sub _)
  have large := ((WorstPoint.Gram.split w r low room).resolve_left notwide).large
  have size (S : Block) (hs : S ∈ G) : S.card = Y.card := by
    have := large S (sub hs)
    have := (mem_filter.mp hs).2
    omega
  have star : Star G c := by
    intro S hs
    by_contra out
    exact lt.not_ge ((w.lower S (mem_avoids.mpr ⟨sub hs,out⟩)).trans_eq (size S hs))
  have allAP (S : Block) (hs : S ∈ G) := (mem_regular.mp (mem_filter.mp hs).1).2.1
  rw [mul_comm]
  refine count_cover_le (through G) ?_ 2 ?_
  swap
  · intro x hx
    have xc : x ≠ c := fun eq => (mem_avoids.mp w.misses).2 (eq ▸ hx)
    refine two_starts (fun S hs => allAP S (through_sub G x hs))
      (fun S hs => size S (through_sub G x hs)) low ?_
    intro S hs T ht
    have hS := through_sub G x hs
    have hT := through_sub G x ht
    have both : ({x,c} : Block) ⊆ S ∩ T := by
      intro z hz
      rw [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_inter.mpr ⟨(mem_through.mp hs).2,(mem_through.mp ht).2⟩
      exact mem_inter.mpr ⟨star hS,star hT⟩
    have two : 2 ≤ (S ∩ T).card := by
      have := card_le_card both
      simpa only [card_pair xc] using this
    by_contra! no
    exact notwide (WorstPoint.Gram.extract w (sub hS) (sub hT) (size T hT) room
      (by omega) (.inr ⟨size S hS,two⟩))
  intro S hs
  have hb := (mem_avoids.mp w.misses).1
  obtain ⟨x,hx,sx⟩ := w.good.hits hb (sub hs) (w.good.ne w.many hb)
  exact ⟨x,hx,mem_through.mpr ⟨hs,sx⟩⟩

theorem short_cap (w : Witness F n c B) (r : Second F c u Y)
    (lt : Y.card < B.card) (low : 4 ≤ Y.card) (room : 2*Y.card ≤ n)
    (notwide : ¬WorstPoint.Gram.Wide F n Y.card) :
    4*(regular F).card + Holes.deficit n (ordinary F) ≤
      WorstPoint.Gram.base n (Y.card+1) + 8*B.card := by
  obtain ⟨a,ha⟩ := w.data
  have hc := ha.atlas.eq
  have hs := regular_split w (show 2 ≤ Y.card+1 by omega)
  have hv := short_count w r lt low room notwide
  have ht := sum_le_sum (s:=Icc 2 ((n-1)/(Y.card+1-1)))
    (fun d hd => step_capacity w (show 2 ≤ Y.card+1 by omega)
      (show 0 < d by have := (mem_Icc.mp hd).1; omega))
  rw [← mul_sum,← cap_eq] at ht
  unfold WorstPoint.Gram.base
  omega

end
end Conjectures.Erdos272.Middle.SmallHeight
