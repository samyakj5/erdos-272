module

public import LeanNext.GramBridgePool
public import LeanNext.HeightSixteenLabels
public import LeanNext.LargeHeightTwo

/-!
Local prices at m = 15 in Proposition lg:high of paper/tex/large.tex.
For a core of length eleven or twelve, three or four integral labels
supply disjoint sets of primitive triples. In the absence of a nearby
label, every window of seven or more points lies in the core. The
denominator count on these windows then gives the higher price.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenThreeGrid
open Finset TriplePrice ReserveGrid
open HeightSixteenLabels (Broad)
open StarIntervalTable (fastSame fastRect scan scan_sound)
open TotientTail (grids mem_grids)
open GapCount (A)
open scoped Classical BigOperators
noncomputable section

variable {X P Q : Block} {d x j : ℕ} {a b z : ℤ}

private def fee (m : ℕ) : ℕ := if m = 11 then 31 else 41

set_option maxHeartbeats 8000000 in
private theorem checked :
    scan (fun i => decide (31 ≤ fastSame i 11)) 288 = true ∧
    scan (fun i => decide (41 ≤ fastSame i 12)) 287 = true := by decide +kernel

private theorem primitive {m : ℕ} (small : 11 ≤ m) (large : m ≤ 12) (room : x+m ≤ 298) :
    fee m ≤ StarInterval.same x m := by
  have entry : fee m ≤ fastSame x m := by
    rcases (show m = 11 ∨ m = 12 by omega) with rfl|rfl
    · exact of_decide_eq_true (scan_sound checked.1 (show x < 288 by omega))
    exact of_decide_eq_true (scan_sound checked.2 (show x < 287 by omega))
  have h : x ≤ 574 := by omega
  have k : x+m ≤ 574 := by omega
  rw [fastSame,fastRect,Plane.verified Plane.checked k k,Plane.verified Plane.checked h h,
    Plane.verified Plane.checked h k,Plane.verified Plane.checked k h] at entry
  exact entry

theorem cheap (hp : Longest X P) (lp : Line P d) (size : X.card = 15)
    (small : 11 ≤ P.card) (large : P.card ≤ 12) (boardX : X ⊆ board 299)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P) :
    123 ≤ (privateSet X).card := by
  have low : 123 ≤ (X \ P).card * fee P.card := by
    rw [card_sdiff_of_subset hp.sub,size]
    rcases (show P.card = 11 ∨ P.card = 12 by omega) with h|h <;> rw [h] <;> decide
  refine low.trans ?_
  apply count_pack (LargeHeightTwo.marks X P)
  · exact fun _ _ => filter_subset ..
  · intro y hy w _ T ht hu
    by_contra ne
    have yin := (mem_filter.mp ht).2.1
    have sub := (mem_filter.mp hu).2.2
    exact (mem_sdiff.mp hy).2 ((mem_insert.mp (sub yin)).resolve_left ne)
  intro y hy
  obtain ⟨inside,out⟩ := mem_sdiff.mp hy
  obtain ⟨i,room,pay⟩ := HeightOnGrid.lower_of_onGrid hp lp boardX inside out
    (grid y inside) (by omega)
  exact (primitive small large room).trans pay

private theorem adjacent (hp : Longest X P) (lp : Line P d)
    (ha : a ∈ X) (hb : b ∈ X) (dist : b-a = (d:ℤ)) :
    a ∈ P ↔ b ∈ P := by
  have repr : seqAP a d 2 = {a,b} := by
    rw [seqAP,show range 2 = {1,0} by decide,image_insert,image_singleton]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
    rw [show a+(d:ℤ) = b by omega]
    exact Finset.pair_comm ..
  have line := seqAP_line a lp.pos (by decide : 0 < 2)
  rw [repr] at line
  have sub : ({a,b} : Block) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hb)
  exact ⟨fun h => hp.no_extend lp line sub h (by simp) (by simp),
    fun h => hp.no_extend lp line sub h (by simp) (by simp)⟩

private theorem twice {v : ℤ} (dvd : (d:ℤ) ∣ v) (pos : 0 < v) (ne : v ≠ (d:ℤ)) :
    2*(d:ℤ) ≤ v := by
  have first := Int.le_of_dvd pos dvd
  have := Int.le_of_dvd (show 0 < v-d by omega) (dvd_sub dvd (dvd_refl _))
  omega

private theorem inside (hp : Longest X P) (lp : Line P d)
    (small : 11 ≤ P.card) (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (safe : ¬ Broad 11 X) (hz : z ∈ X)
    (l : lo P ≤ z+11*(d:ℤ)) (u : z-11*(d:ℤ) ≤ hi P) : z ∈ P := by
  by_contra out
  have dv := grid z hz
  have side : z < lo P ∨ hi P < z := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,dv⟩)
  apply safe
  refine ⟨P,z,d,hp,lp,small,grid,hz,?_⟩
  rcases side with h|h
  · have dvd : (d:ℤ) ∣ lo P-z := by simpa using dvd_neg.mpr dv
    have first := lo_mem lp.ne
    have low := twice dvd (sub_pos.mpr h)
      (fun eq => out ((adjacent hp lp hz (hp.sub first) eq).mpr first))
    exact .inl ⟨by omega,by norm_num; omega⟩
  have dvd : (d:ℤ) ∣ z-hi P := by
    simpa using dvd_sub dv (lp.divides (lo_mem lp.ne) (hi_mem lp.ne))
  have last := hi_mem lp.ne
  have low := twice dvd (sub_pos.mpr h)
    (fun eq => out ((adjacent hp lp (hp.sub last) hz eq).mp last))
  exact .inr ⟨by norm_num; omega,by omega⟩

private theorem window (hp : Longest X P) (lp : Line P d) (size : X.card = 15)
    (small : 11 ≤ P.card) (large : P.card ≤ 12) (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (safe : ¬ Broad 11 X) (low : 6 ≤ j) : grids X j ⊆ grids P j := by
  intro Q hq
  obtain ⟨sub,sz,ap⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have both := card_union_add_card_inter P Q
  have many : 2 ≤ (P ∩ Q).card := by omega
  have ne := card_pos.mp (show 0 < (P ∩ Q).card by omega)
  obtain ⟨pl,ql⟩ := mem_inter.mp (lo_mem ne)
  obtain ⟨pr,qr⟩ := mem_inter.mp (hi_mem ne)
  have w := (ap.line.sep ql qr (card_ge_two.mp many)).trans (lp.width_ge pl pr)
  have cap := mul_le_mul_of_nonneg_right (show (P.card:ℤ)-1 ≤ 11 by omega)
    (show (0:ℤ) ≤ d by omega)
  have stepBound := w.trans cap
  have left := lo_le pl
  have right := le_hi pr
  have lt := card_ge_two.mp many
  refine mem_grids.mpr ⟨?_,sz,ap⟩
  intro z hz
  by_contra out
  have side : z < lo P ∨ hi P < z := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,grid z (sub hz)⟩)
  have pos := ap.line.pos
  rcases side with h|h
  · have prev := ap.line.prev hz ql (h.trans_le left)
    have p := inside hp lp small grid safe (sub prev) (by omega) (by omega)
    have := lo_le (mem_inter.mpr ⟨p,prev⟩)
    omega
  have nextQ := ap.line.next qr hz (right.trans_lt h)
  have p := inside hp lp small grid safe (sub nextQ) (by omega) (by omega)
  have := le_hi (mem_inter.mpr ⟨p,nextQ⟩)
  omega

private theorem cost {m : ℕ} (small : 11 ≤ m) (large : m ≤ 12) :
    150 ≤ ∑ j ∈ Ico (6 : ℕ) 15, j.totient * (A 15 j - A m j) := by
  interval_cases m <;> decide

theorem far (hp : Longest X P) (lp : Line P d) (size : X.card = 15)
    (small : 11 ≤ P.card) (large : P.card ≤ 12) (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (safe : ¬ Broad 11 X) : 150 ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size]
  have sub : Ico (6 : ℕ) 15 ⊆ Ico 2 15 := fun j h =>
    mem_Ico.mpr ⟨by have := mem_Ico.mp h; omega,(mem_Ico.mp h).2⟩
  refine (cost small large).trans (le_trans ?_ (sum_le_sum_of_subset sub))
  apply sum_le_sum
  intro j hj
  have low := (mem_Ico.mp hj).1
  have cap := (card_le_card (window hp lp size small large grid safe low)).trans
    (Denominator.count_le P j (by omega))
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cap _)

end
end Conjectures.Erdos272.Middle.HeightFifteenThreeGrid
