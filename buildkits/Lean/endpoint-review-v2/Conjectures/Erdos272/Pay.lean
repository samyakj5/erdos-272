module

public import Conjectures.Erdos272.Scale

/-! Distinct denominators give disjoint pairs. Record exactly when the extra unit may be used. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {A : Family} {p : Pair} {Q : Pool}

open scoped Classical

def byStep (A : Family) (d : ℕ) : Family := A.filter fun S => step S = d
def regular (F : Family) : Family := F.filter fun S => AP S ∧ 3 ≤ S.card

def Minus (c : ℤ) (d : ℕ) : Block := {c-2*d,c-d,c}

def Window (S : Block) (c : ℤ) (d : ℕ) : Prop :=
  c-2*d ∈ S ∧ c-d ∈ S ∧ c ∈ S ∧ c+d ∈ S ∧ c+2*d ∈ S

def Earn (F : Family) (c : ℤ) (d : ℕ) : Prop :=
  (∃ S ∈ F, Window S c d) ∧ Minus c d ∈ F

def credits (F : Family) (c : ℤ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (Earn F c)

@[simp] theorem mem_byStep : S ∈ byStep A d ↔ S ∈ A ∧ step S = d := mem_filter
@[simp] theorem mem_regular : S ∈ regular F ↔ S ∈ F ∧ AP S ∧ 3 ≤ S.card := mem_filter

theorem regular_sub (F : Family) : regular F ⊆ F := filter_subset ..
theorem byStep_sub (A : Family) (d : ℕ) : byStep A d ⊆ A := filter_subset ..

theorem regular_slice (hc : Star F c) (d : ℕ) : Slice (byStep (regular F) d) c d := by
  constructor
  · intro S hs
    obtain ⟨hm,rfl⟩ := mem_byStep.mp hs
    exact (mem_regular.mp hm).2.1.line
  · intro S hs
    exact hc (regular_sub _ (byStep_sub _ _ hs))
  · intro S hs
    exact (mem_regular.mp (byStep_sub _ _ hs)).2.2

theorem steps_count (hb : Inside n F) :
    (regular F).card = ∑ d ∈ Icc 1 n, (byStep (regular F) d).card := by
  apply card_eq_sum_card_fiberwise (f := step)
  intro S hS
  obtain ⟨h,t,m⟩ := mem_regular.mp hS
  exact mem_Icc.mpr ⟨t.line.pos,(t.line.step_lt (hb h) (by omega)).le⟩

theorem tokens_sum (A : Family) (c : ℤ) (n : ℕ) (Q : Pool) :
    (∑ d ∈ Icc 1 n, (tokens (byStep A d) c d \ Q).card) ≤ (covered A c \ Q).card := by
  apply count_disjoint
  · intro d _ p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨covered_mono c (byStep_sub _ _) (mem_tokens.mp hp).1,hn⟩
  · intro d _ e _ p hd he
    exact (mem_tokens.mp (mem_sdiff.mp hd).1).2.symm.trans
      (mem_tokens.mp (mem_sdiff.mp he).1).2

theorem Line.cell_minus (h : Line S d) (hc : c ∈ S) (he : cell c d S = (-2,0)) :
    S = Minus c d := by
  have hx (i : ℤ) : pix c d i ∈ S ↔ -2 ≤ i ∧ i ≤ 0 := by
    rw [h.pix_iff hc,he]
  ext x
  constructor
  · intro h'
    obtain ⟨j,hj,hk,rfl⟩ := h.mem_cell hc h'
    rw [he] at hj hk
    dsimp only at hj hk
    interval_cases j <;> simp only [Minus,mem_insert,mem_singleton,pix] <;> omega
  · intro h'
    simp only [Minus,mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl
    · rw [show c-2*d = pix c d (-2) by unfold pix; ring,hx]; omega
    · rw [show c-d = pix c d (-1) by unfold pix; ring,hx]; omega
    · exact hc

theorem Line.cell_wide (h : Line S d) (hc : c ∈ S) (hw : Wide (cell c d S)) :
    Window S c d := by
  have hx (i : ℤ) (hl : -2 ≤ i) (hr : i ≤ 2) : pix c d i ∈ S :=
    (h.pix_iff hc).mpr ⟨hw.1.trans hl,hr.trans hw.2⟩
  have h1 := hx (-2) (by decide) (by decide)
  have h2 := hx (-1) (by decide) (by decide)
  have h3 := hx 1 (by decide) (by decide)
  have h4 := hx 2 (by decide) (by decide)
  unfold pix at h1 h2 h3 h4
  rw [show c+(d:ℤ)*(-2) = c-2*d by ring] at h1
  rw [show c+(d:ℤ)*(-1) = c-d by ring] at h2
  rw [mul_one] at h3
  rw [mul_comm (d:ℤ) 2] at h4
  exact ⟨h1,h2,hc,h3,h4⟩

theorem Slice.earn (h : Slice A c d) (hs : A ⊆ F)
    (he : Deficit (cells A c d)) : Earn F c d := by
  obtain ⟨⟨p,hp,hw⟩,hneg⟩ := he
  obtain ⟨S,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨T,hb,he⟩ := mem_image.mp hneg
  exact ⟨⟨S,hs ha,(h.line ha).cell_wide (h.star ha) hw⟩,
    (h.line hb).cell_minus (h.star hb) he ▸ hs hb⟩

theorem Slice.pay (h : Slice A c d) (hs : A ⊆ F) (hd : 0 < d) :
    A.card ≤ (tokens A c d).card + (if Earn F c d then 1 else 0) := by
  by_cases ha : A.Nonempty
  · obtain ⟨l,r,hg⟩ := h.grid ha
    have hb := h.bill_le hd l r
    rw [← h.count]
    split
    · exact (hg.pay.1.trans (Nat.add_le_add_right hb 1))
    · rename_i he
      exact (hg.pay.2 (fun hm => he (h.earn hs hm))).trans hb
  · simp [not_nonempty_iff_eq_empty.mp ha]

/-- A set of reserved pairs may be left unused if every step touching it can pay separately. -/
def Safe (n : ℕ) (G : Family) (c : ℤ) (Q : Pool) : Prop :=
  ∀ d ∈ Icc 1 n, ∀ A : Family, A ⊆ G → Slice A c d →
    (tokens A c d ∩ Q).Nonempty → A.card ≤ (tokens A c d \ Q).card

theorem safe_empty (n : ℕ) (G : Family) (c : ℤ) : Safe n G c ∅ := by
  intro d _ A _ _ h
  simp at h

theorem regular_pay (hb : Inside n G) (hc : Star G c) (hsub : G ⊆ F)
    (hq : Safe n G c Q) :
    (regular G).card ≤ (covered (regular G) c \ Q).card + (credits F c n).card := by
  let f (d : ℕ) := byStep (regular G) d
  have h (d : ℕ) (hd : d ∈ Icc 1 n) : (f d).card ≤
      (tokens (f d) c d \ Q).card + (if Earn F c d then 1 else 0) := by
    have ha : f d ⊆ G := (byStep_sub _ _).trans (regular_sub _)
    have ht := regular_slice hc d
    by_cases hs : (tokens (f d) c d ∩ Q).Nonempty
    · exact (hq d hd _ ha ht hs).trans (Nat.le_add_right ..)
    · rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hs))]
      exact ht.pay (ha.trans hsub) (mem_Icc.mp hd).1
  have k := sum_le_sum h
  rw [sum_add_distrib,sum_boole,Nat.cast_id] at k
  rw [steps_count hb]
  exact k.trans (Nat.add_le_add_right (tokens_sum _ c n Q) _)

theorem credit_extremes (hb : Inside n F) (h : d ∈ credits F c n) :
    1 ≤ d ∧ 1 ≤ c-2*d ∧ c+2*d ≤ n := by
  obtain ⟨hd,⟨S,hs,h1,_,_,_,h2⟩,_⟩ := mem_filter.mp h
  exact ⟨(mem_Icc.mp hd).1,(mem_board.mp (hb hs h1)).1,(mem_board.mp (hb hs h2)).2⟩

theorem credit_cap (hb : Inside n F) (c : ℤ) : (credits F c n).card ≤ (n-1)/4 := by
  have hh : credits F c n ⊆ Icc 1 ((n-1)/4) := by
    intro d hd
    have := credit_extremes hb hd
    exact mem_Icc.mpr (by omega)
  simpa [Nat.card_Icc] using card_le_card hh

end
end Conjectures.Erdos272
