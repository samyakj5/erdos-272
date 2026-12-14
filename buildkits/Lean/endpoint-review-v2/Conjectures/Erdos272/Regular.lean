module

public import Conjectures.Erdos272.Heavy

/-! All progressions of one step meet on their grid. Endpoint counts and aggregate slack. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {A : Family} {p : ℤ}

def Pivot (F : Family) (p : ℤ) : Prop := ∀ ⦃S⦄, S ∈ F → lo S ≤ p ∧ p ≤ hi S

theorem Good.pivot (hf : Good F) (hne : F.Nonempty) (hm : ∀ S ∈ F, S.Nonempty) :
    ∃ S ∈ F, Pivot F (lo S) := by
  obtain ⟨S,hs,hmax⟩ := exists_max_image F lo hne
  refine ⟨S,hs,?_⟩
  intro T ht
  obtain ⟨x,hx,hy⟩ := hf.hits hs ht (hm S hs)
  exact ⟨hmax _ ht,(lo_le hx).trans (le_hi hy)⟩

theorem Good.anchor (hf : Good F) (hne : F.Nonempty) (hm : ∀ S ∈ F, Line S d) :
    ∃ c, Star F c := by
  obtain ⟨S,hs,hp⟩ := hf.pivot hne (fun S h => (hm S h).ne)
  refine ⟨lo S,?_⟩
  intro T ht
  have h := hm S hs
  obtain ⟨x,hx,hy⟩ := hf.hits hs ht h.ne
  exact ((hm T ht).mem_iff hy).mpr ⟨(hp ht).1,(hp ht).2,h.divides hx (lo_mem h.ne)⟩

theorem byStep_line (ha : A ⊆ regular F) (hs : S ∈ byStep A d) :
    Line S d := by
  obtain ⟨hs',he⟩ := mem_byStep.mp hs
  rw [← he]
  exact (mem_regular.mp (ha hs')).2.1.line

theorem slice_of_step (ha : A ⊆ regular F) (hc : Star (byStep A d) c) :
    Slice (byStep A d) c d :=
  ⟨fun _ => byStep_line ha,hc,fun _ hs => (mem_regular.mp (ha (byStep_sub _ _ hs))).2.2⟩

theorem step_sub (ha : A ⊆ regular F) (d : ℕ) : byStep A d ⊆ F :=
  (byStep_sub _ d).trans (ha.trans (regular_sub _))

theorem byStep_anchor (hf : Good F) (ha : A ⊆ regular F) (hne : (byStep A d).Nonempty) :
    ∃ c, Slice (byStep A d) c d := by
  obtain ⟨c,hc⟩ := (hf.sub (step_sub ha d)).anchor hne (d := d) (fun _ => byStep_line ha)
  exact ⟨c,slice_of_step ha hc⟩

def roundErr (n d : ℕ) := n/d + 1

theorem Slice.grid_size (hs : Slice A c d) (hb : Inside n A) {l r : ℕ}
    (hg : Grid (cells A c d) l r) (hd : 0 < d) : l+r ≤ n/d :=
  (Nat.le_div_iff_mul_le hd).mpr (hs.bounds hb hg).2.2.le

theorem Slice.square (hs : Slice A c d) (hb : Inside n A) (hd : 0 < d) :
    4*A.card ≤ (n/d)^2 + 4*roundErr n d := by
  by_cases he : A.Nonempty
  · obtain ⟨l,r,hg⟩ := hs.grid he
    have hw := hs.grid_size hb hg hd
    have hu := card_le_card hg.cells
    rw [card_box,hs.count] at hu
    have hp := product_bound l r
    have hh := Nat.mul_le_mul hw hw
    rw [sq,roundErr]
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

theorem Slice.surplus (hs : Slice A c d) (hb : Inside n A) (hd : 0 < d) :
    27*A.card ≤ 25*(tokens A c d).card + 52*roundErr n d := by
  by_cases he : A.Nonempty
  · obtain ⟨l,r,hg⟩ := hs.grid he
    have hw := hs.grid_size hb hg hd
    have hu := hg.slack
    rw [hs.count] at hu
    have hp := hs.bill_le hd l r
    unfold roundErr
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

theorem Size.round_sum (hn : Size n t) :
    ∑ d ∈ Icc 1 n, roundErr n d ≤ 2*n*t := by
  unfold roundErr
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc]
  have := hn.harmonic
  have hk := Nat.le_mul_of_pos_right n hn.pos
  rw [mul_assoc]
  omega

theorem floor_square (n : ℕ) :
    3*(∑ d ∈ Icc 1 n, (n/d)^2) ≤ 5*n^2 := by
  have h : (∑ d ∈ Icc 1 n, ((n/d : ℕ):ℚ)^2) ≤ (5/3)*(n:ℚ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (series_sum n) (sq_nonneg (n : ℚ)))
    rw [sum_mul]
    apply sum_le_sum
    intro d hd
    have hp : (0:ℚ) < d := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
    have k : ((n/d : ℕ):ℚ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    have h' := pow_le_pow_left₀ (by positivity) k 2
    rw [mul_pow] at h'
    unfold wt
    field_simp
    linarith
  have h' : (3:ℚ)*(∑ d ∈ Icc 1 n, ((n/d : ℕ):ℚ)^2) ≤ 5*(n:ℚ)^2 := by linarith
  exact_mod_cast h'

theorem regular_bound (hf : Good F) (hb : Inside n F) (hn : Size n t) :
    12*(regular F).card ≤ 5*n^2 + 24*n*t := by
  have hd : ∀ d ∈ Icc 1 n, 4*(byStep (regular F) d).card ≤ (n/d)^2 + 4*roundErr n d := by
    intro d hd
    by_cases h : (byStep (regular F) d).Nonempty
    · obtain ⟨c,hs⟩ := byStep_anchor hf Subset.rfl h
      exact hs.square (hb.sub (step_sub Subset.rfl _)) (mem_Icc.mp hd).1
    simp [not_nonempty_iff_eq_empty.mp h]
  have he := sum_le_sum hd
  rw [← mul_sum,← steps_count hb,sum_add_distrib,← mul_sum] at he
  have hr := hn.round_sum
  have := floor_square n
  rw [mul_assoc] at hr ⊢
  omega

theorem regular_surplus (hb : Inside n F) (hn : Size n t) (hc : Star F c) :
    27*(regular F).card ≤ 25*(covered (regular F) c).card + 104*n*t := by
  have hd := fun d (hd : d ∈ Icc 1 n) =>
    (regular_slice hc d).surplus (hb.sub (step_sub Subset.rfl _)) (mem_Icc.mp hd).1
  have he := sum_le_sum hd
  rw [← mul_sum,← steps_count hb,sum_add_distrib,← mul_sum,← mul_sum] at he
  have h := tokens_sum (regular F) c n ∅
  simp only [sdiff_empty] at h
  have hr := hn.round_sum
  rw [mul_assoc] at hr ⊢
  omega

end
end Conjectures.Erdos272
