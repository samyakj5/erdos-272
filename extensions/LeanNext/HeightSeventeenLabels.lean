module

public import LeanNext.LargeHeightCap

/-!
Proposition lg:high, height seventeen. Count a row with a fifteen-term
longest progression and a label two steps beyond either endpoint when
the entire row lies on the same lattice. Additional labels need not
be specified in the count.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSeventeenLabels
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n d i : ℕ} {X : Block} {s : ℤ}

def Near (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d : ℕ), Longest X P ∧ Line P d ∧ P.card = 15 ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-lo P) ∧ y ∈ X ∧ y ∉ P ∧
    (lo P = y + 2*(d : ℤ) ∨ hi P = y - 2*(d : ℤ))

/-- The span starts at s and ends at s+16d. The core starts at
offset a and the distinguished label has offset b, both in steps. -/
private def slot (d i : ℕ) (a b : ℤ) (X : Block) : Prop :=
  ∃ (s : ℤ) (P : Block), (i : ℤ)*d < s ∧ s ≤ (i : ℤ)*d + d ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-s) ∧ Longest X P ∧ Line P d ∧ P.card = 15 ∧
    lo P = s+a*d ∧ s+b*d ∈ X ∧ s+b*d ∉ P

/-- Intersection fixes the residue, hence fixes the start within
its interval of d consecutive board positions. For a fixed orientation
the whole core and the label are now common to both rows. -/
private theorem unique (hf : Good F) (a b : ℤ) :
    (F.filter (slot d i a b)).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨inS,x,P,lx,ux,rx,hp,lp,cp,first,ys,out⟩ := mem_filter.mp hs
  obtain ⟨inT,y,Q,ly,uy,ry,hq,lq,cq,second,yt,_⟩ := mem_filter.mp ht
  by_contra ne
  have hap := hf inS inT ne
  obtain ⟨z,hz⟩ := hap.ne
  obtain ⟨zs,zt⟩ := mem_inter.mp hz
  have dv : (d : ℤ) ∣ y-x := by
    rw [show y-x = (z-x)-(z-y) by ring]
    exact dvd_sub (rx z zs) (ry z zt)
  have eq : x = y := by
    rcases lt_trichotomy x y with lt | e | gt
    · have := Int.le_of_dvd (by omega) dv
      omega
    · exact e
    have := Int.le_of_dvd (by omega) (dvd_neg.mpr dv)
    omega
  subst y
  have start := first.trans second.symm
  have same : P = Q := by
    apply lp.ext lq start
    have w := lp.width
    have v := lq.width
    rw [cp] at w
    rw [cq] at v
    omega
  subst Q
  have shared : insert (x+b*d) P ⊆ S ∩ T :=
    insert_subset (mem_inter.mpr ⟨ys,yt⟩) (subset_inter hp.sub hq.sub)
  have bound := (card_le_card shared).trans (hp.longest inter_subset_left hap)
  rw [card_insert_of_notMem out] at bound
  omega

private theorem locate (hd : 0 < d) (low : 1 ≤ s) (up : s + 16*(d : ℤ) ≤ n) :
    d ∈ Icc 1 ((n-1)/16) ∧ ∃ i ∈ range ((n-1)/d+1-16),
      (i : ℤ)*d < s ∧ s ≤ (i : ℤ)*d + d := by
  let j := (s-1).toNat / d
  have jl : j*d ≤ (s-1).toNat := Nat.div_mul_le_self _ _
  have ju : (s-1).toNat < (j+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self j)
  rw [Nat.add_mul,Nat.one_mul] at ju
  have l : ((j*d : ℕ) : ℤ) < s := by omega
  have u : s ≤ ((j*d : ℕ) : ℤ) + d := by omega
  push_cast at l u
  have span : ((j*d : ℕ) : ℤ) + ((16*d : ℕ) : ℤ) < n := by
    push_cast
    omega
  have room : (j+16)*d ≤ n-1 := by rw [Nat.add_mul]; omega
  have endpt := (Nat.le_div_iff_mul_le hd).mpr room
  refine ⟨mem_Icc.mpr ⟨hd,?_⟩,j,mem_range.mpr (by omega),l,u⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mpr
  rw [Nat.mul_comm]
  rw [Nat.add_mul] at room
  omega

private def both (F : Family) (d i : ℕ) :=
  F.filter (slot d i 2 0) ∪ F.filter (slot d i 0 16)

private theorem placed (hb : Inside n F) (hx : X ∈ F) (near : Near X) :
    ∃ d ∈ Icc 1 ((n-1)/16), ∃ i ∈ range ((n-1)/d+1-16), X ∈ both F d i := by
  obtain ⟨P,y,d,hp,lp,cp,res,hy,out,side⟩ := near
  have width := lp.width
  rw [cp] at width
  norm_num at width
  have first := mem_board.mp (hb hx (hp.sub (lo_mem lp.ne)))
  have last := mem_board.mp (hb hx (hp.sub (hi_mem lp.ne)))
  have py := mem_board.mp (hb hx hy)
  rcases side with left | right
  · obtain ⟨dm,i,im,l,u⟩ := locate lp.pos py.1 (by omega : y + 16*(d : ℤ) ≤ n)
    have cong : ∀ z ∈ X, (d : ℤ) ∣ z-y := by
      intro z hz
      rw [show z-y = (z-lo P)-(y-lo P) by ring]
      exact dvd_sub (res z hz) (res y hy)
    refine ⟨d,dm,i,im,mem_union.mpr (.inl (mem_filter.mpr
      ⟨hx,y,P,l,u,cong,hp,lp,cp,left,?_,?_⟩))⟩
    · simpa using hy
    simpa using out
  · obtain ⟨dm,i,im,l,u⟩ := locate lp.pos first.1
      (by omega : lo P + 16*(d : ℤ) ≤ n)
    have endpt : lo P + 16*(d : ℤ) = y := by omega
    refine ⟨d,dm,i,im,mem_union.mpr (.inr (mem_filter.mpr
      ⟨hx,lo P,P,l,u,res,hp,lp,cp,by simp,?_,?_⟩))⟩
    · rw [endpt]
      exact hy
    rw [endpt]
    exact out

/-- At most one row per orientation, step and start interval. -/
theorem bound (hf : Good F) (hb : Inside n F) :
    (F.filter Near).card ≤ LargeHeightCap.nearCount n 16 := by
  let slots (d : ℕ) := range ((n-1)/d+1-16)
  have cover : F.filter Near ⊆
      (Icc 1 ((n-1)/16)).biUnion (fun d => (slots d).biUnion (both F d)) := by
    intro X hx
    obtain ⟨inF,near⟩ := mem_filter.mp hx
    obtain ⟨d,dm,i,im,hit⟩ := placed hb inF near
    exact mem_biUnion.mpr ⟨d,dm,mem_biUnion.mpr ⟨i,im,hit⟩⟩
  rw [LargeHeightCap.nearCount,ADFinal.total_eq,mul_sum]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro d _
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ slots d, 2 := by
      apply sum_le_sum
      intro i _
      unfold both
      exact (card_union_le ..).trans (Nat.add_le_add (unique hf 2 0) (unique hf 0 16))
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold slots; rw [card_range,Nat.mul_comm]

end
end Conjectures.Erdos272.Middle.HeightSeventeenLabels
