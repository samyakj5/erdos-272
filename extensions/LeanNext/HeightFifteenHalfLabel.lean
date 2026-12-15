module

public import LeanNext.LargeHeightCap

/-!
paper/tex/large.tex, Proposition lg:high, and the denominator-two
case of paper/tex/large-tables.tex. A single half-integral point forces
the core step to be even. Measure the span in half steps. At this
scale the entire row has a single residue, and the distinguished
integral point is 28 half steps from a common core position.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenHalfLabel
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {X : Block} {n h d e i : ℕ} {s j u : ℤ}

def Half (X : Block) : Prop :=
  ∃ (P : Block) (y z : ℤ) (d : ℕ), Longest X P ∧ Line P d ∧ P.card = 13 ∧
    X \ P = {y,z} ∧ (d : ℤ) ∣ y-lo P ∧ ¬ (d : ℤ) ∣ z-lo P ∧
    (d : ℤ) ∣ 2*(z-lo P) ∧
    ((y + 2*(d : ℤ) ≤ lo P ∧ lo P ≤ y + 11*(d : ℤ)) ∨
     (y - 11*(d : ℤ) ≤ hi P ∧ hi P ≤ y - 2*(d : ℤ)))

private theorem half_step (off : ¬ (d : ℤ) ∣ u) (twice : (d : ℤ) ∣ 2*u) :
    ∃ e : ℕ, (d : ℤ) = 2*(e : ℤ) ∧ (e : ℤ) ∣ u := by
  let e := d/2
  have eq : (d : ℤ) = 2*(e : ℤ) := by
    by_contra ne
    have odd : (d : ℤ) = 2*(e : ℤ)+1 := by unfold e at *; omega
    apply off
    have div : (d : ℤ) ∣ (d : ℤ)*u - (2*u)*(e : ℤ) :=
      dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_left twice _)
    rwa [show (d : ℤ)*u - (2*u)*(e : ℤ) = u by rw [odd]; ring] at div
  refine ⟨e,eq,?_⟩
  rw [eq] at twice
  obtain ⟨m,hm⟩ := twice
  exact ⟨m,by linarith only [hm]⟩

private def slot (e i : ℕ) (j : ℤ) (X : Block) : Prop :=
  ∃ (s : ℤ) (P : Block), (i : ℤ)*e < s ∧ s ≤ (i : ℤ)*e + e ∧
    (∀ z ∈ X, (e : ℤ) ∣ z-s) ∧ Longest X P ∧ P.card = 13 ∧
    s ∈ X ∧ s + 28*(e : ℤ) ∈ X ∧ s + j*e ∈ X

/-- In a given orientation the two forced core points are two half
steps apart. Thus a shared progression spanning the markers would
have at least fifteen points. -/
private theorem unique (hf : Good F) (_he : 0 < e) (side : j = 2 ∨ j = 26) :
    (F.filter (slot e i j)).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨inS,x,P,lx,ux,rx,hp,cp,ax,bx,cx⟩ := mem_filter.mp hs
  obtain ⟨inT,y,_,ly,uy,ry,_,_,ay,by',cy⟩ := mem_filter.mp ht
  by_contra ne
  have hap := hf inS inT ne
  obtain ⟨z,hz⟩ := hap.ne
  obtain ⟨zs,zt⟩ := mem_inter.mp hz
  have dv : (e : ℤ) ∣ y-x := by
    rw [show y-x = (z-x)-(z-y) by ring]
    exact dvd_sub (rx z zs) (ry z zt)
  have eq : x = y := by
    rcases lt_trichotomy x y with lt | eq | gt
    · have := Int.le_of_dvd (by omega) dv
      omega
    · exact eq
    have := Int.le_of_dvd (by omega) (dvd_neg.mpr dv)
    omega
  subst y
  have a := mem_inter.mpr ⟨ax,ay⟩
  have b := mem_inter.mpr ⟨bx,by'⟩
  have c := mem_inter.mpr ⟨cx,cy⟩
  have size := hp.longest inter_subset_left hap
  obtain ⟨k,line⟩ := hap
  have small : (k : ℤ) ≤ 2*(e : ℤ) := by
    rcases side with rfl | rfl
    · have := line.sep a c (by omega)
      omega
    have := line.sep c b (by omega)
    omega
  have wide := line.width_ge a b
  have top := mul_le_mul_of_nonneg_right
    (show ((S ∩ T).card : ℤ)-1 ≤ 12 by omega) (show (0 : ℤ) ≤ k by omega)
  omega

private theorem locate (hh : 0 < h) (height : h ≤ 28) (he : 0 < e)
    (low : 1 ≤ s) (up : s + 28*(e : ℤ) ≤ n) :
    e ∈ Icc 1 ((n-1)/h) ∧ ∃ i ∈ range ((n-1)/e+1-h),
      (i : ℤ)*e < s ∧ s ≤ (i : ℤ)*e + e := by
  let j := (s-1).toNat / e
  have jl : j*e ≤ (s-1).toNat := Nat.div_mul_le_self _ _
  have ju : (s-1).toNat < (j+1)*e :=
    (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_self j)
  rw [Nat.add_mul,Nat.one_mul] at ju
  have l : ((j*e : ℕ) : ℤ) < s := by omega
  have u : s ≤ ((j*e : ℕ) : ℤ) + e := by omega
  push_cast at l u
  have bound := mul_le_mul_of_nonneg_right
    (show (h : ℤ) ≤ 28 by omega) (show (0 : ℤ) ≤ e by omega)
  have span : ((j*e : ℕ) : ℤ) + ((h*e : ℕ) : ℤ) < n := by
    push_cast
    omega
  have room : (j+h)*e ≤ n-1 := by rw [Nat.add_mul]; omega
  have endpt := (Nat.le_div_iff_mul_le he).mpr room
  refine ⟨mem_Icc.mpr ⟨he,?_⟩,j,mem_range.mpr (by omega),l,u⟩
  apply (Nat.le_div_iff_mul_le hh).mpr
  rw [Nat.mul_comm]
  rw [Nat.add_mul] at room
  omega

private def both (F : Family) (e i : ℕ) :=
  F.filter (slot e i 26) ∪ F.filter (slot e i 2)

set_option maxHeartbeats 800000 in
private theorem placed (hb : Inside n F) (hh : 0 < h) (height : h ≤ 28)
    (hx : X ∈ F) (half : Half X) :
    ∃ e ∈ Icc 1 ((n-1)/h), ∃ i ∈ range ((n-1)/e+1-h), X ∈ both F e i := by
  obtain ⟨P,y,z,d,hp,lp,cp,extra,onGrid,off,twice,side⟩ := half
  obtain ⟨e,eq,zres⟩ := half_step off twice
  have hd := lp.pos
  have he : 0 < e := by omega
  have factor : (e : ℤ) ∣ (d : ℤ) := ⟨2,by omega⟩
  have hy : y ∈ X := (mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)).1
  have cong (v : ℤ) (hv : v ∈ X) : (e : ℤ) ∣ v-y := by
    have r : (e : ℤ) ∣ v-lo P := by
      by_cases grid : v ∈ P
      · exact dvd_trans factor (lp.divides (lo_mem lp.ne) grid)
      have ext := mem_sdiff.mpr ⟨hv,grid⟩
      rw [extra,mem_insert,mem_singleton] at ext
      rcases ext with rfl|rfl
      · exact dvd_trans factor onGrid
      exact zres
    simpa using dvd_sub r (dvd_trans factor onGrid)
  have marker (v : ℤ) (low : lo P ≤ v) (top : v ≤ hi P) (div : (d : ℤ) ∣ v-y) :
      v ∈ X := by
    apply hp.sub
    apply (lp.mem_iff (lo_mem lp.ne)).mpr
    exact ⟨low,top,by simpa using dvd_add div onGrid⟩
  have width := lp.width
  rw [cp] at width
  norm_num at width
  have first := mem_board.mp (hb hx (hp.sub (lo_mem lp.ne)))
  have last := mem_board.mp (hb hx (hp.sub (hi_mem lp.ne)))
  have py := mem_board.mp (hb hx hy)
  rcases side with left | right
  · obtain ⟨em,i,im,l,u⟩ := locate hh height he py.1 (by omega : y+28*(e : ℤ) ≤ n)
    exact ⟨e,em,i,im,mem_union.mpr (.inl (mem_filter.mpr
      ⟨hx,y,P,l,u,cong,hp,cp,hy,marker _ (by omega) (by omega) ⟨14,by omega⟩,
        marker _ (by omega) (by omega) ⟨13,by omega⟩⟩))⟩
  let t := y-28*(e : ℤ)
  have shifted (v : ℤ) (hv : v ∈ X) : (e : ℤ) ∣ v-t := by
    rw [show v-t = (v-y)+28*(e : ℤ) by unfold t; ring]
    exact dvd_add (cong v hv) (dvd_mul_left ..)
  obtain ⟨em,i,im,l,u⟩ := locate hh height he (by unfold t; omega : 1 ≤ t)
    (by unfold t; omega : t+28*(e : ℤ) ≤ n)
  refine ⟨e,em,i,im,mem_union.mpr (.inr (mem_filter.mpr
    ⟨hx,t,P,l,u,shifted,hp,cp,?_,?_,?_⟩))⟩
  · exact marker _ (by unfold t; omega) (by unfold t; omega) ⟨-14,by unfold t; omega⟩
  · rw [show t+28*(e : ℤ) = y by unfold t; omega]
    exact hy
  exact marker _ (by unfold t; omega) (by unfold t; omega) ⟨-13,by unfold t; omega⟩

theorem bound_at (hf : Good F) (hb : Inside n F) (hh : 0 < h) (height : h ≤ 28) :
    (F.filter Half).card ≤ LargeHeightCap.nearCount n h := by
  let slots (e : ℕ) := range ((n-1)/e+1-h)
  have cover : F.filter Half ⊆
      (Icc 1 ((n-1)/h)).biUnion (fun e => (slots e).biUnion (both F e)) := by
    intro X hx
    obtain ⟨inF,half⟩ := mem_filter.mp hx
    obtain ⟨e,em,i,im,hit⟩ := placed hb hh height inF half
    exact mem_biUnion.mpr ⟨e,em,mem_biUnion.mpr ⟨i,im,hit⟩⟩
  rw [LargeHeightCap.nearCount,ADFinal.total_eq,mul_sum]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro e he
  have pos : 0 < e := (mem_Icc.mp he).1
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ slots e, 2 := by
      apply sum_le_sum
      intro i _
      unfold both
      exact (card_union_le ..).trans (Nat.add_le_add
        (unique hf pos (.inr rfl)) (unique hf pos (.inl rfl)))
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold slots; rw [card_range,Nat.mul_comm]

theorem strong_bound (hf : Good F) (hb : Inside n F) :
    (F.filter Half).card ≤ LargeHeightCap.nearCount n 28 :=
  bound_at hf hb (by decide) le_rfl

theorem bound (hf : Good F) (hb : Inside n F) :
    (F.filter Half).card ≤ 2*LargeHeightCap.nearCount n 12 := by
  have := bound_at hf hb (by decide : 0 < 12) (by decide)
  omega

end
end Conjectures.Erdos272.Middle.HeightFifteenHalfLabel
