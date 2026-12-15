module

public import LeanNext.HeightSeventeenLabels

/-!
paper/tex/large.tex, Section lg:one and Proposition lg:high.
Count by the label and orientation, allowing the longest progression
to move. A gap of two through p steps from a p-term progression
still guarantees a fixed pair of consecutive core positions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSixteenLabels
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n p h d i : ℕ} {X : Block} {s : ℤ}

/-- All gaps from two through p, allowing any core length at least p
and any additional points on the lattice. -/
def Broad (p : ℕ) (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d : ℕ), Longest X P ∧ Line P d ∧ p ≤ P.card ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-lo P) ∧ y ∈ X ∧
    ((y + 2*(d : ℤ) ≤ lo P ∧ lo P ≤ y + (p : ℤ)*d) ∨
     (y - (p : ℤ)*d ≤ hi P ∧ hi P ≤ y - 2*(d : ℤ)))

def NearAt (p : ℕ) (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d : ℕ), Longest X P ∧ Line P d ∧ P.card = p ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-lo P) ∧ y ∈ X ∧ y ∉ P ∧
    (lo P = y + 2*(d : ℤ) ∨ hi P = y - 2*(d : ℤ))

def GapNearAt (p : ℕ) (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d : ℕ), Longest X P ∧ Line P d ∧ P.card = p ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-lo P) ∧ y ∈ X ∧ y ∉ P ∧
    ((lo P = y + 2*(d : ℤ) ∨ lo P = y + 3*(d : ℤ)) ∨
     (hi P = y - 2*(d : ℤ) ∨ hi P = y - 3*(d : ℤ)))

def Near (X : Block) := NearAt 14 X

/-- The start s and the far endpoint s+(p+1)d are common. The
orientation selects a third point one step inside one endpoint.
The last condition extends this span to either actual core length. -/
private def slot (p d i : ℕ) (left : Bool) (X : Block) : Prop :=
  ∃ (s : ℤ) (P : Block), (i : ℤ)*d < s ∧ s ≤ (i : ℤ)*d + d ∧
    (∀ z ∈ X, (d : ℤ) ∣ z-s) ∧ Longest X P ∧ p ≤ P.card ∧
    s ∈ X ∧ s + (p : ℤ)*d + d ∈ X ∧
    (if left then s + (p : ℤ)*d else s + d) ∈ X ∧
    ∀ m : ℕ, p ≤ m → m ≤ P.card →
      (if left then s + (m : ℤ)*d + d else s + (p : ℤ)*d - (m : ℤ)*d) ∈ X

private theorem unique (hf : Good F) (hd : 0 < d) (left : Bool) :
    (F.filter (slot p d i left)).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨inS,x,P,lx,ux,rx,hp,cp,ax,bx,cx,ex⟩ := mem_filter.mp hs
  obtain ⟨inT,y,Q,ly,uy,ry,hq,cq,ay,by',cy,ey⟩ := mem_filter.mp ht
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
  have a := mem_inter.mpr ⟨ax,ay⟩
  have b := mem_inter.mpr ⟨bx,by'⟩
  have c := mem_inter.mpr ⟨cx,cy⟩
  let m := min P.card Q.card
  have least : p ≤ m := le_min cp cq
  have far := mem_inter.mpr ⟨ex m least (min_le_left ..), ey m least (min_le_right ..)⟩
  have size : (S ∩ T).card ≤ m :=
    le_min (hp.longest inter_subset_left hap) (hq.longest inter_subset_right hap)
  obtain ⟨e,line⟩ := hap
  have small : (e : ℤ) ≤ d := by
    cases left
    · change x + (d : ℤ) ∈ S ∩ T at c
      have := line.sep a c (by omega)
      omega
    change x + (p : ℤ)*d ∈ S ∩ T at c
    have := line.sep c b (by omega)
    omega
  have wide : (m : ℤ)*d + d ≤ (((S ∩ T).card : ℤ)-1)*e := by
    cases left
    · change x + (p : ℤ)*d - (m : ℤ)*d ∈ S ∩ T at far
      have := line.width_ge far b
      omega
    change x + (m : ℤ)*d + d ∈ S ∩ T at far
    have := line.width_ge a far
    omega
  have len := line.ne
  have pos := card_pos.mpr len
  have le := mul_le_mul_of_nonneg_left small
    (show (0 : ℤ) ≤ ((S ∩ T).card : ℤ)-1 by omega)
  have top := mul_le_mul_of_nonneg_right
    (show ((S ∩ T).card : ℤ)-1 ≤ (m : ℤ) by omega) (show (0 : ℤ) ≤ d by omega)
  omega

private theorem locate (hh : 0 < h) (hd : 0 < d) (low : 1 ≤ s)
    (up : s + (h : ℤ)*d ≤ n) :
    d ∈ Icc 1 ((n-1)/h) ∧ ∃ i ∈ range ((n-1)/d+1-h),
      (i : ℤ)*d < s ∧ s ≤ (i : ℤ)*d + d := by
  let j := (s-1).toNat / d
  have jl : j*d ≤ (s-1).toNat := Nat.div_mul_le_self _ _
  have ju : (s-1).toNat < (j+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self j)
  rw [Nat.add_mul,Nat.one_mul] at ju
  have l : ((j*d : ℕ) : ℤ) < s := by omega
  have u : s ≤ ((j*d : ℕ) : ℤ) + d := by omega
  push_cast at l u
  have span : ((j*d : ℕ) : ℤ) + ((h*d : ℕ) : ℤ) < n := by
    push_cast
    omega
  have room : (j+h)*d ≤ n-1 := by rw [Nat.add_mul]; omega
  have endpt := (Nat.le_div_iff_mul_le hd).mpr room
  refine ⟨mem_Icc.mpr ⟨hd,?_⟩,j,mem_range.mpr (by omega),l,u⟩
  apply (Nat.le_div_iff_mul_le hh).mpr
  rw [Nat.mul_comm]
  rw [Nat.add_mul] at room
  omega

private def both (F : Family) (p d i : ℕ) :=
  F.filter (slot p d i true) ∪ F.filter (slot p d i false)

set_option maxHeartbeats 800000 in
private theorem placed (hb : Inside n F) (hx : X ∈ F) (near : Broad p X) :
    ∃ d ∈ Icc 1 ((n-1)/(p+1)), ∃ i ∈ range ((n-1)/d+1-(p+1)), X ∈ both F p d i := by
  obtain ⟨P,y,d,hp,lp,cp,res,hy,side⟩ := near
  have widths : ∀ m : ℕ, m ≤ P.card → (m : ℤ)*d - d ≤ hi P - lo P := by
    intro m hm
    rw [lp.width,sub_mul,one_mul]
    have := mul_le_mul_of_nonneg_right (show (m : ℤ) ≤ P.card by omega)
      (show (0 : ℤ) ≤ d by omega)
    omega
  have width := widths p cp
  have first := mem_board.mp (hb hx (hp.sub (lo_mem lp.ne)))
  have last := mem_board.mp (hb hx (hp.sub (hi_mem lp.ne)))
  have py := mem_board.mp (hb hx hy)
  have hd := lp.pos
  have cong : ∀ z ∈ X, (d : ℤ) ∣ z-y := by
    intro z hz
    rw [show z-y = (z-lo P)-(y-lo P) by ring]
    exact dvd_sub (res z hz) (res y hy)
  rcases side with left | right
  · have bound : y + ((p+1 : ℕ) : ℤ)*d ≤ n := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega
    obtain ⟨dm,i,im,l,u⟩ := locate (Nat.succ_pos p) hd py.1 bound
    refine ⟨d,dm,i,im,mem_union.mpr (.inl (mem_filter.mpr
      ⟨hx,y,P,l,u,cong,hp,cp,hy,hp.sub ?_,?_,?_⟩))⟩
    · apply (lp.mem_iff (lo_mem lp.ne)).mpr
      refine ⟨by omega,by omega,?_⟩
      rw [show y + (p : ℤ)*d + d - lo P = (y-lo P) + ((p : ℤ)+1)*d by ring]
      exact dvd_add (res y hy) (dvd_mul_left ..)
    · change y + (p : ℤ)*d ∈ X
      apply hp.sub
      apply (lp.mem_iff (lo_mem lp.ne)).mpr
      refine ⟨by omega,by omega,?_⟩
      rw [show y + (p : ℤ)*d - lo P = (y-lo P) + (p : ℤ)*d by ring]
      exact dvd_add (res y hy) (dvd_mul_left ..)
    intro m pm mc
    change y + (m : ℤ)*d + d ∈ X
    have wm := widths m mc
    have ge := mul_le_mul_of_nonneg_right (show (p : ℤ) ≤ m by omega)
      (show (0 : ℤ) ≤ d by omega)
    apply hp.sub
    apply (lp.mem_iff (lo_mem lp.ne)).mpr
    refine ⟨by omega,by omega,?_⟩
    rw [show y + (m : ℤ)*d + d - lo P = (y-lo P) + ((m : ℤ)+1)*d by ring]
    exact dvd_add (res y hy) (dvd_mul_left ..)
  · let t := y - (p : ℤ)*d - d
    have low : 1 ≤ t := by unfold t; omega
    have bound : t + ((p+1 : ℕ) : ℤ)*d ≤ n := by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      unfold t
      omega
    obtain ⟨dm,i,im,l,u⟩ := locate (Nat.succ_pos p) hd low bound
    have shifted : ∀ z ∈ X, (d : ℤ) ∣ z-t := by
      intro z hz
      rw [show z-t = (z-y) + ((p : ℤ)+1)*d by unfold t; ring]
      exact dvd_add (cong z hz) (dvd_mul_left ..)
    refine ⟨d,dm,i,im,mem_union.mpr (.inr (mem_filter.mpr
      ⟨hx,t,P,l,u,shifted,hp,cp,hp.sub ?_,?_,?_,?_⟩))⟩
    · apply (lp.mem_iff (lo_mem lp.ne)).mpr
      unfold t
      refine ⟨by omega,by omega,?_⟩
      rw [show y - (p : ℤ)*d - d - lo P = (y-lo P) - ((p : ℤ)+1)*d by ring]
      exact dvd_sub (res y hy) (dvd_mul_left ..)
    · rw [show t + (p : ℤ)*d + d = y by unfold t; ring]
      exact hy
    · change t + (d : ℤ) ∈ X
      apply hp.sub
      apply (lp.mem_iff (lo_mem lp.ne)).mpr
      unfold t
      refine ⟨by omega,by omega,?_⟩
      rw [show y - (p : ℤ)*d - d + d - lo P = (y-lo P) - (p : ℤ)*d by ring]
      exact dvd_sub (res y hy) (dvd_mul_left ..)
    intro m pm mc
    change t + (p : ℤ)*d - (m : ℤ)*d ∈ X
    have wm := widths m mc
    have ge := mul_le_mul_of_nonneg_right (show (p : ℤ) ≤ m by omega)
      (show (0 : ℤ) ≤ d by omega)
    apply hp.sub
    apply (lp.mem_iff (lo_mem lp.ne)).mpr
    unfold t
    refine ⟨by omega,by omega,?_⟩
    rw [show y - (p : ℤ)*d - d + (p : ℤ)*d - (m : ℤ)*d - lo P =
      (y-lo P) - ((m : ℤ)+1)*d by ring]
    exact dvd_sub (res y hy) (dvd_mul_left ..)

theorem broad_bound (hf : Good F) (hb : Inside n F) (p : ℕ) :
    (F.filter (Broad p)).card ≤ LargeHeightCap.nearCount n (p+1) := by
  let slots (d : ℕ) := range ((n-1)/d+1-(p+1))
  have cover : F.filter (Broad p) ⊆
      (Icc 1 ((n-1)/(p+1))).biUnion (fun d => (slots d).biUnion (both F p d)) := by
    intro X hx
    obtain ⟨inF,near⟩ := mem_filter.mp hx
    obtain ⟨d,dm,i,im,hit⟩ := placed hb inF near
    exact mem_biUnion.mpr ⟨d,dm,mem_biUnion.mpr ⟨i,im,hit⟩⟩
  rw [LargeHeightCap.nearCount,ADFinal.total_eq,mul_sum]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro d hd
  have pos : 0 < d := (mem_Icc.mp hd).1
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ slots d, 2 := by
      apply sum_le_sum
      intro i _
      unfold both
      exact (card_union_le ..).trans (Nat.add_le_add
        (unique hf pos true) (unique hf pos false))
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold slots; rw [card_range,Nat.mul_comm]

theorem near_lift (h2 : 2 ≤ h) (le : h ≤ p) (hx : NearAt p X) : Broad h X := by
  obtain ⟨P,y,d,hp,lp,cp,res,hy,_,side⟩ := hx
  have ge := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ h by omega)
    (show (0 : ℤ) ≤ d by omega)
  exact ⟨P,y,d,hp,lp,by omega,res,hy,by omega⟩

theorem gap_lift (h3 : 3 ≤ h) (le : h ≤ p) (hx : GapNearAt p X) : Broad h X := by
  obtain ⟨P,y,d,hp,lp,cp,res,hy,_,side⟩ := hx
  have ge := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ h by omega)
    (show (0 : ℤ) ≤ d by omega)
  exact ⟨P,y,d,hp,lp,by omega,res,hy,by omega⟩

theorem from13 (hx : NearAt 13 X) : Broad 13 X :=
  near_lift (by decide) le_rfl hx

theorem from14 (hx : GapNearAt 14 X) : Broad 13 X :=
  gap_lift (by decide) (by decide) hx

theorem from15 (hx : HeightSeventeenLabels.Near X) : Broad 13 X :=
  near_lift (p := 15) (by decide) (by decide) hx

theorem bound_at (hf : Good F) (hb : Inside n F) (p : ℕ) :
    (F.filter (NearAt p)).card ≤ LargeHeightCap.nearCount n (p+1) := by
  refine le_trans ?_ (broad_bound hf hb p)
  apply card_le_card
  intro X hx
  obtain ⟨inF,P,y,d,hp,lp,cp,res,hy,out,side⟩ := mem_filter.mp hx
  have size : 2 ≤ P.card := by
    by_contra lt
    have ci := card_insert_of_notMem out
    have ap := small_ap (S := insert y P) ⟨y,mem_insert_self ..⟩ (by omega)
    have := hp.longest (insert_subset hy hp.sub) ap
    omega
  exact mem_filter.mpr ⟨inF,near_lift (by omega) le_rfl ⟨P,y,d,hp,lp,cp,res,hy,out,side⟩⟩

theorem gap_bound_at (hf : Good F) (hb : Inside n F) (hp3 : 3 ≤ p) :
    (F.filter (GapNearAt p)).card ≤ LargeHeightCap.nearCount n (p+1) := by
  refine le_trans ?_ (broad_bound hf hb p)
  apply card_le_card
  intro X hx
  obtain ⟨inF,near⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inF,gap_lift hp3 le_rfl near⟩

theorem bound (hf : Good F) (hb : Inside n F) :
    (F.filter Near).card ≤ LargeHeightCap.nearCount n 15 :=
  bound_at hf hb 14

theorem gap_bound (hf : Good F) (hb : Inside n F) :
    (F.filter (GapNearAt 14)).card ≤ LargeHeightCap.nearCount n 15 :=
  gap_bound_at hf hb (by decide : 3 ≤ 14)

end
end Conjectures.Erdos272.Middle.HeightSixteenLabels
