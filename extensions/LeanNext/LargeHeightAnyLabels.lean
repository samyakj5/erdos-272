module

public import LeanNext.LargeHeightGap

/-!
Section lg:one in paper/tex/large.tex, the multiplicity of labels near
a core endpoint. For gaps at most r, group the first grid indices
into intervals of length h−r. In each interval the index modulo r
determines the row, once the orientation is fixed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightAnyLabels

open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {X Y P : Block} {n h r d g j k q t a b : ℕ} {y z : ℤ}

/-- A left label has a gap of at least two steps followed by a core
containing every grid position from r through h, inclusive. -/
private structure Shape (h r d : ℕ) (y : ℤ) (X : Block) : Prop where
  pos : 0 < d
  label : y ∈ X
  gap : ∀ x ∈ X, y < x → y + 2*(d : ℤ) ≤ x
  res : ∀ x ∈ X, (d : ℤ) ∣ x - y
  full : ∀ x : ℤ, y + (r : ℤ)*d ≤ x → x ≤ y + (h : ℤ)*d → (d : ℤ) ∣ x-y → x ∈ X

private theorem shape_of (hp : Line P d) (len : h-1 ≤ P.card)
    (hg : 2 ≤ g) (upper : g ≤ r) (side : lo P = y + (g : ℤ)*d) :
    Shape h r d y (insert y P) := by
  have hd := hp.pos
  have nd : (0 : ℤ) ≤ d := by omega
  have gl : 2*(d : ℤ) ≤ (g : ℤ)*d := mul_le_mul_of_nonneg_right (by omega) nd
  have gu : (g : ℤ)*d ≤ (r : ℤ)*d := mul_le_mul_of_nonneg_right (by omega) nd
  have width : (h : ℤ)*d - 2*(d : ℤ) ≤ hi P - lo P := by
    rw [hp.width,← sub_mul]
    exact mul_le_mul_of_nonneg_right (by omega) nd
  refine ⟨hd,mem_insert_self ..,?_,?_,?_⟩
  · intro x hx lt
    have := lo_le ((mem_insert.mp hx).resolve_left (by omega))
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hit
    · simp
    rw [show x-y = x-lo P + (g : ℤ)*d by omega]
    exact dvd_add (hp.divides (lo_mem hp.ne) hit) (dvd_mul_left ..)
  intro x low high dv
  apply mem_insert_of_mem
  apply (hp.mem_iff (lo_mem hp.ne)).mpr
  refine ⟨by omega,by omega,?_⟩
  rw [show x-lo P = x-y - (g : ℤ)*d by omega]
  exact dvd_sub dv (dvd_mul_left ..)

private def facing (h r : ℕ) (X : Block) : Prop :=
  ∃ (d : ℕ) (y : ℤ), Shape h r d y X

private theorem orient (n : ℕ) (hx : LargeHeightGap.Close h r X) :
    facing h r X ∨ facing h r (reflected n X) := by
  obtain ⟨P,y,d,g,rfl,_,hp,len,hg,up,side⟩ := hx
  rcases side with e | e
  · exact Or.inl ⟨d,y,shape_of hp len hg up e⟩
  have first : lo (reflected n P) = mirror n (hi P) := by
    have hit : mirror n (hi P) ∈ reflected n P :=
      mem_reflected.mpr (by rw [mirror_mirror]; exact hi_mem hp.ne)
    apply le_antisymm (lo_le hit)
    have high := le_hi (mem_reflected.mp (lo_mem (hp.reverse n).ne))
    unfold mirror at high ⊢
    omega
  right
  refine ⟨d,mirror n y,?_⟩
  rw [show reflected n (insert y P) = insert (mirror n y) (reflected n P) by
    unfold reflected
    rw [image_insert]]
  apply shape_of (hp.reverse n) (by rw [reflected_card]; exact len) hg up
  rw [first]
  unfold mirror
  omega

/-- When both labels have the same orientation, positions r and r+1
after the later label must belong to both rows. If the later label
also belongs to both, the next point of their intersection lies in
the gap. -/
private theorem conflict (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9)
    (hx : Shape h r d y X) (hy : Shape h r d z Y) (hap : AP (X ∩ Y))
    (dv : (d : ℤ) ∣ z-y) (sep : y = z ∨ y + (r : ℤ)*d ≤ z)
    (endpt : z + (r : ℤ)*d + d ≤ y + (h : ℤ)*d) : False := by
  have hd := hx.pos
  have nd : (0 : ℤ) ≤ d := by omega
  have rd : 2*(d : ℤ) ≤ (r : ℤ)*d := mul_le_mul_of_nonneg_right (by omega) nd
  have span : (r : ℤ)*d + d ≤ (h : ℤ)*d := by
    have w := mul_le_mul_of_nonneg_right (show (r : ℤ)+1 ≤ h by omega) nd
    rw [add_mul,one_mul] at w
    exact w
  have both : z ∈ X ∩ Y := by
    refine mem_inter.mpr ⟨?_,hy.label⟩
    rcases sep with e | le
    · exact e ▸ hx.label
    exact hx.full _ le (by omega) dv
  have mul : (d : ℤ) ∣ (r : ℤ)*d := dvd_mul_left ..
  have mul' := dvd_add mul (dvd_refl (d : ℤ))
  have first : z + (r : ℤ)*d ∈ X ∩ Y := by
    refine mem_inter.mpr ⟨hx.full _ (by omega) (by omega) ?_,
      hy.full _ (by omega) (by omega) ?_⟩
    · rw [show z + (r : ℤ)*d - y = (z-y) + (r : ℤ)*d by omega]
      exact dvd_add dv mul
    rw [show z + (r : ℤ)*d - z = (r : ℤ)*d by omega]
    exact mul
  have second : z + (r : ℤ)*d + d ∈ X ∩ Y := by
    refine mem_inter.mpr ⟨hx.full _ (by omega) endpt ?_,hy.full _ (by omega) (by omega) ?_⟩
    · rw [show z + (r : ℤ)*d + d - y = (z-y) + ((r : ℤ)*d+d) by omega]
      exact dvd_add dv mul'
    rw [show z + (r : ℤ)*d + d - z = (r : ℤ)*d + d by omega]
    exact mul'
  obtain ⟨e,he⟩ := hap
  have ep := he.pos
  have es := he.sep first second (by omega)
  have hit := he.next both first (by omega)
  have := hy.gap _ (mem_inter.mp hit).2 (by omega)
  omega

/-- The grid index of a label is the index of its interval of d
consecutive board positions. Two intersecting rows with this step
have the same offset within those intervals. -/
private theorem offset (hx : Shape h r d y X) (hy : Shape h r d z Y)
    (hap : AP (X ∩ Y)) (ly : (q : ℤ)*d < y) (uy : y ≤ (q : ℤ)*d + d)
    (lz : (t : ℤ)*d < z) (uz : z ≤ (t : ℤ)*d + d) :
    (d : ℤ) ∣ z-y ∧ y - (q : ℤ)*d = z - (t : ℤ)*d := by
  obtain ⟨x,hit⟩ := hap.ne
  obtain ⟨xs,xt⟩ := mem_inter.mp hit
  have dv : (d : ℤ) ∣ z-y := by
    rw [show z-y = (x-y)-(x-z) by omega]
    exact dvd_sub (hx.res _ xs) (hy.res _ xt)
  refine ⟨dv,?_⟩
  have diff : (d : ℤ) ∣ (z - (t : ℤ)*d) - (y - (q : ℤ)*d) := by
    rw [show (z - (t : ℤ)*d) - (y - (q : ℤ)*d) = (z-y) + ((q : ℤ)-t)*d by ring]
    exact dvd_add dv (dvd_mul_left ..)
  rcases lt_trichotomy (y - (q : ℤ)*d) (z - (t : ℤ)*d) with lt | eq | gt
  · have := Int.le_of_dvd (by omega) diff
    omega
  · exact eq
  have neg := dvd_neg.mpr diff
  have := Int.le_of_dvd (by omega) neg
  omega

private def Tag (h r d j k a : ℕ) (X : Block) : Prop :=
  ∃ (y : ℤ) (q : ℕ), Shape h r d y X ∧ q = k + r*a ∧
    j*(h-r) ≤ q ∧ q < (j+1)*(h-r) ∧
    (q : ℤ)*d < y ∧ y ≤ (q : ℤ)*d + d

private theorem ordered (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9)
    (hx : Tag h r d j k a X) (hy : Tag h r d j k b Y)
    (ab : a ≤ b) (hap : AP (X ∩ Y)) : False := by
  obtain ⟨y,q,sx,eq,lq,_,ly,uy⟩ := hx
  obtain ⟨z,t,sy,et,_,ut,lz,uz⟩ := hy
  obtain ⟨dv,same⟩ := offset sx sy hap ly uy lz uz
  have hd := sx.pos
  have nd : (0 : ℤ) ≤ d := by omega
  apply conflict hh hr hu sx sy hap dv
  · rcases ab.eq_or_lt with e | lt
    · have qt : q = t := by rw [eq,et,e]
      rw [qt] at same
      exact Or.inl (by omega)
    have bound := Nat.mul_le_mul_left r (show a+1 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound
    have step := mul_le_mul_of_nonneg_right (show (q : ℤ)+r ≤ t by omega) nd
    rw [add_mul] at step
    exact Or.inr (by omega)
  rw [Nat.add_mul,Nat.one_mul] at ut
  have room := mul_le_mul_of_nonneg_right
    (show (t : ℤ)+r+1 ≤ (q : ℤ)+h by omega) nd
  simp only [add_mul,one_mul] at room
  omega

private def bucket (F : Family) (h r d j k : ℕ) :=
  F.filter (fun X => ∃ a, Tag h r d j k a X)

private theorem unique (hf : Good F) (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9) :
    (bucket F h r d j k).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨hs',a,sa⟩ := mem_filter.mp hs
  obtain ⟨ht',b,tb⟩ := mem_filter.mp ht
  by_contra ne
  rcases le_total a b with ab | ba
  · exact ordered hh hr hu sa tb ab (hf hs' ht' ne)
  exact ordered hh hr hu tb sa ba (hf ht' hs' (Ne.symm ne))

private def bins (n h r d : ℕ) := range (1+((n-1)/d-h)/(h-r))

private theorem locate (hb : Inside n F) (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9)
    (hx : X ∈ F) (s : Shape h r d y X) :
    d ∈ Icc 1 ((n-1)/h) ∧ ∃ j ∈ bins n h r d, ∃ k ∈ range r, X ∈ bucket F h r d j k := by
  have hd := s.pos
  have nd : (0 : ℤ) ≤ d := by omega
  have lower := (mem_board.mp (hb hx s.label)).1
  have upper : y + (h : ℤ)*d ≤ n := by
    refine (mem_board.mp (hb hx (s.full _ ?_ le_rfl ?_))).2
    · have := mul_le_mul_of_nonneg_right (show (r : ℤ) ≤ h by omega) nd
      omega
    rw [show y + (h : ℤ)*d - y = (h : ℤ)*d by omega]
    exact dvd_mul_left ..
  let q := (y-1).toNat / d
  have ql : q*d ≤ (y-1).toNat := Nat.div_mul_le_self _ _
  have qu : (y-1).toNat < (q+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self q)
  rw [Nat.add_mul,Nat.one_mul] at qu
  have l : ((q*d : ℕ) : ℤ) < y := by omega
  have u : y ≤ ((q*d : ℕ) : ℤ) + d := by omega
  push_cast at l u
  have span : ((q*d : ℕ) : ℤ) + ((h*d : ℕ) : ℤ) < n := by
    push_cast
    omega
  have room : (q+h)*d ≤ n-1 := by rw [Nat.add_mul]; omega
  have endpt := (Nat.le_div_iff_mul_le hd).mpr room
  let j := q/(h-r)
  have len : 0 < h-r := by omega
  have limit : j ≤ ((n-1)/d-h)/(h-r) :=
    Nat.div_le_div_right (show q ≤ (n-1)/d-h by omega)
  have jl : j*(h-r) ≤ q := Nat.div_mul_le_self _ _
  have ju : q < (j+1)*(h-r) :=
    (Nat.div_lt_iff_lt_mul len).mp (Nat.lt_succ_self j)
  refine ⟨mem_Icc.mpr ⟨hd,?_⟩,j,mem_range.mpr (by omega),
    q%r,mem_range.mpr (Nat.mod_lt q (by omega)),?_⟩
  · apply (Nat.le_div_iff_mul_le (show 0 < h by omega)).mpr
    rw [Nat.mul_comm]
    rw [Nat.add_mul] at room
    omega
  exact mem_filter.mpr ⟨hx,q/r,⟨y,q,s,(Nat.mod_add_div q r).symm,jl,ju,l,u⟩⟩

private theorem side (hf : Good F) (hb : Inside n F)
    (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9) :
    (F.filter (facing h r)).card ≤
      r * (∑ d ∈ Icc 1 ((n-1)/h), (1+((n-1)/d-h)/(h-r))) := by
  have cover : F.filter (facing h r) ⊆ (Icc 1 ((n-1)/h)).biUnion
      (fun d => (bins n h r d).biUnion (fun j => (range r).biUnion (bucket F h r d j))) := by
    intro X hx
    obtain ⟨inF,d,y,shape⟩ := mem_filter.mp hx
    obtain ⟨dmem,j,jmem,k,kmem,hit⟩ := locate hb hh hr hu inF shape
    exact mem_biUnion.mpr ⟨d,dmem,mem_biUnion.mpr ⟨j,jmem,mem_biUnion.mpr ⟨k,kmem,hit⟩⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ bins n h r d, r := by
      apply sum_le_sum
      intro j _
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _k ∈ range r, (1 : ℕ) := sum_le_sum (fun _ _ => unique hf hh hr hu)
        _ = r := by simp
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold bins; rw [card_range,Nat.mul_comm]

/-- Clustered multiplicity for on-grid labels at gaps two through r,
with the two orientations counted separately. -/
theorem multiplicity (hf : Good F) (hb : Inside n F)
    (hh : 10 ≤ h) (hr : 2 ≤ r) (hu : r ≤ 9) :
    (F.filter (LargeHeightGap.Close h r)).card ≤
      2*r*(∑ d ∈ Icc 1 ((n-1)/h), (1+((n-1)/d-h)/(h-r))) := by
  have cover : F.filter (LargeHeightGap.Close h r) ⊆
      F.filter (facing h r) ∪ reflect n ((reflect n F).filter (facing h r)) := by
    intro X hx
    obtain ⟨inF,close⟩ := mem_filter.mp hx
    rcases orient n close with left | right
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨inF,left⟩))
    refine mem_union.mpr (Or.inr (mem_reflect.mpr (mem_filter.mpr ⟨?_,right⟩)))
    rw [mem_reflect,reflected_reflected]
    exact inF
  rw [mul_assoc,two_mul]
  refine (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add (side hf hb hh hr hu) ?_))
  rw [reflect_card]
  exact side (hf.reverse n) hb.reverse hh hr hu

end
end Conjectures.Erdos272.Middle.LargeHeightAnyLabels
