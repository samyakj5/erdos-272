module

public import LeanNext.LargeClose

/-!
The near, on-residue part of the single-label multiplicity argument
in paper/tex/large.tex, Section lg:one. On either side the label forces
two fixed consecutive positions of its core. Distinct rows with the
same step intersect, so their labels lie in the same residue class.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeLabels
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {X Y : Block} {n h d i : ℕ} {s : ℤ}

/-- The label on the left is the start of the length-h span. -/
private def left (h d : ℕ) (s : ℤ) (X : Block) : Prop :=
  s ∈ X ∧ s + (h : ℤ)*d - 2*(d : ℤ) ∈ X ∧ s + (h : ℤ)*d - d ∈ X ∧
  ∀ z ∈ X, s < z → s + 2*(d : ℤ) ≤ z

/-- With the label on the right the start is h steps before it. -/
private def right (h d : ℕ) (s : ℤ) (X : Block) : Prop :=
  s + (h : ℤ)*d ∈ X ∧ s + (d : ℤ) ∈ X ∧ s + 2*(d : ℤ) ∈ X ∧
  ∀ z ∈ X, z < s + (h : ℤ)*d → z + 2*(d : ℤ) ≤ s + (h : ℤ)*d

private theorem left_conflict (hh : 10 ≤ h) (hd : 0 < d) (ha : AP (X ∩ Y))
    (hx : left h d s X) (hy : left h d s Y) : False := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨xa,xb,xc,gap⟩ := hx
  obtain ⟨ya,yb,yc,_⟩ := hy
  have hm := mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ h by omega)
    (show (0 : ℤ) ≤ d by omega)
  have a := mem_inter.mpr ⟨xa,ya⟩
  have b := mem_inter.mpr ⟨xb,yb⟩
  have c := mem_inter.mpr ⟨xc,yc⟩
  have ep := he.pos
  have es := he.sep b c (by omega)
  have succmem := he.next a b (by omega)
  have := gap _ (mem_inter.mp succmem).1 (by omega)
  omega

private theorem right_conflict (hh : 10 ≤ h) (hd : 0 < d) (ha : AP (X ∩ Y))
    (hx : right h d s X) (hy : right h d s Y) : False := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨xa,xb,xc,gap⟩ := hx
  obtain ⟨ya,yb,yc,_⟩ := hy
  have hm := mul_le_mul_of_nonneg_right (show (10 : ℤ) ≤ h by omega)
    (show (0 : ℤ) ≤ d by omega)
  have a := mem_inter.mpr ⟨xa,ya⟩
  have b := mem_inter.mpr ⟨xb,yb⟩
  have c := mem_inter.mpr ⟨xc,yc⟩
  have ep := he.pos
  have es := he.sep b c (by omega)
  have prev := he.prev c a (by omega)
  have := gap _ (mem_inter.mp prev).1 (by omega)
  omega

private def slot (d i : ℕ) (A : ℤ → Block → Prop) (X : Block) : Prop :=
  ∃ s : ℤ, (i : ℤ)*d < s ∧ s ≤ (i : ℤ)*d + d ∧
    (∀ z ∈ X, (d : ℤ) ∣ z - s) ∧ A s X

private theorem one_slot (hf : Good F) (A : ℤ → Block → Prop)
    (conflict : ∀ {S T : Block} {x : ℤ}, AP (S ∩ T) → A x S → A x T → False) :
    (F.filter (slot d i A)).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hs T ht
  obtain ⟨hs',x,lx,ux,rx,ax⟩ := mem_filter.mp hs
  obtain ⟨ht',y,ly,uy,ry,ay⟩ := mem_filter.mp ht
  by_contra hne
  have hap := hf hs' ht' hne
  obtain ⟨z,hz⟩ := hap.ne
  obtain ⟨zs,zt⟩ := mem_inter.mp hz
  have eq : x = y := by
    rcases lt_trichotomy x y with hl | he | hr
    · have div : (d : ℤ) ∣ y - x := by
        rw [show y - x = (z-x) - (z-y) by ring]
        exact dvd_sub (rx z zs) (ry z zt)
      have := Int.le_of_dvd (by omega) div
      omega
    · exact he
    · have div : (d : ℤ) ∣ x - y := by
        rw [show x - y = (z-y) - (z-x) by ring]
        exact dvd_sub (ry z zt) (rx z zs)
      have := Int.le_of_dvd (by omega) div
      omega
  exact conflict hap ax (eq.symm ▸ ay)

private theorem locate {A : ℤ → Block → Prop} (hh : 10 ≤ h) (hd : 0 < d)
    (lower : 1 ≤ s) (upper : s + (h : ℤ)*d ≤ n)
    (cong : ∀ z ∈ X, (d : ℤ) ∣ z - s) (ha : A s X) :
    d ∈ Icc 1 ((n-1)/h) ∧ ∃ i ∈ range ((n-1)/d + 1 - h), slot d i A X := by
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
  refine ⟨mem_Icc.mpr ⟨hd,?_⟩,j,mem_range.mpr (by omega),s,l,u,cong,ha⟩
  apply (Nat.le_div_iff_mul_le (show 0 < h by omega)).mpr
  rw [Nat.mul_comm]
  rw [Nat.add_mul] at room
  omega

private def pair (F : Family) (h d i : ℕ) : Family :=
  (F.filter (slot d i (left h d))) ∪ (F.filter (slot d i (right h d)))

private theorem placed (hb : Inside n F) (hh : 10 ≤ h) (hx : X ∈ F)
    (hn : LargeClose.Near h X) :
    ∃ d ∈ Icc 1 ((n-1)/h), ∃ i ∈ range ((n-1)/d + 1 - h), X ∈ pair F h d i := by
  obtain ⟨P,y,d,g,rfl,_,line,len,glo,ghi,side⟩ := hn
  have hd := line.pos
  have nd : (0 : ℤ) ≤ d := by omega
  have gl : 2*(d : ℤ) ≤ (g : ℤ)*d :=
    mul_le_mul_of_nonneg_right (by omega) nd
  have gu : (g : ℤ)*d ≤ (h : ℤ)*d - 2*(d : ℤ) := by
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by omega) nd
  have width : (h : ℤ)*d - 2*(d : ℤ) ≤ hi P - lo P := by
    rw [line.width,← sub_mul]
    exact mul_le_mul_of_nonneg_right (by omega) nd
  have first := lo_mem line.ne
  have last := hi_mem line.ne
  have py := mem_board.mp (hb hx (mem_insert_self y P))
  have pl := mem_board.mp (hb hx (mem_insert_of_mem first))
  have pu := mem_board.mp (hb hx (mem_insert_of_mem last))
  rcases side with hleft | hright
  · have a : left h d y (insert y P) := by
      refine ⟨mem_insert_self ..,mem_insert_of_mem ?_,mem_insert_of_mem ?_,?_⟩
      · apply (line.mem_iff first).mpr
        refine ⟨by omega,by omega,(h : ℤ)-2-g,?_⟩
        rw [hleft]
        ring
      · apply (line.mem_iff first).mpr
        refine ⟨by omega,by omega,(h : ℤ)-1-g,?_⟩
        rw [hleft]
        ring
      intro z hz lt
      have hp := lo_le ((mem_insert.mp hz).resolve_left (by omega))
      omega
    have congr : ∀ z ∈ insert y P, (d : ℤ) ∣ z-y := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · simp
      rw [show z-y = z-lo P + (g : ℤ)*d by omega]
      exact dvd_add (line.divides first h) (dvd_mul_left ..)
    obtain ⟨dmem,i,imem,slotmem⟩ := locate hh hd py.1 (by omega : y + (h : ℤ)*d ≤ n) congr a
    exact ⟨d,dmem,i,imem,mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,slotmem⟩))⟩
  · have a : right h d (y - (h : ℤ)*d) (insert y P) := by
      refine ⟨?_,mem_insert_of_mem ?_,mem_insert_of_mem ?_,?_⟩
      · rw [sub_add_cancel]
        exact mem_insert_self ..
      · apply (line.mem_iff last).mpr
        refine ⟨by omega,by omega,(g : ℤ)+1-h,?_⟩
        rw [hright]
        ring
      · apply (line.mem_iff last).mpr
        refine ⟨by omega,by omega,(g : ℤ)+2-h,?_⟩
        rw [hright]
        ring
      intro z hz lt
      have hp := le_hi ((mem_insert.mp hz).resolve_left (by omega))
      omega
    have congr : ∀ z ∈ insert y P, (d : ℤ) ∣ z-(y-(h : ℤ)*d) := by
      intro z hz
      rcases mem_insert.mp hz with e | hp
      · exact ⟨h, by rw [e]; ring⟩
      rw [show z-(y-(h : ℤ)*d) = z-hi P + ((h : ℤ)-g)*d by rw [hright]; ring]
      exact dvd_add (line.divides last hp) (dvd_mul_left ..)
    obtain ⟨dmem,i,imem,slotmem⟩ := locate hh hd
      (by omega : 1 ≤ y - (h : ℤ)*d) (by omega : y - (h : ℤ)*d + (h : ℤ)*d ≤ n) congr a
    exact ⟨d,dmem,i,imem,mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,slotmem⟩))⟩

/-- For each step d an interval of d possible starts contains at most
one label per orientation. A span of h steps consumes hd board units. -/
theorem multiplicity (hf : Good F) (hb : Inside n F) (hh : 10 ≤ h) :
    (F.filter (LargeClose.Near h)).card ≤
      2 * (∑ d ∈ Icc 1 ((n-1)/h), ((n-1)/d + 1 - h)) := by
  let slots (d : ℕ) := range ((n-1)/d + 1 - h)
  have cover : F.filter (LargeClose.Near h) ⊆
      (Icc 1 ((n-1)/h)).biUnion (fun d => (slots d).biUnion (pair F h d)) := by
    intro X hx
    obtain ⟨inF,near⟩ := mem_filter.mp hx
    obtain ⟨d,hd,i,hi,mem⟩ := placed hb hh inF near
    exact mem_biUnion.mpr ⟨d,hd,mem_biUnion.mpr ⟨i,hi,mem⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have pos : 0 < d := (mem_Icc.mp hd).1
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ slots d, 2 := by
      apply sum_le_sum
      intro i _
      unfold pair
      exact (card_union_le ..).trans (Nat.add_le_add
        (one_slot hf (left h d) (fun a b c => left_conflict hh pos a b c))
        (one_slot hf (right h d) (fun a b c => right_conflict hh pos a b c)))
    _ = _ := by rw [sum_const,smul_eq_mul]; unfold slots; rw [card_range,Nat.mul_comm]

end
end Conjectures.Erdos272.Middle.LargeLabels
