module

public import LeanNext.GramBridgePool

/-!
Window counts for a row of size sixteen with a thirteen-term core.
Windows of eight or more terms must be on the core lattice. A row
with any off-lattice label can therefore be priced on at most
fifteen points for these windows. On the lattice, when neither
position two steps beyond the endpoints is present, the smallest
possible noncore step is three times the core step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset TriplePrice
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

variable {X P Q R : Block} {j e d : ℕ}

private def wire (X P : Block) : Block :=
  X.filter fun x => (step P:ℤ) ∣ x-lo P

private theorem coreWire (hp : Longest X P) : Longest (wire X P) P := by
  refine ⟨fun x hx => mem_filter.mpr ⟨hp.sub hx,hp.ap.line.divides (lo_mem hp.ap.ne) hx⟩,
    hp.ap,?_⟩
  intro R hr ap
  exact hp.longest (hr.trans (filter_subset ..)) ap

private theorem wireCount (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (off : ¬ ∀ x ∈ X, (step P:ℤ) ∣ x-lo P) :
    13 ≤ (wire X P).card ∧ (wire X P).card ≤ 15 := by
  have low := card_le_card (coreWire hp).sub
  by_contra! h
  have eq := eq_of_subset_of_card_le (show wire X P ⊆ X from filter_subset ..) (by omega)
  apply off
  intro x hx
  have mem : x ∈ wire X P := eq.symm ▸ hx
  exact (mem_filter.mp mem).2

private theorem onWire (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (large : 7 ≤ j) (hq : Q ∈ grids X j) :
    Q ∈ grids (wire X P) j ∧ step P ∣ step Q ∧ 5 ≤ (P ∩ Q).card := by
  obtain ⟨sub,nq,ap⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have count := card_union_add_card_inter P Q
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have line := (hp.ap.inter ap ne).line
  have eq := Twelve.step_of_dense ap.line line inter_subset_right (by omega)
  have dv := hp.ap.line.dvd_of_subset line inter_subset_left (by omega)
  rw [eq] at dv
  refine ⟨mem_grids.mpr ⟨?_,nq,ap⟩,dv,by omega⟩
  obtain ⟨z,hz⟩ := ne
  obtain ⟨zp,zq⟩ := mem_inter.mp hz
  intro x hx
  refine mem_filter.mpr ⟨sub hx,?_⟩
  rw [show x-lo P = (x-z)+(z-lo P) by ring]
  exact dvd_add ((Int.natCast_dvd_natCast.mpr dv).trans (ap.line.divides zq hx))
    (hp.ap.line.divides (lo_mem hp.ap.ne) zp)

private theorem coarse (hp : Longest X P) (core : P.card = 13) (line : Line R e)
    (sep : 2*step P ≤ e) : (P ∩ R).card ≤ 7 ∧
    (3*step P ≤ e → (P ∩ R).card ≤ 5) ∧ (5 ≤ (P ∩ R).card → e < 4*step P) := by
  by_cases big : 5 ≤ (P ∩ R).card
  case neg => omega
  have ne : (P ∩ R).Nonempty := card_pos.mp (by omega)
  have ap : AP R := ⟨e,line⟩
  have li := (hp.ap.inter ap ne).line
  have le := Nat.le_of_dvd li.pos (line.dvd_of_subset li inter_subset_right (by omega))
  have four := width_step (k := 4) hp.ap.line li inter_subset_left (by omega)
  refine ⟨?_,?_,by omega⟩
  · by_contra! high
    have two := width_step (k := 2) hp.ap.line li inter_subset_left (by omega)
    omega
  intro triple
  by_contra! high
  have three := width_step (k := 3) hp.ap.line li inter_subset_left (by omega)
  omega

private theorem rates (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (large : 7 ≤ j) (hq : Q ∈ grids X j \ grids P j) :
    step Q = 2*step P ∨ (step Q = 3*step P ∧ (P ∩ Q).card ≤ 5) := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hq
  obtain ⟨_,dv,big⟩ := onWire hp size core large hq
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have diff := outside_step hp hq out ne
  have pos := hp.ap.line.pos
  have eq := (mem_grids.mp hq).2.2.line
  have qp := eq.pos
  obtain ⟨t,ht⟩ := dv
  have two : 2 ≤ t := by
    by_contra! less
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · rw [Nat.mul_zero] at ht
      omega
    rw [Nat.mul_one] at ht
    exact diff ht
  have low := Nat.mul_le_mul_left (step P) two
  obtain ⟨_,cap,high⟩ := coarse hp core eq (by omega)
  have top := high big
  have lt : t < 4 := by
    by_contra! large
    have := Nat.mul_le_mul_left (step P) large
    omega
  rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
  · exact .inl (by omega)
  exact .inr ⟨by omega,cap (by omega)⟩

private theorem twice (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (large : 8 ≤ j) (hq : Q ∈ grids X j \ grids P j) : step Q = 2*step P := by
  rcases rates hp size core (by omega) hq with good|bad
  · exact good
  obtain ⟨sub,nq,_⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  have room := card_le_card (union_subset hp.sub sub)
  have count := card_union_add_card_inter P Q
  omega

private theorem eight (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    {m : ℕ} (low : 15 ≤ m) (high : m ≤ 16) (room : (wire X P).card ≤ m) :
    (grids X 8).card ≤ m-9 := by
  have count : (grids X 8 \ grids P 8).card ≤ (m-6)-8 := by
    refine pool (X := wire X P) (j := 8) (e := 2*step P) (c := m-6)
      ?_ (by decide) (by omega) ?_ ?_ ?_
    · intro Q hq
      exact (onWire hp size core (by decide) (mem_sdiff.mp hq).1).1
    · intro Q hq R hr
      obtain ⟨sq,nq,_⟩ := mem_grids.mp (mem_sdiff.mp hq).1
      obtain ⟨sr,nr,_⟩ := mem_grids.mp (mem_sdiff.mp hr).1
      have both := card_le_card (union_subset sq sr)
      have total := card_union_add_card_inter Q R
      exact card_pos.mp (by omega)
    · intro Q hq
      exact twice hp size core (by decide) hq
    intro R hr line
    have cap := (coarse hp core line le_rfl).1
    have both := card_le_card (union_subset (coreWire hp).sub hr)
    have total := card_union_add_card_inter P R
    omega
  have total := combined hp (by decide : 0 < 8) (by omega) (by omega) count
  omega

theorem threeBase (hp : Longest X P) (size : X.card = 16) (core : P.card = 13) :
    (grids X 8).card ≤ 7 ∧ (grids X 9).card ≤ 5 := by
  have room := card_le_card (show wire X P ⊆ X from filter_subset ..)
  have low := eight hp size core (m := 16) (by decide) (by decide) (by omega)
  have high := nine hp (by omega) (by omega) (by omega)
  omega

theorem threeOff (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (off : ¬ ∀ x ∈ X, (step P:ℤ) ∣ x-lo P) :
    (grids X 7).card ≤ 9 ∧ (grids X 8).card ≤ 6 ∧ (grids X 9).card ≤ 4 := by
  obtain ⟨low,high⟩ := wireCount hp size core off
  have seven : grids X 7 ⊆ grids (wire X P) 7 := fun _ hq =>
    (onWire hp size core (by decide) hq).1
  have sevenBound := (card_le_card seven).trans
    (Denominator.count_le (wire X P) 7 (by decide))
  have sevenCap : A (wire X P).card 7 ≤ 9 := by
    rcases (show (wire X P).card = 13 ∨ (wire X P).card = 14 ∨ (wire X P).card = 15
      by omega) with e|e|e <;> rw [e,← GapCount.step_sum] <;> decide
  have mid := eight hp size core (m := 15) (by decide) (by decide) high
  have nineSub : grids X 9 ⊆ grids P 9 := by
    intro Q hq
    have sub := (onWire hp size core (by decide) hq).1
    exact mem_grids.mpr ⟨LargeHeight.included (coreWire hp) sub (by omega),
      (mem_grids.mp hq).2⟩
  have nineBound := (card_le_card nineSub).trans (Denominator.count_le P 9 (by decide))
  rw [LargeHeight.one_step (by omega : 9 ≤ P.card) (by omega)] at nineBound
  omega

private theorem adjacent (x : ℤ) (hd : 0 < d) : Line ({x,x+d} : Block) d := by
  have eq : seqAP x d 2 = {x,x+d} := by
    rw [seqAP,show range 2 = {1,0} by decide,image_insert,image_singleton]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.pair_comm ..
  rw [← eq]
  exact seqAP_line x hd (by decide)

private theorem boundary (hp : Longest X P) (lp : Line P d)
    {y : ℤ} (hy : y ∈ X) (out : y ∉ P) (dv : (d:ℤ) ∣ y-lo P)
    (close : lo P-2*(d:ℤ) ≤ y) (close' : y ≤ hi P+2*(d:ℤ)) :
    lo P = y + 2*(d:ℤ) ∨ hi P = y - 2*(d:ℤ) := by
  have side : y < lo P ∨ hi P < y := by
    by_contra! inside
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨inside.1,inside.2,dv⟩)
  rcases side with l|r
  · have mult : (d:ℤ) ∣ lo P-y := by simpa using dvd_neg.mpr dv
    have le := Int.le_of_dvd (sub_pos.mpr l) mult
    by_cases one : y+(d:ℤ) = lo P
    · have adj := adjacent y lp.pos
      rw [one] at adj
      have sub : ({y,lo P} : Block) ⊆ X :=
        insert_subset hy (singleton_subset_iff.mpr (hp.sub (lo_mem lp.ne)))
      exact False.elim (out (hp.no_extend lp adj sub (lo_mem lp.ne) (by simp) (by simp)))
    have := Int.le_of_dvd (show 0 < lo P-y-d by omega) (dvd_sub mult (dvd_refl _))
    exact .inl (by omega)
  have mult : (d:ℤ) ∣ y-hi P := by
    simpa using dvd_sub dv (lp.divides (lo_mem lp.ne) (hi_mem lp.ne))
  have le := Int.le_of_dvd (sub_pos.mpr r) mult
  by_cases one : hi P+(d:ℤ) = y
  · have adj := adjacent (hi P) lp.pos
    rw [one] at adj
    have sub : ({hi P,y} : Block) ⊆ X :=
      insert_subset (hp.sub (hi_mem lp.ne)) (singleton_subset_iff.mpr hy)
    exact False.elim (out (hp.no_extend lp adj sub (hi_mem lp.ne) (by simp) (by simp)))
  have := Int.le_of_dvd (show 0 < y-hi P-d by omega) (dvd_sub mult (dvd_refl _))
  exact .inr (by omega)

def TwoBeyond (X P : Block) : Prop :=
  ∃ y ∈ X, y ∉ P ∧ (lo P = y+2*(step P:ℤ) ∨ hi P = y-2*(step P:ℤ))

private theorem cross (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (large : 7 ≤ j) (hq : Q ∈ grids X j \ grids P j) (eq : step Q = 2*step P) :
    TwoBeyond X P := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hq
  obtain ⟨onW,_,big⟩ := onWire hp size core large hq
  obtain ⟨sub,nq,ap⟩ := mem_grids.mp hq
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have outside : ¬ Q ⊆ P := fun bad => out (mem_grids.mpr ⟨bad,nq,ap⟩)
  obtain ⟨y,hy,outY⟩ := not_subset.mp outside
  have lp := hp.ap.line
  have lq := ap.line
  have dv (z : ℤ) (hz : z ∈ Q) : (step P:ℤ) ∣ z-lo P :=
    (mem_filter.mp ((mem_grids.mp onW).1 hz)).2
  have side : y < lo P ∨ hi P < y := by
    by_contra! h
    exact outY ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,dv y hy⟩)
  have cast : (step Q:ℤ) = 2*(step P:ℤ) := by omega
  rcases side with l|r
  · obtain ⟨p,q⟩ := mem_inter.mp (lo_mem ne)
    have prev := lq.prev hy q (l.trans_le (lo_le p))
    have miss : lo (P ∩ Q)-(step Q:ℤ) ∉ P := by
      intro hit
      have le := lo_le (mem_inter.mpr ⟨hit,prev⟩)
      have pos := lq.pos
      omega
    have low := lo_le p
    have high := le_hi p
    refine ⟨_,sub prev,miss,boundary hp lp (sub prev) miss (dv _ prev) ?_ ?_⟩ <;> omega
  obtain ⟨p,q⟩ := mem_inter.mp (hi_mem ne)
  have succ := lq.next q hy ((le_hi p).trans_lt r)
  have miss : hi (P ∩ Q)+(step Q:ℤ) ∉ P := by
    intro hit
    have le := le_hi (mem_inter.mpr ⟨hit,succ⟩)
    have pos := lq.pos
    omega
  have low := lo_le p
  have high := le_hi p
  refine ⟨_,sub succ,miss,boundary hp lp (sub succ) miss (dv _ succ) ?_ ?_⟩ <;> omega

theorem threeFar (hp : Longest X P) (size : X.card = 16) (core : P.card = 13)
    (far : ¬ TwoBeyond X P) :
    (grids X 7).card ≤ 7 ∧ (grids X 8).card ≤ 5 ∧ (grids X 9).card ≤ 4 := by
  have triple (Q : Block) (hq : Q ∈ grids X 7 \ grids P 7) :
      step Q = 3*step P ∧ P ∪ Q = X := by
    have rate := rates hp size core (by decide) hq
    have h := rate.resolve_left (fun eq => far (cross hp size core (by decide) hq eq))
    obtain ⟨sub,nq,_⟩ := mem_grids.mp (mem_sdiff.mp hq).1
    have total := card_union_add_card_inter P Q
    exact ⟨h.1,eq_of_subset_of_card_le (union_subset hp.sub sub) (by omega)⟩
  have count : (grids X 7 \ grids P 7).card ≤ 8-7 := by
    refine pool (j := 7) (e := 3*step P) (c := 8) (X := X)
      sdiff_subset (by decide) (by decide) ?_ (fun Q hq => (triple Q hq).1) ?_
    · intro Q hq R hr
      have miss : ¬ X ⊆ P := fun h => by have := card_le_card h; omega
      obtain ⟨x,hx,out⟩ := not_subset.mp miss
      have xq : x ∈ P ∪ Q := (triple Q hq).2.symm ▸ hx
      have xr : x ∈ P ∪ R := (triple R hr).2.symm ▸ hx
      exact ⟨x,mem_inter.mpr ⟨(mem_union.mp xq).resolve_left out,
        (mem_union.mp xr).resolve_left out⟩⟩
    intro R sub line
    have cap := (coarse hp core line (by omega)).2.1 le_rfl
    have room := card_le_card (union_subset hp.sub sub)
    have total := card_union_add_card_inter P R
    omega
  have seven := combined hp (by decide : 0 < 7) (by omega) (by omega) count
  have higher (i : ℕ) (low : 8 ≤ i) (high : i ≤ 9) : (grids X i).card ≤ P.card-i := by
    have sub : grids X i ⊆ grids P i := by
      intro Q hq
      by_contra out
      have miss := mem_sdiff.mpr ⟨hq,out⟩
      exact far (cross hp size core (by omega) miss (twice hp size core low miss))
    have bound := (card_le_card sub).trans (Denominator.count_le P i (by omega))
    rwa [LargeHeight.one_step (by omega : i ≤ P.card) (by omega)] at bound
  have eight := higher 8 (by decide) (by decide)
  have nine := higher 9 (by decide) (by decide)
  omega

end
end Conjectures.Erdos272.Middle.GramBridge
