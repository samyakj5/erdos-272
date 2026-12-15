module

public import LeanNext.LargeHeightGap

/-!
Individual integral-label correction for Proposition lg:high,
paper/tex/large.tex, lines 167–182 and 1986–1989. For each possible
step s in units of the core step, all pairs spanned together with
the extra point are in one residue stripe. Even a segment taken
from the far end of the core has the required stripe size bound.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightAnyLabel
open Finset TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {P X U Q T : Block} {y a b : ℤ} {d e g h r s : ℕ}

private def stripe (U : Block) (y : ℤ) (d s : ℕ) : Block :=
  U.filter fun x => ((d*s : ℕ) : ℤ) ∣ x-y

private def triples (U : Block) (y : ℤ) : Family :=
  (powersetCard 2 U).image fun T => insert y T

private def charge (U : Block) (y : ℤ) (d r s : ℕ) : Family :=
  if r < s then triples (stripe U y d s) y else ∅

private theorem stripe_line (lu : Line U d) (pos : 0 < s)
    (ne : (stripe U y d s).Nonempty) : Line (stripe U y d s) (d*s) := by
  have mult : (d : ℤ) ∣ ((d*s : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_right d s)
  refine ⟨Nat.mul_pos lu.pos pos,ne,?_,?_⟩
  · intro x z hx hz
    rw [show z-x = (z-y)-(x-y) by ring]
    exact dvd_sub (mem_filter.mp hz).2 (mem_filter.mp hx).2
  · intro x z t hx hz lo hi dv
    refine mem_filter.mpr ⟨lu.fills (mem_filter.mp hx).1 (mem_filter.mp hz).1
      lo hi (mult.trans dv),?_⟩
    rw [show t-y = (t-x)+(x-y) by ring]
    exact dvd_add dv (mem_filter.mp hx).2

private theorem stripe_size (lu : Line U d) (uc : U.card = h-1)
    (hs : 10 ≤ h) (pos : 0 < s) (y : ℤ) :
    (stripe U y d s).card ≤ 1+(h-2)/s := by
  let V := stripe U y d s
  change V.card ≤ _
  by_cases ne : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  have lv : Line V (d*s) := stripe_line lu pos ne
  have sub : V ⊆ U := filter_subset ..
  have w := lu.width_ge (sub (lo_mem ne)) (sub (hi_mem ne))
  rw [lv.width,Nat.cast_mul] at w
  have hd := lu.pos
  have vpos := card_pos.mpr ne
  have diff : (((V.card-1 : ℕ) : ℤ) * (s : ℤ)) * d ≤ ((h-2 : ℕ) : ℤ) * d := by
    rw [show ((V.card-1 : ℕ) : ℤ) = (V.card : ℤ)-1 by omega,
      show ((h-2 : ℕ) : ℤ) = (U.card : ℤ)-1 by omega,
      mul_assoc,mul_comm (s : ℤ) (d : ℤ)]
    exact w
  have cmp := (mul_le_mul_iff_left₀ (show (0 : ℤ) < d by omega)).mp diff
  have prod : (V.card-1)*s ≤ h-2 := by exact_mod_cast cmp
  have bound := (Nat.le_div_iff_mul_le pos).mpr prod
  omega

private theorem charge_bound (lu : Line U d) (uc : U.card = h-1)
    (hs : 10 ≤ h) (pos : 0 < s) (y : ℤ) (r : ℕ) :
    (charge U y d r s).card ≤
      if r < s then (1+(h-2)/s).choose 2 else 0 := by
  by_cases lt : r < s
  · rw [charge,ite_eq_left lt,ite_eq_left lt,triples]
    refine card_image_le.trans ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 (stripe_size lu uc hs pos y)
  rw [charge,ite_eq_right lt,ite_eq_right lt,card_empty]

/-- The first step from the exterior label reaches the core. An
inward neighbor of one of the two core terms also belongs to the
core, so the spanning step is an integral multiple of its step. -/
private theorem span_step (lp : Line P d) (large : 2 ≤ g)
    (side : lo P = y + (g : ℤ)*d ∨ hi P = y - (g : ℤ)*d)
    (lq : Line Q e) (sub : Q ⊆ insert y P) (qy : y ∈ Q)
    (pa : a ∈ P) (pb : b ∈ P) (qa : a ∈ Q) (qb : b ∈ Q) (lt : a < b) :
    (g : ℤ)*d ≤ (e : ℤ) ∧ d ∣ e := by
  have hd := lp.pos
  have he := lq.pos
  have gp : (0 : ℤ) < (g : ℤ)*d := mul_pos (by omega) (by omega)
  rcases side with left | right
  · have ay : y < a := by have := lo_le pa; omega
    have first : y + (e : ℤ) ∈ P :=
      (mem_insert.mp (sub (lq.next qy qa ay))).resolve_left (by omega)
    have second : a + (e : ℤ) ∈ P :=
      (mem_insert.mp (sub (lq.next qa qb lt))).resolve_left (by omega)
    have bound := lo_le first
    exact ⟨by omega,Int.natCast_dvd_natCast.mp (by simpa using lp.divides pa second)⟩
  · have by' : b < y := by have := le_hi pb; omega
    have first : y - (e : ℤ) ∈ P :=
      (mem_insert.mp (sub (lq.prev qb qy by'))).resolve_left (by omega)
    have second : b - (e : ℤ) ∈ P :=
      (mem_insert.mp (sub (lq.prev qa qb lt))).resolve_left (by omega)
    have bound := le_hi first
    exact ⟨by omega,Int.natCast_dvd_natCast.mp (by simpa using lp.divides second pb)⟩

private theorem charge_of_span (lp : Line P d) (large : 2 ≤ g) (far : r < g)
    (side : lo P = y + (g : ℤ)*d ∨ hi P = y - (g : ℤ)*d)
    (us : U ⊆ P) (lu : Line U d) (uc : U.card = h-1)
    (sub : T ⊆ U) (sz : T.card = 2) (lq : Line Q e)
    (sq : Q ⊆ insert y P) (part : insert y T ⊆ Q) :
    insert y T ∈ (Icc 1 (h-2)).biUnion (charge U y d r) := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have l := lo_mem ne
  have u := hi_mem ne
  have lt := card_ge_two.mp sz.ge
  have qy := part (mem_insert_self y T)
  have lq' := part (mem_insert_of_mem l)
  have uq' := part (mem_insert_of_mem u)
  obtain ⟨gl,dv⟩ := span_step lp large side lq sq qy (us (sub l)) (us (sub u)) lq' uq' lt
  have upper := (lq.sep lq' uq' lt).trans (lu.width_ge (sub l) (sub u))
  obtain ⟨s,eq⟩ := dv
  have cast : (e : ℤ) = (s : ℤ)*d := by rw [eq,Nat.cast_mul,mul_comm]
  have hd := lp.pos
  have hd' : (0 : ℤ) < d := by omega
  rw [cast] at gl upper
  have low := (mul_le_mul_iff_left₀ hd').mp gl
  have high := (mul_le_mul_iff_left₀ hd').mp upper
  have gt : r < s := by omega
  refine mem_biUnion.mpr ⟨s,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  rw [charge,ite_eq_left gt,triples]
  refine mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨?_,sz⟩,rfl⟩
  intro x hx
  refine mem_filter.mpr ⟨sub hx,?_⟩
  rw [← eq]
  exact lq.divides qy (part (mem_insert_of_mem hx))

private theorem segment (lp : Line P d) (out : y ∉ P)
    (large : 2 ≤ g) (far : r < g)
    (side : lo P = y + (g : ℤ)*d ∨ hi P = y - (g : ℤ)*d)
    (us : U ⊆ P) (lu : Line U d) (uc : U.card = h-1) (hs : 10 ≤ h) :
    (h-1).choose 2 ≤ (privateSet (insert y P)).card +
      ∑ s ∈ Icc 1 (h-2), if r < s then (1+(h-2)/s).choose 2 else 0 := by
  have outU : y ∉ U := fun h => out (us h)
  have count : (triples U y).card = (h-1).choose 2 := by
    rw [triples,card_image_of_injOn,card_powersetCard,uc]
    intro T ht Q hq same
    have yt : y ∉ T := fun h => outU ((mem_powersetCard.mp ht).1 h)
    have yq : y ∉ Q := fun h => outU ((mem_powersetCard.mp hq).1 h)
    change insert y T = insert y Q at same
    have cmp := congrArg (fun V : Block => V.erase y) same
    simpa only [erase_insert yt,erase_insert yq] using cmp
  have cover : triples U y ⊆ privateSet (insert y P) ∪
      (Icc 1 (h-2)).biUnion (charge U y d r) := by
    intro V hv
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    have yt : y ∉ T := fun h => outU (sub h)
    by_cases span : ∃ Q ⊆ insert y P, AP Q ∧ insert y T ⊆ Q
    · obtain ⟨Q,sq,⟨e,lq⟩,part⟩ := span
      exact mem_union_right _ (charge_of_span lp large far side us lu uc sub sz lq sq part)
    apply mem_union_left
    refine mem_private.mpr ⟨?_,by rw [card_insert_of_notMem yt,sz],span⟩
    exact insert_subset (mem_insert_self _ _)
      (fun _ hx => mem_insert_of_mem (us (sub hx)))
  rw [← count]
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  refine card_biUnion_le.trans ?_
  apply sum_le_sum
  intro s hs'
  exact charge_bound lu uc hs (mem_Icc.mp hs').1 y r

theorem individual (hn : LargeClose.Near h X) (hs : 10 ≤ h) (hr : 2 ≤ r)
    (miss : ¬ LargeHeightGap.Close h r X) :
    (h-1).choose 2 ≤ (privateSet X).card +
      ∑ s ∈ Icc 1 (h-2), if r < s then (1+(h-2)/s).choose 2 else 0 := by
  obtain ⟨P,y,d,g,eq,out,lp,size,large,_,side⟩ := hn
  have far : r < g := by
    by_contra! le
    exact miss ⟨P,y,d,g,eq,out,lp,size,large,le,side⟩
  obtain ⟨j,_,reprP⟩ := lp.exact
  have cardP : P.card = j+1 := by
    conv => lhs; rw [reprP,seqAP_card _ lp.pos]
  let U := seqAP (lo P) d (h-1)
  have us : U ⊆ P := by
    intro a ha
    obtain ⟨i,lt,he⟩ := mem_seqAP.mp ha
    rw [reprP]
    exact mem_seqAP.mpr ⟨i,by omega,he⟩
  have lu : Line U d := seqAP_line _ lp.pos (by omega)
  have uc : U.card = h-1 := seqAP_card _ lp.pos
  rw [eq]
  exact segment lp out (hr.trans far.le) far side us lu uc hs

end
end Conjectures.Erdos272.Middle.LargeHeightAnyLabel
