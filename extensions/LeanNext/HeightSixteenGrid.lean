module

public import LeanNext.LargeHeightAnyLabel

/-!
The two-label case at m = 16 in Proposition lg:high of paper/tex/large.tex,
using the integral case of paper/tex/large-tables.tex, lines 1047–1069.
With exterior labels at neither distance two nor three, a spanning
progression must cross the core boundary in a step of at least four
grid units. This remains valid with arbitrarily many exterior labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSixteenGrid
open Finset TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {X P Q T : Block} {y a z : ℤ} {d e s : ℕ}

private theorem adjacent (x : ℤ) (hd : 0 < d) :
    Line ({x,x+d} : Block) d := by
  have eq : seqAP x d 2 = {x,x+d} := by
    rw [seqAP,show range 2 = {1,0} by decide,image_insert,image_singleton]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.pair_comm ..
  rw [← eq]
  exact seqAP_line x hd (by decide)

private theorem separated (hp : Longest X P) (lp : Line P d) (hz : z ∈ X)
    (out : z ∉ P) (ha : a ∈ P) : a-z ≠ (d:ℤ) ∧ z-a ≠ (d:ℤ) := by
  constructor
  · intro eq
    have l := adjacent z lp.pos
    rw [show z+(d:ℤ) = a by omega] at l
    have sub : ({z,a} : Block) ⊆ X :=
      insert_subset hz (singleton_subset_iff.mpr (hp.sub ha))
    exact out (hp.no_extend lp l sub ha (by simp) (by simp))
  · intro eq
    have l := adjacent a lp.pos
    rw [show a+(d:ℤ) = z by omega] at l
    have sub : ({a,z} : Block) ⊆ X :=
      insert_subset (hp.sub ha) (singleton_subset_iff.mpr hz)
    exact out (hp.no_extend lp l sub ha (by simp) (by simp))

private theorem fourth {w : ℤ} (dv : (d:ℤ) ∣ w) (pos : 0 < w)
    (one : w ≠ (d:ℤ)) (two : w ≠ 2*(d:ℤ)) (three : w ≠ 3*(d:ℤ)) : 4*(d:ℤ) ≤ w := by
  have first := Int.le_of_dvd pos dv
  have second := Int.le_of_dvd (show 0 < w-d by omega) (dvd_sub dv (dvd_refl _))
  have last := Int.le_of_dvd (show 0 < w-d-d by omega)
    (dvd_sub (dvd_sub dv (dvd_refl _)) (dvd_refl _))
  have endBound := Int.le_of_dvd (show 0 < w-d-d-d by omega)
    (dvd_sub (dvd_sub (dvd_sub dv (dvd_refl _)) (dvd_refl _)) (dvd_refl _))
  omega

/-- On either side of the core every exterior label is at distance
at least four units from every core point. -/
private theorem distance (hp : Longest X P) (lp : Line P d)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (gap : ∀ z ∈ X, z ∉ P →
      (lo P ≠ z + 2*(d:ℤ) ∧ lo P ≠ z + 3*(d:ℤ)) ∧
      (hi P ≠ z - 2*(d:ℤ) ∧ hi P ≠ z - 3*(d:ℤ)))
    (hz : z ∈ X) (out : z ∉ P) (ha : a ∈ P) :
    4*(d:ℤ) ≤ a-z ∨ 4*(d:ℤ) ≤ z-a := by
  have dv := grid z hz
  have side : z < lo P ∨ hi P < z := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,dv⟩)
  obtain ⟨⟨gl,gl'⟩,gr,gr'⟩ := gap z hz out
  rcases side with h|h
  · have mult : (d:ℤ) ∣ lo P-z := by simpa using dvd_neg.mpr dv
    have bound := fourth mult (sub_pos.mpr h)
      (separated hp lp hz out (lo_mem lp.ne)).1 (by omega) (by omega)
    have := lo_le ha
    exact .inl (by omega)
  have mult : (d:ℤ) ∣ z-hi P := by
    simpa using dvd_sub dv (lp.divides (lo_mem lp.ne) (hi_mem lp.ne))
  have bound := fourth mult (sub_pos.mpr h)
    (separated hp lp hz out (hi_mem lp.ne)).2 (by omega) (by omega)
  have := le_hi ha
  exact .inr (by omega)

/-- Use the first or last core point in the spanning progression.
An immediate neighbor on the exterior side must itself be a label. -/
private theorem crossing (hp : Longest X P) (lp : Line P d)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (gap : ∀ z ∈ X, z ∉ P →
      (lo P ≠ z + 2*(d:ℤ) ∧ lo P ≠ z + 3*(d:ℤ)) ∧
      (hi P ≠ z - 2*(d:ℤ) ∧ hi P ≠ z - 3*(d:ℤ)))
    (out : y ∉ P) (lq : Line Q e) (sq : Q ⊆ X) (qy : y ∈ Q)
    (pa : a ∈ P) (qa : a ∈ Q) : 4*(d:ℤ) ≤ e := by
  have he := lq.pos
  have hd := lp.pos
  have ne : (P ∩ Q).Nonempty := ⟨a,mem_inter.mpr ⟨pa,qa⟩⟩
  have side : y < lo P ∨ hi P < y := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,grid y (sq qy)⟩)
  rcases side with h|h
  · obtain ⟨pm,qm⟩ := mem_inter.mp (lo_mem ne)
    have prev := lq.prev qy qm (h.trans_le (lo_le pm))
    have ext : lo (P ∩ Q)-(e:ℤ) ∉ P := by
      intro mem
      have := lo_le (mem_inter.mpr ⟨mem,prev⟩)
      omega
    have far := distance hp lp grid gap (sq prev) ext pm
    omega
  obtain ⟨pm,qm⟩ := mem_inter.mp (hi_mem ne)
  have succ := lq.next qm qy ((le_hi pm).trans_lt h)
  have ext : hi (P ∩ Q)+(e:ℤ) ∉ P := by
    intro mem
    have := le_hi (mem_inter.mpr ⟨mem,succ⟩)
    omega
  have far := distance hp lp grid gap (sq succ) ext pm
  omega

private def stripe (P : Block) (y : ℤ) (d s : ℕ) : Block :=
  P.filter fun x => ((d*s : ℕ) : ℤ) ∣ x-y

private theorem stripe_bound (lp : Line P d) (size : P.card = 14) (pos : 0 < s) (y : ℤ) :
    (stripe P y d s).card ≤ 1+13/s := by
  let V := stripe P y d s
  change V.card ≤ _
  by_cases ne : V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  have sub : V ⊆ P := filter_subset ..
  have lv : Line V (d*s) := by
    refine ⟨Nat.mul_pos lp.pos pos,ne,?_,?_⟩
    · intro x z hx hz
      rw [show z-x = (z-y)-(x-y) by ring]
      exact dvd_sub (mem_filter.mp hz).2 (mem_filter.mp hx).2
    intro x z t hx hz lo hi dv
    have mult : (d:ℤ) ∣ ((d*s : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right d s)
    refine mem_filter.mpr ⟨lp.fills (sub hx) (sub hz) lo hi (mult.trans dv),?_⟩
    rw [show t-y = (t-x)+(x-y) by ring]
    exact dvd_add dv (mem_filter.mp hx).2
  have w := lp.width_ge (sub (lo_mem ne)) (sub (hi_mem ne))
  rw [lv.width,Nat.cast_mul] at w
  have hd := lp.pos
  have vpos := card_pos.mpr ne
  have diff : (((V.card-1 : ℕ) : ℤ) * (s : ℤ)) * d ≤ ((13 : ℕ) : ℤ) * d := by
    rw [show ((V.card-1 : ℕ) : ℤ) = (V.card : ℤ)-1 by omega,
      show ((13 : ℕ) : ℤ) = (P.card : ℤ)-1 by omega,
      mul_assoc,mul_comm (s : ℤ) (d : ℤ)]
    exact w
  have cmp := (mul_le_mul_iff_left₀ (show (0 : ℤ) < d by omega)).mp diff
  have prod : (V.card-1)*s ≤ 13 := by exact_mod_cast cmp
  have bound := (Nat.le_div_iff_mul_le pos).mpr prod
  omega

private def losses (P : Block) (y : ℤ) (d : ℕ) : Family :=
  (Icc 4 13).biUnion fun s => powersetCard 2 (stripe P y d s)

private theorem loss_of_span (hp : Longest X P) (lp : Line P d) (size : P.card = 14)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (gap : ∀ z ∈ X, z ∉ P →
      (lo P ≠ z + 2*(d:ℤ) ∧ lo P ≠ z + 3*(d:ℤ)) ∧
      (hi P ≠ z - 2*(d:ℤ) ∧ hi P ≠ z - 3*(d:ℤ)))
    (out : y ∉ P) (sub : T ⊆ P) (sz : T.card = 2)
    (lq : Line Q e) (sq : Q ⊆ X) (part : insert y T ⊆ Q) :
    T ∈ losses P y d := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have l := lo_mem ne
  have u := hi_mem ne
  have lt := card_ge_two.mp sz.ge
  have qy := part (mem_insert_self y T)
  have ql := part (mem_insert_of_mem l)
  have qu := part (mem_insert_of_mem u)
  have low := crossing hp lp grid gap out lq sq qy (sub l) ql
  have upper := (lq.sep ql qu lt).trans (lp.width_ge (sub l) (sub u))
  have dv : d ∣ e := by
    apply Int.natCast_dvd_natCast.mp
    have h := dvd_sub (grid _ (sq (lq.next ql qu lt))) (grid _ (sq ql))
    simpa using h
  obtain ⟨s,eq⟩ := dv
  have cast : (e : ℤ) = (s : ℤ)*d := by rw [eq,Nat.cast_mul,mul_comm]
  have hd := lp.pos
  have hd' : (0 : ℤ) < d := by omega
  rw [cast] at low upper
  have lower := (mul_le_mul_iff_left₀ hd').mp low
  have high := (mul_le_mul_iff_left₀ hd').mp upper
  refine mem_biUnion.mpr ⟨s,mem_Icc.mpr ⟨by omega,by omega⟩,mem_powersetCard.mpr ⟨?_,sz⟩⟩
  intro x hx
  refine mem_filter.mpr ⟨sub hx,?_⟩
  rw [← eq]
  exact lq.divides qy (part (mem_insert_of_mem hx))

private theorem loss_count (lp : Line P d) (size : P.card = 14) (y : ℤ) :
    (losses P y d).card ≤ 19 := by
  have value : (∑ s ∈ Icc (4 : ℕ) 13, (1+13/s).choose 2) = 19 := by decide +kernel
  rw [← value]
  refine card_biUnion_le.trans ?_
  apply sum_le_sum
  intro s hs
  rw [card_powersetCard]
  exact Nat.choose_le_choose 2 (stripe_bound lp size (by have := mem_Icc.mp hs; omega) y)

theorem lower72 (hp : Longest X P) (lp : Line P d) (size : P.card = 14)
    (grid : ∀ z ∈ X, (d:ℤ) ∣ z-lo P)
    (gap : ∀ z ∈ X, z ∉ P →
      (lo P ≠ z + 2*(d:ℤ) ∧ lo P ≠ z + 3*(d:ℤ)) ∧
      (hi P ≠ z - 2*(d:ℤ) ∧ hi P ≠ z - 3*(d:ℤ)))
    (hy : y ∈ X) (out : y ∉ P) :
    72 ≤ ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
  let A := powersetCard 2 P
  let B := A.filter fun T => insert y T ∈ privateSet X
  have cover : A ⊆ B ∪ losses P y d := by
    intro T ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    have yt : y ∉ T := fun h => out (sub h)
    by_cases span : ∃ Q ⊆ X, AP Q ∧ insert y T ⊆ Q
    · obtain ⟨Q,sq,⟨e,lq⟩,part⟩ := span
      exact mem_union_right _ (loss_of_span hp lp size grid gap out sub sz lq sq part)
    exact mem_union_left _ (mem_filter.mpr ⟨ht,mem_private.mpr
      ⟨insert_subset hy (sub.trans hp.sub),by rw [card_insert_of_notMem yt,sz],span⟩⟩)
  have charge : B.card ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
    apply card_le_card_of_injOn (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨ha,priv⟩ := mem_filter.mp ht
      have sub := (mem_powersetCard.mp ha).1
      exact mem_filter.mpr ⟨priv,mem_insert_self _ _,insert_subset (mem_insert_self _ _)
        (fun _ hx => mem_insert_of_mem (sub hx))⟩
    · intro T ht U hu eq
      have yt : y ∉ T := fun h => out ((mem_powersetCard.mp (mem_filter.mp ht).1).1 h)
      have yu : y ∉ U := fun h => out ((mem_powersetCard.mp (mem_filter.mp hu).1).1 h)
      change insert y T = insert y U at eq
      have h := congrArg (fun S : Block => S.erase y) eq
      simpa only [erase_insert yt,erase_insert yu] using h
  have allPairs : A.card = 91 := by
    unfold A
    rw [card_powersetCard,size]
    decide
  have tot := (card_le_card cover).trans (card_union_le _ _)
  have bound := loss_count lp size y
  omega

end
end Conjectures.Erdos272.Middle.HeightSixteenGrid
