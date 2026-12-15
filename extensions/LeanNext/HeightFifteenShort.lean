module

public import LeanNext.GramBridgePool

/-!
An explicit short-core case of the denominator estimate, Lemma
lg:denominator in paper/tex/large.tex, for the prices in Proposition
lg:high. A fifteen-point row with no eleven-term progression pays
at least 144 private triples. No board-size assumption is used.

Nine-term windows meet in at least three points. Their intersection
step is at most four times either step. A unique ten-term core allows
at most two nine-term windows outside itself. Two distinct ten-term
cores force the whole row into a common short grid.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenShort
open Finset TriplePrice
open GramBridge (pool width_step small_multiple outside_step combined)
open GapCount (A)
open TotientTail (grids mem_grids)
open scoped BigOperators Classical
noncomputable section

set_option maxHeartbeats 2000000

variable {X P Q R : Block} {j d e : ℕ}

private theorem mult (lp : Line P d) (lq : Line Q e) (sub : Q ⊆ P)
    (wide : P.card-1 < 5*(Q.card-1)) :
    e = d ∨ e = 2*d ∨ e = 3*d ∨ e = 4*d := by
  have lt := width_step lp lq sub wide
  have pos := lq.pos
  obtain ⟨k,hk⟩ := lp.dvd_of_subset lq sub (by omega)
  have top : k < 5 := by
    by_contra! large
    have := Nat.mul_le_mul_left d large
    omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
    rfl|rfl|rfl|rfl|rfl <;> omega

private theorem meet (size : X.card = 15) (hq : Q ∈ grids X 8)
    (hr : R ∈ grids X 8) : 3 ≤ (Q ∩ R).card := by
  obtain ⟨sq,nq,_⟩ := mem_grids.mp hq
  obtain ⟨sr,nr,_⟩ := mem_grids.mp hr
  have := card_le_card (union_subset sq sr)
  have := card_union_add_card_inter Q R
  omega

private theorem inject (size : X.card = 15) (hq : Q ∈ grids X 8)
    (hr : R ∈ grids X 8) (eq : step Q = step R)
    (cap : ∀ U ⊆ X, Line U (step Q) → U.card ≤ 9) : Q = R := by
  have sub : ({Q,R} : Family) ⊆ grids X 8 :=
    insert_subset hq (singleton_subset_iff.mpr hr)
  have low := pool sub (by decide : 0 < 8) (by decide : 9 < 2*8)
    (fun U hu V hv => card_pos.mp (by have := meet size (sub hu) (sub hv); omega))
    (fun U hu => show step U = step Q by
      rw [mem_insert,mem_singleton] at hu
      rcases hu with h|h
      · rw [h]
      rw [h,eq]) cap
  by_contra ne
  rw [card_pair ne] at low
  omega

private theorem common (size : X.card = 15) (hq : Q ∈ grids X 8)
    (hr : R ∈ grids X 8) :
    ∃ k : ℕ, (k = step Q ∨ k = 2*step Q ∨ k = 3*step Q ∨ k = 4*step Q) ∧
             (k = step R ∨ k = 2*step R ∨ k = 3*step R ∨ k = 4*step R) := by
  have many := meet size hq hr
  have ne : (Q ∩ R).Nonempty := card_pos.mp (by omega)
  obtain ⟨_,nq,aq⟩ := mem_grids.mp hq
  obtain ⟨_,nr,ar⟩ := mem_grids.mp hr
  have li := (aq.inter ar ne).line
  exact ⟨_,mult aq.line li inter_subset_left (by omega),
    mult ar.line li inter_subset_right (by omega)⟩

private theorem steps (size : X.card = 15) (hq : Q ∈ grids X 8)
    (hr : R ∈ grids X 8) (le : step Q ≤ step R) :
    step R = step Q ∨ step R = 2*step Q ∨ step R = 3*step Q ∨ step R = 4*step Q ∨
      2*step R = 3*step Q ∨ 3*step R = 4*step Q := by
  obtain ⟨k,u,v⟩ := common size hq hr
  rcases u with h|h|h|h <;> rcases v with g|g|g|g <;> omega

private theorem atMostFive (hp : Longest X P) (size : X.card = 15) (core : P.card ≤ 9) :
    (grids X 8).card ≤ 5 := by
  by_cases ne : (grids X 8).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    decide
  obtain ⟨Q,hq,least⟩ := exists_min_image (grids X 8) step ne
  let d := step Q
  have pos : 0 < d := (mem_grids.mp hq).2.2.line.pos
  have alternative : ∃ e : ℕ, ∀ R ∈ grids X 8,
      step R = d ∨ step R = 2*d ∨ step R = 3*d ∨ 3*step R = 4*d ∨ step R = e := by
    by_cases large : ∃ V ∈ grids X 8, step V = 4*d
    · obtain ⟨V,hv,v⟩ := large
      refine ⟨4*d,?_⟩
      intro R hr
      have vals := steps size hq hr (least R hr)
      change step R = d ∨ step R = 2*d ∨ step R = 3*d ∨ step R = 4*d ∨
        2*step R = 3*d ∨ 3*step R = 4*d at vals
      have miss : 2*step R ≠ 3*d := by
        intro eq
        obtain ⟨k,h,g⟩ := common size hv hr
        rcases h with h|h|h|h <;> rcases g with g|g|g|g <;> omega
      omega
    refine ⟨3*d/2,?_⟩
    intro R hr
    have vals := steps size hq hr (least R hr)
    change step R = d ∨ step R = 2*d ∨ step R = 3*d ∨ step R = 4*d ∨
      2*step R = 3*d ∨ 3*step R = 4*d at vals
    have miss : step R ≠ 4*d := fun eq => large ⟨R,hr,eq⟩
    omega
  obtain ⟨e,h⟩ := alternative
  let V : Finset ℕ := {d,2*d,3*d,4*d/3,e}
  have sub : (grids X 8).image step ⊆ V := by
    intro q hq'
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hq'
    simp only [V,mem_insert,mem_singleton]
    have := h R hr
    omega
  have inj : Set.InjOn step (grids X 8 : Set Block) := by
    intro U hu W hw eq
    exact inject size hu hw eq (fun T st lt => (hp.longest st lt.ap).trans core)
  have low := card_le_card sub
  rw [card_image_of_injOn inj] at low
  unfold V at low
  have := card_insert_le d ({2*d,3*d,4*d/3,e} : Finset ℕ)
  have := card_insert_le (2*d) ({3*d,4*d/3,e} : Finset ℕ)
  have := card_insert_le (3*d) ({4*d/3,e} : Finset ℕ)
  have := card_insert_le (4*d/3) ({e} : Finset ℕ)
  have := card_singleton e
  omega

private theorem ratio (hp : Longest X P) (size : X.card = 15) (core : P.card = 10)
    (hq : Q ∈ grids X 8 \ grids P 8) :
    (step Q = 2*step P ∨ 2*step Q = step P) ∨
    ((step Q = 3*step P ∨ 2*step Q = 3*step P) ∧ P ∪ Q = X) := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hq
  obtain ⟨sub,nq,aq⟩ := mem_grids.mp hq
  have room := card_le_card (union_subset hp.sub sub)
  have count := card_union_add_card_inter P Q
  have ne : (P ∩ Q).Nonempty := card_pos.mp (by omega)
  have diff := outside_step hp hq out ne
  have li := (hp.ap.inter aq ne).line
  have q := small_multiple aq.line li inter_subset_right (by omega)
  have p := mult hp.ap.line li inter_subset_left (by omega)
  have bound := width_step (k := 4) hp.ap.line li inter_subset_left (by omega)
  by_cases large : 5 ≤ (P ∩ Q).card
  · have small := small_multiple hp.ap.line li inter_subset_left (by omega)
    left
    omega
  have un := eq_of_subset_of_card_le (union_subset hp.sub sub)
    (show X.card ≤ (P ∪ Q).card by omega)
  rcases p with p|p|p|p <;> rcases q with q|q <;> first | (left; omega) | (right; exact ⟨by omega,un⟩)

private theorem exterior (hp : Longest X P) (core : P.card = 10)
    (hq : Q ∈ grids X 8 \ grids P 8) : 4 ≤ (Q \ P).card := by
  obtain ⟨hq,out⟩ := mem_sdiff.mp hq
  obtain ⟨_,nq,aq⟩ := mem_grids.mp hq
  have both := card_sdiff_add_card_inter Q P
  by_contra! short
  have ne : (Q ∩ P).Nonempty := card_pos.mp (by omega)
  have ne' : (P ∩ Q).Nonempty := by rwa [inter_comm]
  have diff := outside_step hp hq out ne'
  have li := (aq.inter hp.ap ne).line
  have u := Twelve.step_of_dense aq.line li inter_subset_left (by omega)
  have v := Twelve.step_of_dense hp.ap.line li inter_subset_right (by omega)
  exact diff (u.symm.trans v)

private theorem outsideChoices (hp : Longest X P) (size : X.card = 15) (core : P.card = 10) :
    ∃ d e : ℕ, ∀ Q ∈ grids X 8 \ grids P 8, step Q = d ∨ step Q = e := by
  by_cases all : ∀ Q ∈ grids X 8 \ grids P 8, step Q = 2*step P ∨ 2*step Q = step P
  · refine ⟨2*step P,step P/2,?_⟩
    intro Q hq
    have := all Q hq
    omega
  push Not at all
  obtain ⟨Q,hq,f,g⟩ := all
  obtain ⟨rate,un⟩ := (ratio hp size core hq).resolve_left (not_or.mpr ⟨f,g⟩)
  refine ⟨3*step P,3*step P/2,?_⟩
  intro R hr
  have sub : R \ P ⊆ Q ∩ R := by
    intro x hx
    obtain ⟨xr,xp⟩ := mem_sdiff.mp hx
    have mem : x ∈ P ∪ Q := un.symm ▸ (mem_grids.mp (mem_sdiff.mp hr).1).1 xr
    exact mem_inter.mpr ⟨(mem_union.mp mem).resolve_left xp,xr⟩
  have four := (exterior hp core hr).trans (card_le_card sub)
  have ne : (Q ∩ R).Nonempty := card_pos.mp (by omega)
  obtain ⟨_,nq,aq⟩ := mem_grids.mp (mem_sdiff.mp hq).1
  obtain ⟨_,nr,ar⟩ := mem_grids.mp (mem_sdiff.mp hr).1
  have li := (aq.inter ar ne).line
  have u := small_multiple aq.line li inter_subset_left (by omega)
  have v := small_multiple ar.line li inter_subset_right (by omega)
  have pos := hp.ap.line.pos
  rcases ratio hp size core hr with a|⟨a,_⟩
  · rcases u with u|u <;> rcases v with v|v <;> omega
  omega

private theorem uniqueEight (hp : Longest X P) (size : X.card = 15) (core : P.card = 10)
    (unique : ∀ R ∈ grids X 9, R = P) :
    (grids X 8).card ≤ 4 := by
  obtain ⟨d,e,opts⟩ := outsideChoices hp size core
  have inj : Set.InjOn step ((grids X 8 \ grids P 8 : Family) : Set Block) := by
    intro Q hq R hr same
    obtain ⟨hq,out⟩ := mem_sdiff.mp hq
    have diff : step Q ≠ step P := by
      obtain ⟨sub,nq,_⟩ := mem_grids.mp hq
      have := card_le_card (union_subset hp.sub sub)
      have := card_union_add_card_inter P Q
      exact outside_step hp hq out (card_pos.mp (by omega))
    apply inject size hq (mem_sdiff.mp hr).1 same
    intro V hv line
    have cap := hp.longest hv line.ap
    by_contra! big
    have eq := unique V (mem_grids.mpr ⟨hv,by omega,line.ap⟩)
    exact diff ((line.step_eq (by omega)).symm.trans (congrArg step eq))
  have sub : (grids X 8 \ grids P 8).image step ⊆ ({d,e} : Finset ℕ) := by
    intro a ha
    obtain ⟨Q,hq,rfl⟩ := mem_image.mp ha
    rw [mem_insert,mem_singleton]
    exact opts Q hq
  have low := card_le_card sub
  rw [card_image_of_injOn inj] at low
  have := card_insert_le d ({e} : Finset ℕ)
  have := card_singleton e
  have extra : (grids X 8 \ grids P 8).card ≤ 2 := by omega
  have both := combined hp (by decide : 0 < 8) (by omega) (by omega) extra
  omega

private theorem bigSteps (hp : Longest X P) (hr : Longest X R) (size : X.card = 15)
    (cp : P.card = 10) (cr : R.card = 10) (diff : P ≠ R) :
    step R = 2*step P ∨ step P = 2*step R := by
  have := card_le_card (union_subset hp.sub hr.sub)
  have := card_union_add_card_inter P R
  have ne : (P ∩ R).Nonempty := card_pos.mp (by omega)
  have li := (hp.ap.inter hr.ap ne).line
  have u := small_multiple hp.ap.line li inter_subset_left (by omega)
  have v := small_multiple hr.ap.line li inter_subset_right (by omega)
  have unequal : step R ≠ step P := by
    intro eq
    have lr := hr.ap.line
    rw [eq] at lr
    obtain ⟨x,hx⟩ := ne
    obtain ⟨xp,xr⟩ := mem_inter.mp hx
    have sub := hp.no_extend hp.ap.line lr hr.sub xp xr
    exact diff (eq_of_subset_of_card_le sub (by omega)).symm
  omega

private theorem cover (hp : Longest X P) (hr : Longest X R) (size : X.card = 15)
    (cp : P.card = 10) (cr : R.card = 10) (twice : step R = 2*step P) :
    (∀ x ∈ X, lo R - (step P:ℤ) ≤ x ∧ x ≤ hi R + step P) ∧
    (∀ x ∈ X, (step P:ℤ) ∣ x-lo P) := by
  have pos := hp.ap.line.pos
  have diff : P ≠ R := by
    intro eq
    rw [eq] at twice pos
    omega
  have := card_le_card (union_subset hp.sub hr.sub)
  have := card_union_add_card_inter P R
  have := Twelve.overlap hp hr diff
  have cnt : (P ∩ R).card = 5 := by omega
  have ne : (P ∩ R).Nonempty := card_pos.mp (by omega)
  have un := eq_of_subset_of_card_le (union_subset hp.sub hr.sub)
    (show X.card ≤ (P ∪ R).card by omega)
  have li := (hp.ap.inter hr.ap ne).line
  have u := small_multiple hp.ap.line li inter_subset_left (by omega)
  have v := small_multiple hr.ap.line li inter_subset_right (by omega)
  have fix : step (P ∩ R) = 2*step P := by omega
  have wp := hp.ap.line.width
  have wi := li.width
  rw [cp] at wp
  rw [cnt,fix] at wi
  norm_num at wp wi
  constructor
  · have il := mem_inter.mp (lo_mem ne)
    have ih := mem_inter.mp (hi_mem ne)
    have := lo_le il.1
    have := lo_le il.2
    have := le_hi ih.1
    have := le_hi ih.2
    intro x hx
    rw [← un,mem_union] at hx
    rcases hx with h|h <;> have := lo_le h <;> have := le_hi h <;> omega
  intro x hx
  rw [← un,mem_union] at hx
  rcases hx with h|h
  · exact hp.ap.line.divides (lo_mem hp.ap.ne) h
  obtain ⟨a,ha⟩ := ne
  obtain ⟨ap,ar⟩ := mem_inter.mp ha
  rw [show x-lo P = (x-a)+(a-lo P) by ring]
  have dv : step P ∣ step R := by rw [twice]; exact dvd_mul_left ..
  exact dvd_add ((Int.natCast_dvd_natCast.mpr dv).trans (hr.ap.line.divides ar h))
    (hp.ap.line.divides (lo_mem hp.ap.ne) ap)

private theorem inside (hp : Longest X P) (hr : Longest X R) (size : X.card = 15)
    (cp : P.card = 10) (cr : R.card = 10) (twice : step R = 2*step P)
    (big : 7 ≤ j) (hq : Q ∈ grids X j) :
    Q ∈ grids P j ∪ grids R j := by
  obtain ⟨room,grid⟩ := cover hp hr size cp cr twice
  obtain ⟨sub,nq,aq⟩ := mem_grids.mp hq
  have lq := aq.line
  have loq := lo_mem lq.ne
  have hiq := hi_mem lq.ne
  have dv : step P ∣ step Q := by
    have nxt := lq.next loq hiq (card_ge_two.mp (by omega))
    apply Int.natCast_dvd_natCast.mp
    simpa using dvd_sub (grid _ (sub nxt)) (grid _ (sub loq))
  have upper : step Q < 3*step P := by
    have left := (room _ (sub loq)).1
    have right := (room _ (sub hiq)).2
    have wr := hr.ap.line.width
    rw [cr,twice] at wr
    norm_num at wr
    have bound := mul_le_mul_of_nonneg_right (show (7:ℤ) ≤ (Q.card:ℤ)-1 by omega)
      (show (0:ℤ) ≤ step Q by omega)
    rw [← lq.width] at bound
    have := hp.ap.line.pos
    omega
  have pos := lq.pos
  obtain ⟨a,ha⟩ := dv
  have high : a < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (step P) h
    omega
  have same : step Q = step P ∨ step Q = step R := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
  rw [mem_union]
  rcases same with same|same
  · have := card_le_card (union_subset hp.sub sub)
    have := card_union_add_card_inter P Q
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ Q).card by omega)
    obtain ⟨xp,xq⟩ := mem_inter.mp hx
    rw [same] at lq
    exact .inl (mem_grids.mpr ⟨hp.no_extend hp.ap.line lq sub xp xq,nq,aq⟩)
  have := card_le_card (union_subset hr.sub sub)
  have := card_union_add_card_inter R Q
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R ∩ Q).card by omega)
  obtain ⟨xr,xq⟩ := mem_inter.mp hx
  rw [same] at lq
  exact .inr (mem_grids.mpr ⟨hr.no_extend hr.ap.line lq sub xr xq,nq,aq⟩)

private theorem joint (hp : Longest X P) (hr : Longest X R) (size : X.card = 15)
    (cp : P.card = 10) (cr : R.card = 10) (diff : P ≠ R)
    (big : 7 ≤ j) (top : j ≤ 9) : (grids X j).card ≤ 2*(10-j) := by
  have sub : grids X j ⊆ grids P j ∪ grids R j := by
    intro Q hq
    rcases bigSteps hp hr size cp cr diff with twice|twice
    · exact inside hp hr size cp cr twice big hq
    rw [union_comm]
    exact inside hr hp size cr cp twice big hq
  have low := (card_le_card sub).trans (card_union_le _ _)
  have p := Denominator.count_le P j (by omega)
  have r := Denominator.count_le R j (by omega)
  rw [cp,LargeHeight.one_step (by omega) (by omega)] at p
  rw [cr,LargeHeight.one_step (by omega) (by omega)] at r
  omega

private theorem price (size : X.card = 15) (k : ℕ) (lower : 2 ≤ k)
    (f : ℕ → ℕ) (v : ℕ) (eq : v = ∑ j ∈ Ico k 15, j.totient * (A 15 j - f j))
    (cap : ∀ j : ℕ, k ≤ j → j < 15 → (grids X j).card ≤ f j) :
    v ≤ (privateSet X).card := by
  rw [Denominator.private_eq,size,eq]
  have sub : Ico k 15 ⊆ Ico 2 15 := fun j hj =>
    mem_Ico.mpr ⟨lower.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
    (cap j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2) _)

private theorem noWindows (hp : Longest X P) (long : P.card ≤ j) :
    (grids X j).card ≤ 0 := by
  suffices grids X j = ∅ by rw [this,card_empty]
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨Q,hq⟩
  obtain ⟨sub,nq,ap⟩ := mem_grids.mp hq
  have := hp.longest sub ap
  omega

/-- At most nine core points cost at least 146. One ten-term
core costs at least 144, and two such cores cost at least 156. -/
theorem strong (hp : Longest X P) (size : X.card = 15) (core : P.card ≤ 10) :
    144 ≤ (privateSet X).card := by
  by_cases cp : P.card = 10
  case neg =>
    refine (by decide : 144 ≤ 146).trans
      (price size 8 (by decide) (fun j => if j = 8 then 5 else 0) 146 (by decide) ?_)
    intro j low high
    split
    next eq =>
      subst j
      exact atMostFive hp size (by omega)
    exact noWindows hp (by omega)
  by_cases unique : ∀ R ∈ grids X 9, R = P
  · refine price size 8 (by decide)
      (fun j => if j = 8 then 4 else if j = 9 then 1 else 0) 144 (by decide) ?_
    intro j low high
    split
    next eq =>
      subst j
      exact uniqueEight hp size cp unique
    split
    next eq =>
      subst j
      exact card_le_one.mpr (fun U hu V hv => (unique U hu).trans (unique V hv).symm)
    exact noWindows hp (by omega)
  push Not at unique
  obtain ⟨R,hr,diff⟩ := unique
  obtain ⟨sub,cr,ap⟩ := mem_grids.mp hr
  have longest : Longest X R :=
    ⟨sub,ap,fun S hs h => (hp.longest hs h).trans (by omega)⟩
  refine (by decide : 144 ≤ 156).trans
    (price size 7 (by decide) (fun j => 2*(10-j)) 156 (by decide) ?_)
  intro j low high
  by_cases top : j ≤ 9
  · exact joint hp longest size cp cr diff.symm low top
  exact (noWindows hp (by omega)).trans (Nat.zero_le _)

theorem bound (hp : Longest X P) (size : X.card = 15) (core : P.card ≤ 10) :
    141 ≤ (privateSet X).card := by
  exact (by decide : 141 ≤ 144).trans (strong hp size core)

end
end Conjectures.Erdos272.Middle.HeightFifteenShort
