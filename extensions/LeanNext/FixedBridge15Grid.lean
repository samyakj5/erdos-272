module

public import LeanNext.LargeHeightSixteen

/-!
Section lg:local of large.tex, price for a two-label row with a
thirteen-point core. A spanning progression through two core points
and an integral exterior point cannot contain a sole off-grid point.
When no integral extension has gap from two to eleven, the only
core pair that can be spanned is the pair of endpoints.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Grid
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q T : Block} {d e : ℕ} {u v y : ℤ}

def Close (P : Block) (d : ℕ) (z : ℤ) :=
  (z+2*(d:ℤ) ≤ lo P ∧ lo P ≤ z+11*(d:ℤ)) ∨
    (z-11*(d:ℤ) ≤ hi P ∧ hi P ≤ z-2*(d:ℤ))

private theorem separated (hp : Longest X P) (lp : Line P d)
    (hx : u ∈ X) (hy : v ∈ X) (inside : u ∈ P ∨ v ∈ P)
    (outside : u ∉ P ∨ v ∉ P) : v-u ≠ (d:ℤ) := by
  intro bad
  have eq : seqAP u d 2 = {u,v} := by
    rw [seqAP,show range 2 = {1,0} by decide,image_insert,image_singleton]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
    rw [show u+(d:ℤ) = v by omega]
    exact Finset.pair_comm ..
  have line := seqAP_line u lp.pos (by decide : 0 < 2)
  rw [eq] at line
  have sub : ({u,v} : Block) ⊆ X := insert_subset hx (singleton_subset_iff.mpr hy)
  rcases inside with p|p
  · exact outside.elim (fun no => no p) (fun no =>
      no (hp.no_extend lp line sub p (by simp) (by simp)))
  exact outside.elim (fun no =>
    no (hp.no_extend lp line sub p (by simp) (by simp))) (fun no => no p)

private theorem twice (dvd : (d:ℤ) ∣ v) (pos : 0 < v)
    (ne : v ≠ (d:ℤ)) : 2*(d:ℤ) ≤ v := by
  have first := Int.le_of_dvd pos dvd
  have := Int.le_of_dvd (show 0 < v-d by omega) (dvd_sub dvd (dvd_refl _))
  omega

private theorem distance (hp : Longest X P) (lp : Line P d)
    (hy : y ∈ X) (out : y ∉ P) (gy : (d:ℤ) ∣ y-lo P) (no : ¬ Close P d y)
    (hu : u ∈ P) : 12*(d:ℤ) ≤ u-y ∨ 12*(d:ℤ) ≤ y-u := by
  have side : y < lo P ∨ hi P < y := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,gy⟩)
  unfold Close at no
  rcases side with h|h
  · have dvd : (d:ℤ) ∣ lo P-y := by simpa using dvd_neg.mpr gy
    have low := twice dvd (by omega) (separated hp lp hy
      (hp.sub (lo_mem lp.ne)) (.inr (lo_mem lp.ne)) (.inl out))
    have high := Int.le_of_dvd (show 0 < lo P-y-11*(d:ℤ) by omega)
      (dvd_sub dvd (dvd_mul_left _ _))
    have := lo_le hu
    omega
  have dvd : (d:ℤ) ∣ y-hi P := by
    simpa using dvd_sub gy (lp.divides (lo_mem lp.ne) (hi_mem lp.ne))
  have low := twice dvd (by omega) (separated hp lp
    (hp.sub (hi_mem lp.ne)) hy (.inl (hi_mem lp.ne)) (.inr out))
  have high := Int.le_of_dvd (show 0 < y-hi P-11*(d:ℤ) by omega)
    (dvd_sub dvd (dvd_mul_left _ _))
  have := le_hi hu
  omega

theorem grid (hp : Longest X P) (lp : Line P d)
    (hy : y ∈ X) (out : y ∉ P) (gy : (d:ℤ) ∣ y-lo P)
    (one : ∀ a ∈ X, ∀ b ∈ X, ¬(d:ℤ) ∣ a-lo P → ¬(d:ℤ) ∣ b-lo P → a=b)
    (lq : Line Q e) (sq : Q ⊆ X) (qy : y ∈ Q)
    (pu : u ∈ P) (pv : v ∈ P) (qu : u ∈ Q) (qv : v ∈ Q) (lt : u < v) :
    ∀ z ∈ Q, (d:ℤ) ∣ z-lo P := by
  intro z hz
  by_contra off
  have all (a : ℤ) (ha : a ∈ X.erase z) : (d:ℤ) ∣ a-lo P := by
    by_contra bad
    exact (mem_erase.mp ha).1 (one a (mem_erase.mp ha).2 z (sq hz) bad off)
  have mark (a : ℤ) (ha : a ∈ X) (dv : (d:ℤ) ∣ a-lo P) : a ∈ X.erase z :=
    mem_erase.mpr ⟨fun eq => off (eq ▸ dv),ha⟩
  have a := mark u (hp.sub pu) (lp.divides (lo_mem lp.ne) pu)
  have b := mark v (hp.sub pv) (lp.divides (lo_mem lp.ne) pv)
  have t := mark y hy gy
  have first := HeightSixteenMixed.forced off all lq sq hz a b qu qv lt
  rcases lt_or_ge y u with sm|big
  · have := HeightSixteenMixed.forced off all lq sq hz t a qy qu sm
    omega
  have ne : v ≠ y := fun eq => out (eq ▸ pv)
  have diff : u ≠ y := fun eq => out (eq ▸ pu)
  have := HeightSixteenMixed.forced off all lq sq hz a t qu qy (by omega)
  omega

private theorem edge (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (hy : y ∈ X) (out : y ∉ P) (gy : (d:ℤ) ∣ y-lo P)
    (dist : ∀ z ∈ X, z ∉ P → (d:ℤ) ∣ z-lo P → ¬ Close P d z)
    (one : ∀ a ∈ X, ∀ b ∈ X, ¬(d:ℤ) ∣ a-lo P → ¬(d:ℤ) ∣ b-lo P → a=b)
    (st : T ⊆ P) (two : T.card=2)
    (lq : Line Q e) (sq : Q ⊆ X) (part : insert y T ⊆ Q) :
    T = {lo P,hi P} := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have first := lo_mem ne
  have last := hi_mem ne
  have lt := card_ge_two.mp (show 2 ≤ T.card by omega)
  have qy := part (mem_insert_self _ _)
  have qu := part (mem_insert_of_mem first)
  have qv := part (mem_insert_of_mem last)
  have congr := grid hp lp hy out gy one lq sq qy (st first) (st last) qu qv lt
  have middle : (P ∩ Q).Nonempty := ⟨_,mem_inter.mpr ⟨st first,qu⟩⟩
  have side : y < lo P ∨ hi P < y := by
    by_contra! h
    exact out ((lp.mem_iff (lo_mem lp.ne)).mpr ⟨h.1,h.2,gy⟩)
  have pos := lq.pos
  have gap : 12*(d:ℤ) ≤ e := by
    rcases side with h|h
    · obtain ⟨pm,qm⟩ := mem_inter.mp (lo_mem middle)
      have prev := lq.prev qy qm (h.trans_le (lo_le pm))
      have ext : lo (P ∩ Q)-(e:ℤ) ∉ P := by
        intro mem
        have := lo_le (mem_inter.mpr ⟨mem,prev⟩)
        omega
      have a := congr _ prev
      have := distance hp lp (sq prev) ext a (dist _ (sq prev) ext a) pm
      omega
    obtain ⟨pm,qm⟩ := mem_inter.mp (hi_mem middle)
    have succ := lq.next qm qy ((le_hi pm).trans_lt h)
    have ext : hi (P ∩ Q)+(e:ℤ) ∉ P := by
      intro mem
      have := le_hi (mem_inter.mpr ⟨mem,succ⟩)
      omega
    have a := congr _ succ
    have := distance hp lp (sq succ) ext a (dist _ (sq succ) ext a) pm
    omega
  have width := lp.width
  rw [size] at width
  norm_num at width
  have spread := lq.sep qu qv lt
  have start := lo_le (st first)
  have finish := le_hi (st last)
  have eq : T = {lo T,hi T} := by
    refine (eq_of_subset_of_card_le (insert_subset first (singleton_subset_iff.mpr last)) ?_).symm
    rw [card_pair lt.ne,two]
  exact eq.trans (by rw [show lo T=lo P by omega,show hi T=hi P by omega])

theorem far (hp : Longest X P) (lp : Line P d) (size : P.card=13)
    (hy : y ∈ X) (out : y ∉ P) (gy : (d:ℤ) ∣ y-lo P)
    (dist : ∀ z ∈ X, z ∉ P → (d:ℤ) ∣ z-lo P → ¬ Close P d z)
    (one : ∀ a ∈ X, ∀ b ∈ X, ¬(d:ℤ) ∣ a-lo P → ¬(d:ℤ) ∣ b-lo P → a=b) :
    77 ≤ (LargeHeightTwo.marks X P y).card := by
  let A := (powersetCard 2 P).erase {lo P,hi P}
  have total : (powersetCard 2 P).card = 78 := by rw [card_powersetCard,size]; decide
  have enough : 77 ≤ A.card := by
    unfold A
    by_cases mem : ({lo P,hi P} : Block) ∈ powersetCard 2 P
    · rw [card_erase_of_mem mem,total]
    rw [erase_eq_of_notMem mem,total]
    decide
  refine enough.trans ?_
  apply card_le_card_of_injOn (fun T : Block => insert y T)
  · intro T ht
    obtain ⟨different,mem⟩ := mem_erase.mp ht
    obtain ⟨sub,two⟩ := mem_powersetCard.mp mem
    have yt : y ∉ T := fun h => out (sub h)
    have inside : insert y T ⊆ insert y P :=
      insert_subset (mem_insert_self _ _) (fun _ h => mem_insert_of_mem (sub h))
    refine mem_filter.mpr ⟨?_,mem_insert_self _ _,inside⟩
    refine mem_private.mpr ⟨insert_subset hy (sub.trans hp.sub),?_,?_⟩
    · rw [card_insert_of_notMem yt,two]
    rintro ⟨Q,sq,⟨e,lq⟩,part⟩
    exact different (edge hp lp size hy out gy dist one sub two lq sq part)
  intro T ht U hu eq
  have yt : y ∉ T := fun h => out ((mem_powersetCard.mp (mem_erase.mp ht).2).1 h)
  have yu : y ∉ U := fun h => out ((mem_powersetCard.mp (mem_erase.mp hu).2).1 h)
  change insert y T = insert y U at eq
  have drop := congrArg (fun R : Block => R.erase y) eq
  simpa only [erase_insert yt,erase_insert yu] using drop

end
end Conjectures.Erdos272.Middle.FixedBridge15Grid
