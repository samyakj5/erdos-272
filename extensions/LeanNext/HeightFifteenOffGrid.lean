module

public import LeanNext.HeightSixteenMixed
public import LeanNext.LargeHeightTwo

/-!
Two nonintegral labels in Proposition lg:high of paper/tex/large.tex.
The denominator-two and denominator-three configurations in
paper/tex/large-tables.tex, lines 1115–1144, give a short direct count.
In a line containing both labels and a core point the labels must be
one or two steps apart. Thus there are only two lists of possible
core points. We allow every pair from either list in addition to all
midpoint pairs. The joint triples then supply the remaining price.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenOffGrid
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q T : Block} {y z a b : ℤ} {d e : ℕ}

private def near (y z : ℤ) : Block := {2*y-z,2*z-y}
private def far (y z : ℤ) : Block := {(3*y-z)/2,(y+z)/2,(3*z-y)/2}

private theorem near_size (y z : ℤ) : (near y z).card ≤ 2 := by
  have h := card_insert_le (2*y-z) ({2*z-y} : Block)
  rw [card_singleton] at h
  exact h

private theorem far_size (y z : ℤ) : (far y z).card ≤ 3 := by
  have h := card_insert_le ((3*y-z)/2) ({(y+z)/2,(3*z-y)/2} : Block)
  have k := card_insert_le ((y+z)/2) ({(3*z-y)/2} : Block)
  rw [card_singleton] at k
  unfold far
  omega

private theorem bad_step (lp : Line P d) (lq : Line Q e)
    (off : ¬ (d:ℤ) ∣ y-lo P) (qy : y ∈ Q) (pa : a ∈ P) (qa : a ∈ Q) :
    ¬ (d:ℤ) ∣ (e:ℤ) := by
  intro dv
  apply off
  simpa using dvd_add (dvd_trans dv (lq.divides qa qy)) (lp.divides (lo_mem lp.ne) pa)

private theorem right_neighbor (lp : Line P d) (lq : Line Q e)
    (bad : ¬ (d:ℤ) ∣ (e:ℤ)) (extra : X \ P = {y,z}) (sq : Q ⊆ X)
    (pa : a ∈ P) (qa : a ∈ Q) (qb : b ∈ Q) (lt : a < b) :
    a+(e:ℤ) = y ∨ a+(e:ℤ) = z := by
  have h : a+(e:ℤ) ∈ X \ P := by
    refine mem_sdiff.mpr ⟨sq (lq.next qa qb lt),?_⟩
    intro h
    exact bad (by simpa using lp.divides pa h)
  rwa [extra,mem_insert,mem_singleton] at h

private theorem left_neighbor (lp : Line P d) (lq : Line Q e)
    (bad : ¬ (d:ℤ) ∣ (e:ℤ)) (extra : X \ P = {y,z}) (sq : Q ⊆ X)
    (pb : b ∈ P) (qa : a ∈ Q) (qb : b ∈ Q) (lt : a < b) :
    b-(e:ℤ) = y ∨ b-(e:ℤ) = z := by
  have h : b-(e:ℤ) ∈ X \ P := by
    refine mem_sdiff.mpr ⟨sq (lq.prev qa qb lt),?_⟩
    intro h
    exact bad (by simpa using lp.divides h pb)
  rwa [extra,mem_insert,mem_singleton] at h

private theorem spacing (lp : Line P d) (lq : Line Q e)
    (bad : ¬ (d:ℤ) ∣ (e:ℤ)) (extra : X \ P = {y,z}) (sq : Q ⊆ X)
    (qy : y ∈ Q) (qz : z ∈ Q) (lt : y < z) :
    z = y+(e:ℤ) ∨ z = y+2*(e:ℤ) := by
  have pos := lq.pos
  have afterY := lq.next qy qz lt
  have step := lq.sep qy qz lt
  by_cases eq : z = y+(e:ℤ)
  · exact .inl eq
  have inside : y+(e:ℤ) ∈ P := by
    by_contra miss
    have h := mem_sdiff.mpr ⟨sq afterY,miss⟩
    rw [extra,mem_insert,mem_singleton] at h
    omega
  have afterTwo := right_neighbor lp lq bad extra sq inside afterY qz (by omega)
  omega

private theorem shape (lp : Line P d) (lq : Line Q e) (sq : Q ⊆ X)
    (extra : X \ P = {y,z}) (ne : y ≠ z) (off : ¬ (d:ℤ) ∣ y-lo P)
    (qy : y ∈ Q) (qz : z ∈ Q) (meet : (P ∩ Q).Nonempty) :
    P ∩ Q ⊆ near y z ∨ P ∩ Q ⊆ far y z := by
  obtain ⟨p,hp⟩ := meet
  have bad := bad_step lp lq off qy (mem_inter.mp hp).1 (mem_inter.mp hp).2
  have distances : (z = y+(e:ℤ) ∨ y = z+(e:ℤ)) ∨
      (z = y+2*(e:ℤ) ∨ y = z+2*(e:ℤ)) := by
    rcases lt_or_gt_of_ne ne with l|r
    · have := spacing lp lq bad extra sq qy qz l
      tauto
    have rev : X \ P = {z,y} := extra.trans (Finset.pair_comm y z)
    have := spacing lp lq bad rev sq qz qy r
    tauto
  have adj (x : ℤ) (hx : x ∈ P ∩ Q) :
      (x+(e:ℤ) = y ∨ x+(e:ℤ) = z) ∨ (x-(e:ℤ) = y ∨ x-(e:ℤ) = z) := by
    obtain ⟨px,qx⟩ := mem_inter.mp hx
    have ny : x ≠ y := by
      intro eq
      exact (mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)).2 (eq ▸ px)
    rcases lt_or_gt_of_ne ny with l|r
    · exact .inl (right_neighbor lp lq bad extra sq px qx qy l)
    exact .inr (left_neighbor lp lq bad extra sq px qy qx r)
  have outside (x : ℤ) (hx : x ∈ P ∩ Q) : x ≠ y ∧ x ≠ z := by
    have miss : x ∉ X \ P := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).1
    rw [extra,mem_insert,mem_singleton] at miss
    tauto
  rcases distances with h|h
  · left
    intro x hx
    have := adj x hx
    obtain ⟨ny,nz⟩ := outside x hx
    rw [near,mem_insert,mem_singleton]
    omega
  right
  intro x hx
  have := adj x hx
  rw [far,mem_insert,mem_insert,mem_singleton]
  omega

private theorem private_pair (hp : Longest X P) (lp : Line P d)
    (extra : X \ P = {y,z}) (ne : y ≠ z) (off : ¬ (d:ℤ) ∣ y-lo P)
    (sub : T ⊆ P) (sz : T.card = 2) (nm : lo T + hi T ≠ 2*y)
    (ns : T ∉ powersetCard 2 (near y z)) (nf : T ∉ powersetCard 2 (far y z)) :
    insert y T ∈ privateSet X := by
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)
  have yt : y ∉ T := fun h => yp (sub h)
  refine mem_private.mpr ⟨insert_subset yx (sub.trans hp.sub),?_,?_⟩
  · rw [card_insert_of_notMem yt,sz]
  rintro ⟨Q,sq,⟨e,lq⟩,part⟩
  have qy := part (mem_insert_self y T)
  have both : T ⊆ P ∩ Q := fun _ h => mem_inter.mpr ⟨sub h,part (mem_insert_of_mem h)⟩
  have nt := card_pos.mp (show 0 < T.card by omega)
  by_cases qz : z ∈ Q
  · rcases shape lp lq sq extra ne off qy qz (nt.mono both) with h|h
    · exact ns (mem_powersetCard.mpr ⟨both.trans h,sz⟩)
    exact nf (mem_powersetCard.mpr ⟨both.trans h,sz⟩)
  obtain ⟨pl,ql⟩ := mem_inter.mp (both (lo_mem nt))
  obtain ⟨pr,qr⟩ := mem_inter.mp (both (hi_mem nt))
  have lt := card_ge_two.mp sz.ge
  have bad := bad_step lp lq off qy pl ql
  have l := right_neighbor lp lq bad extra sq pl ql qr lt
  have r := left_neighbor lp lq bad extra sq pr ql qr lt
  have ll := l.resolve_right (fun eq => qz (eq ▸ lq.next ql qr lt))
  have rr := r.resolve_right (fun eq => qz (eq ▸ lq.prev ql qr lt))
  exact nm (by omega)

private theorem single (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (extra : X \ P = {y,z}) (ne : y ≠ z) (off : ¬ (d:ℤ) ∣ y-lo P) :
    68 ≤ (LargeHeightTwo.marks X P y).card := by
  let A := powersetCard 2 P
  let M := A.filter fun T => lo T + hi T = 2*y
  let S := powersetCard 2 (near y z)
  let F := powersetCard 2 (far y z)
  let C := A.filter fun T => insert y T ∈ privateSet X
  have cover : A ⊆ C ∪ (M ∪ (S ∪ F)) := by
    intro T ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    rw [mem_union,mem_union,mem_union]
    by_cases mid : lo T + hi T = 2*y
    · exact .inr (.inl (mem_filter.mpr ⟨ht,mid⟩))
    by_cases small : T ∈ S
    · exact .inr (.inr (.inl small))
    by_cases large : T ∈ F
    · exact .inr (.inr (.inr large))
    exact .inl (mem_filter.mpr ⟨ht,private_pair hp lp extra ne off sub sz mid small large⟩)
  have yp := (mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)).2
  have charged : C.card ≤ (LargeHeightTwo.marks X P y).card := by
    apply count_inj (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨ha,h⟩ := mem_filter.mp ht
      have sub := (mem_powersetCard.mp ha).1
      exact mem_filter.mpr ⟨h,mem_insert_self _ _,insert_subset (mem_insert_self _ _)
        (fun _ hx => mem_insert_of_mem (sub hx))⟩
    intro T ht U hu eq
    have yt : y ∉ T := fun h => yp ((mem_powersetCard.mp (mem_filter.mp ht).1).1 h)
    have yu : y ∉ U := fun h => yp ((mem_powersetCard.mp (mem_filter.mp hu).1).1 h)
    change insert y T = insert y U at eq
    have h := congrArg (fun R : Block => R.erase y) eq
    simpa only [erase_insert yt,erase_insert yu] using h
  have allPairs : A.card = 78 := by
    unfold A
    rw [card_powersetCard,size]
    decide
  have mid : M.card * 2 ≤ P.card := HeightSixteenMixed.midpoint_pairs P y
  have ns : S.card ≤ 1 := by
    unfold S
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 (near_size y z)).trans (by decide)
  have nf : F.card ≤ 3 := by
    unfold F
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 (far_size y z)).trans (by decide)
  have a := (card_le_card cover).trans (card_union_le ..)
  have b := card_union_le M (S ∪ F)
  have c := card_union_le S F
  omega

private def shared (X : Block) (y z : ℤ) :=
  (privateSet X).filter fun T => y ∈ T ∧ z ∈ T

private theorem joint (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (extra : X \ P = {y,z}) (ne : y ≠ z) (off : ¬ (d:ℤ) ∣ y-lo P) :
    8 ≤ (shared X y z).card := by
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)
  obtain ⟨zx,zp⟩ := mem_sdiff.mp (show z ∈ X \ P by rw [extra]; simp)
  let D := P \ (near y z ∪ far y z)
  have lower : 8 ≤ D.card := by
    have ns := near_size y z
    have nf := far_size y z
    have cap := card_union_le (near y z) (far y z)
    have all : P ⊆ D ∪ (near y z ∪ far y z) := by
      intro x hx
      by_cases h : x ∈ near y z ∪ far y z
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := (card_le_card all).trans (card_union_le ..)
    omega
  refine lower.trans ?_
  apply count_inj (fun a : ℤ => ({y,z,a} : Block))
  · intro a ha
    obtain ⟨pa,out⟩ := mem_sdiff.mp ha
    have ya : y ≠ a := fun e => yp (e.symm ▸ pa)
    have za : z ≠ a := fun e => zp (e.symm ▸ pa)
    refine mem_filter.mpr ⟨?_,by simp,by simp⟩
    refine mem_private.mpr ⟨insert_subset yx (insert_subset zx
      (singleton_subset_iff.mpr (hp.sub pa))),?_,?_⟩
    · rw [card_insert_of_notMem (by simp [ne,ya]),card_pair za]
    rintro ⟨Q,sq,⟨e,lq⟩,part⟩
    have meet : a ∈ P ∩ Q := mem_inter.mpr ⟨pa,part (by simp)⟩
    rcases shape lp lq sq extra ne off (part (by simp)) (part (by simp)) ⟨a,meet⟩ with h|h
    · exact out (mem_union_left _ (h meet))
    exact out (mem_union_right _ (h meet))
  intro a ha b _ eq
  have pa := (mem_sdiff.mp ha).1
  have mem : a ∈ ({y,z,b} : Block) := by
    change ({y,z,a} : Block) = {y,z,b} at eq
    rw [← eq]
    simp
  rw [mem_insert,mem_insert,mem_singleton] at mem
  rcases mem with h|h|h
  · exact (yp (h ▸ pa)).elim
  · exact (zp (h ▸ pa)).elim
  exact h

theorem bound (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (two : X.card = P.card+2) (off : ∀ z ∈ X, z ∉ P → ¬ (d:ℤ) ∣ z-lo P) :
    144 ≤ (privateSet X).card := by
  have count : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨y,z,ne,extra⟩ := card_eq_two.mp count
  obtain ⟨yx,yp⟩ := mem_sdiff.mp (show y ∈ X \ P by rw [extra]; simp)
  obtain ⟨zx,zp⟩ := mem_sdiff.mp (show z ∈ X \ P by rw [extra]; simp)
  have rev : X \ P = {z,y} := extra.trans (Finset.pair_comm y z)
  have first := single hp lp size extra ne (off y yx yp)
  have second := single hp lp size rev ne.symm (off z zx zp)
  have last := joint hp lp size extra ne (off y yx yp)
  have dis : Disjoint (LargeHeightTwo.marks X P y) (LargeHeightTwo.marks X P z) := by
    apply disjoint_left.mpr
    intro T ht hu
    have yin := (mem_filter.mp ht).2.1
    have sub := (mem_filter.mp hu).2.2
    exact yp ((mem_insert.mp (sub yin)).resolve_left ne)
  have dis' : Disjoint (LargeHeightTwo.marks X P y ∪ LargeHeightTwo.marks X P z)
      (shared X y z) := by
    apply disjoint_left.mpr
    intro T ht hu
    obtain ⟨hy,hz⟩ := (mem_filter.mp hu).2
    rcases mem_union.mp ht with h|h
    · exact zp ((mem_insert.mp ((mem_filter.mp h).2.2 hz)).resolve_left ne.symm)
    exact yp ((mem_insert.mp ((mem_filter.mp h).2.2 hy)).resolve_left ne)
  have sub : (LargeHeightTwo.marks X P y ∪ LargeHeightTwo.marks X P z) ∪
      shared X y z ⊆ privateSet X :=
    union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have total := card_le_card sub
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis] at total
  omega

/-- A sole nonintegral label can lose pairs only at half-integral
positions. Otherwise it charges every pair of the fourteen other points. -/
theorem mixed (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (two : X.card = P.card+2) (eq : X \ P = {y,z})
    (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P) :
    (if (d:ℤ) ∣ 2*(z-lo P) then 84 else 91) ≤
      ((privateSet X).filter fun T => z ∈ T).card := by
  have _sub := hp.sub
  have zx := (mem_sdiff.mp (show z ∈ X \ P by rw [eq]; simp)).1
  have onGrid (w : ℤ) (hw : w ∈ X.erase z) : (d:ℤ) ∣ w-lo P := by
    obtain ⟨ne,hx⟩ := mem_erase.mp hw
    by_cases h : w ∈ P
    · exact lp.divides (lo_mem lp.ne) h
    have o : w ∈ X \ P := mem_sdiff.mpr ⟨hx,h⟩
    rw [eq,mem_insert,mem_singleton] at o
    rwa [o.resolve_right ne]
  split
  · have h := HeightSixteenMixed.lower_grid zx off onGrid
    rw [size] at two
    rw [two] at h
    exact (by decide : 84 ≤ ((13+2:ℕ)-1).choose 2 - ((13+2:ℕ)-1)/2).trans h
  next notHalf =>
    have full : (powersetCard 2 (X.erase z)).card = 91 := by
      rw [card_powersetCard,card_erase_of_mem zx,two,size]
      decide
    rw [← full]
    apply count_inj (fun T : Block => insert z T)
    · intro T ht
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
      have out : z ∉ T := fun h => notMem_erase _ _ (sub h)
      refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
      refine mem_private.mpr ⟨insert_subset zx (sub.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem out,sz]
      rintro ⟨Q,sq,⟨e,lq⟩,part⟩
      have nt := card_pos.mp (show 0 < T.card by omega)
      have a := lo_mem nt
      have b := hi_mem nt
      have h := HeightSixteenMixed.forced off onGrid lq sq (part (mem_insert_self _ _))
        (sub a) (sub b) (part (mem_insert_of_mem a)) (part (mem_insert_of_mem b))
        (card_ge_two.mp sz.ge)
      apply notHalf
      rw [show 2*(z-lo P) = (lo T-lo P)+(hi T-lo P) by omega]
      exact dvd_add (onGrid _ (sub a)) (onGrid _ (sub b))
    intro T ht U hu same
    have zt : z ∉ T := fun h => notMem_erase _ _ ((mem_powersetCard.mp ht).1 h)
    have zu : z ∉ U := fun h => notMem_erase _ _ ((mem_powersetCard.mp hu).1 h)
    change insert z T = insert z U at same
    have cmp := congrArg (fun R : Block => R.erase z) same
    simpa only [erase_insert zt,erase_insert zu] using cmp

end
end Conjectures.Erdos272.Middle.HeightFifteenOffGrid
