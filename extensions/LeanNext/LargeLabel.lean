module

public import LeanNext.LargeClose

/-!
One-label private triples in paper/tex/large.tex, lines 167–182 and
1986–1989, the individual midpoint deduction in Proposition lg:high.
An arbitrary initial segment of the long core suffices. A larger grid
which spans a non-midpoint pair and the label would put the label
within the exceptional range of integral end gaps.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeLabel
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q U T : Block} {d e h : ℕ} {x y a b : ℤ}

private theorem adjacent (x : ℤ) (hd : 0 < d) :
    Line ({x,x+d} : Block) d := by
  have eq : seqAP x d 2 = {x,x+d} := by
    rw [seqAP, show range 2 = {1,0} by decide, image_insert, image_singleton]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.pair_comm ..
  rw [← eq]
  exact seqAP_line x hd (by decide)

private theorem separated (hp : Longest X P) (lp : Line P d)
    (hy : y ∈ X) (out : y ∉ P) (hx : x ∈ P) :
    x-y ≠ (d : ℤ) ∧ y-x ≠ (d : ℤ) := by
  constructor
  · intro eq
    have l := adjacent y lp.pos
    rw [show y + (d : ℤ) = x by omega] at l
    have sub : ({y,x} : Block) ⊆ X :=
      insert_subset hy (singleton_subset_iff.mpr (hp.sub hx))
    exact out (hp.no_extend lp l sub hx (by simp) (by simp))
  · intro eq
    have l := adjacent x lp.pos
    rw [show x + (d : ℤ) = y by omega] at l
    have sub : ({x,y} : Block) ⊆ X :=
      insert_subset (hp.sub hx) (singleton_subset_iff.mpr hy)
    exact out (hp.no_extend lp l sub hx (by simp) (by simp))

private theorem gap {z : ℤ} (hd : 0 < d) (pos : 0 < z)
    (dv : (d : ℤ) ∣ z) (ne : z ≠ (d : ℤ))
    (ub : z ≤ (d : ℤ) * ((h-2 : ℕ) : ℤ)) :
    ∃ g : ℕ, 2 ≤ g ∧ g ≤ h-2 ∧ z = (g : ℤ) * d := by
  obtain ⟨g,rfl⟩ := dv
  have hd' : (0 : ℤ) < d := by omega
  have hg : 0 < g := by
    by_contra! hn
    exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos hd'.le hn)
  have one : g ≠ 1 := by
    intro he
    exact ne (by rw [he,mul_one])
  have up : g ≤ ((h-2 : ℕ) : ℤ) := (mul_le_mul_iff_right₀ hd').mp ub
  exact ⟨g.toNat,by omega,by omega,by rw [Int.toNat_of_nonneg hg.le,mul_comm]⟩

/-- Only one point of X is outside P. If the spanning line's step
is not a multiple of the core step, both inward neighbors of the
chosen pair must be that one point. -/
private theorem step_multiple (lp : Line P d) (lq : Line Q e)
    (sub : Q ⊆ insert y P) (pa : a ∈ P) (pb : b ∈ P)
    (qa : a ∈ Q) (qb : b ∈ Q) (lt : a < b) (mid : a+b ≠ 2*y) :
    (d : ℤ) ∣ (e : ℤ) := by
  by_contra nd
  have l : a + (e : ℤ) = y := by
    rcases mem_insert.mp (sub (lq.next qa qb lt)) with eq | mem
    · exact eq
    exact (nd (by simpa using lp.divides pa mem)).elim
  have r : b - (e : ℤ) = y := by
    rcases mem_insert.mp (sub (lq.prev qa qb lt)) with eq | mem
    · exact eq
    exact (nd (by simpa using lp.divides mem pb)).elim
  exact mid (by omega)

/-- A spanning line through a non-midpoint pair forces a short
integral gap at one end of the full core. -/
private theorem near_of_span (hp : Longest X P) (lp : Line P d)
    (eq : X = insert y P) (out : y ∉ P) (size : h-1 ≤ P.card)
    (lq : Line Q e) (sub : Q ⊆ X) (qy : y ∈ Q)
    (pa : a ∈ P) (pb : b ∈ P) (qa : a ∈ Q) (qb : b ∈ Q)
    (lt : a < b) (mid : a+b ≠ 2*y)
    (width : b-a ≤ (d : ℤ) * ((h-2 : ℕ) : ℤ)) : LargeClose.Near h X := by
  have sub' : Q ⊆ insert y P := eq ▸ sub
  have dv := step_multiple lp lq sub' pa pb qa qb lt mid
  have dy : (d : ℤ) ∣ y-a := dv.trans (lq.divides qa qy)
  have ends : y < lo P ∨ hi P < y := by
    by_contra! inside
    exact out ((lp.mem_iff pa).mpr ⟨inside.1,inside.2,dy⟩)
  have he := lq.pos
  have ew := (lq.sep qa qb lt).trans width
  rcases ends with left | right
  · have ay : y < a := left.trans_le (lo_le pa)
    have nextP : y + (e : ℤ) ∈ P :=
      (mem_insert.mp (sub' (lq.next qy qa ay))).resolve_left (by omega)
    have dist : (d : ℤ) ∣ lo P - y := by
      rw [show lo P - y = (lo P - a) - (y - a) by ring]
      exact dvd_sub (lp.divides pa (lo_mem lp.ne)) dy
    have far := (separated hp lp (sub qy) out (lo_mem lp.ne)).1
    have bd : lo P - y ≤ (e : ℤ) := by
      have := lo_le nextP
      omega
    obtain ⟨g,glo,ghi,ge⟩ := gap lp.pos (sub_pos.mpr left) dist far (bd.trans ew)
    exact ⟨P,y,d,g,eq,out,lp,size,glo,ghi,Or.inl (by omega)⟩
  · have ay : a < y := (le_hi pa).trans_lt right
    have prevP : y - (e : ℤ) ∈ P :=
      (mem_insert.mp (sub' (lq.prev qa qy ay))).resolve_left (by omega)
    have dist : (d : ℤ) ∣ y - hi P := by
      rw [show y - hi P = (y - a) - (hi P - a) by ring]
      exact dvd_sub dy (lp.divides pa (hi_mem lp.ne))
    have far := (separated hp lp (sub qy) out (hi_mem lp.ne)).2
    have bd : y - hi P ≤ (e : ℤ) := by
      have := le_hi prevP
      omega
    obtain ⟨g,glo,ghi,ge⟩ := gap lp.pos (sub_pos.mpr right) dist far (bd.trans ew)
    exact ⟨P,y,d,g,eq,out,lp,size,glo,ghi,Or.inr (by omega)⟩

private theorem two_ends (size : T.card = 2) :
    lo T ∈ T ∧ hi T ∈ T ∧ lo T < hi T ∧ T = {lo T,hi T} := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have lt := card_ge_two.mp size.ge
  refine ⟨lo_mem ne,hi_mem ne,lt,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (lo_mem ne) (singleton_subset_iff.mpr (hi_mem ne))
  rw [size,card_pair lt.ne]

/-- Each midpoint pair consumes two distinct positions in U.
Both endpoint maps are injective and their images are disjoint. -/
private theorem midpoint_count (U : Block) (y : ℤ) :
    2 * ((powersetCard 2 U).filter (fun T => lo T + hi T = 2*y)).card ≤ U.card := by
  let B := (powersetCard 2 U).filter (fun T => lo T + hi T = 2*y)
  have parts (T : Block) (ht : T ∈ B) :
      lo T ∈ U ∧ hi T ∈ U ∧ lo T < y ∧ y < hi T ∧
      lo T + hi T = 2*y ∧ T = {lo T,hi T} := by
    obtain ⟨ht,mid⟩ := mem_filter.mp ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨l,r,lt,eq⟩ := two_ends sz
    exact ⟨sub l,sub r,by omega,by omega,mid,eq⟩
  have injL : Set.InjOn lo (↑B : Set Block) := by
    intro T ht Q hq same
    obtain ⟨_,_,_,_,mt,et⟩ := parts T ht
    obtain ⟨_,_,_,_,mq,eq⟩ := parts Q hq
    have he : hi T = hi Q := by omega
    have pair : ({lo T,hi T} : Block) = {lo Q,hi Q} := by rw [same,he]
    exact et.trans (pair.trans eq.symm)
  have injH : Set.InjOn hi (↑B : Set Block) := by
    intro T ht Q hq same
    obtain ⟨_,_,_,_,mt,et⟩ := parts T ht
    obtain ⟨_,_,_,_,mq,eq⟩ := parts Q hq
    have he : lo T = lo Q := by omega
    have pair : ({lo T,hi T} : Block) = {lo Q,hi Q} := by rw [same,he]
    exact et.trans (pair.trans eq.symm)
  have dis : Disjoint (B.image lo) (B.image hi) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨Q,hq,he⟩ := mem_image.mp hw
    have lt := (parts T ht).2.2.1
    have gt := (parts Q hq).2.2.2.1
    omega
  have sub : B.image lo ∪ B.image hi ⊆ U := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact (parts T ht).1
    · obtain ⟨T,ht,rfl⟩ := mem_image.mp h
      exact (parts T ht).2.1
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn injL,card_image_of_injOn injH] at bound
  change 2 * B.card ≤ U.card
  omega

private theorem segment_price (hp : Longest X P) (lp : Line P d)
    (eq : X = insert y P) (out : y ∉ P) (us : U ⊆ P)
    (lu : Line U d) (uc : U.card = h-1) (low : 10 ≤ h)
    (miss : ¬ LargeClose.Near h X) :
    (h-1).choose 2 - (h-1)/2 ≤ (privateSet X).card := by
  let A := powersetCard 2 U
  let mid := fun T : Block => lo T + hi T = 2*y
  let B := A.filter mid
  let C := A.filter fun T => ¬ mid T
  have size : h-1 ≤ P.card := uc ▸ card_le_card us
  have hy : y ∈ X := eq.symm ▸ mem_insert_self y P
  have parts (T : Block) (ht : T ∈ C) : T ⊆ U ∧ T.card = 2 ∧ ¬ mid T := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp a).1,(mem_powersetCard.mp a).2,b⟩
  have priv : C.card ≤ (privateSet X).card := by
    apply card_le_card_of_injOn (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨sub,sz,nm⟩ := parts T ht
      have ts := sub.trans us
      have yt : y ∉ T := fun h => out (ts h)
      refine mem_private.mpr ⟨insert_subset hy (ts.trans hp.sub),?_,?_⟩
      · rw [card_insert_of_notMem yt,sz]
      rintro ⟨Q,sq,⟨e,lq⟩,contain⟩
      obtain ⟨l,r,lt,_⟩ := two_ends sz
      have w := lu.width_ge (sub l) (sub r)
      rw [show (U.card : ℤ) - 1 = ((h-2 : ℕ) : ℤ) by omega,mul_comm] at w
      exact miss (near_of_span hp lp eq out size lq sq (contain (mem_insert_self _ _))
        (ts l) (ts r) (contain (mem_insert_of_mem l)) (contain (mem_insert_of_mem r)) lt nm w)
    · intro T ht Q hq same
      have yt : y ∉ T := fun h => out (us ((parts T ht).1 h))
      have yq : y ∉ Q := fun h => out (us ((parts Q hq).1 h))
      change insert y T = insert y Q at same
      have h := congrArg (fun S : Block => S.erase y) same
      simpa only [erase_insert yt,erase_insert yq] using h
  have count : B.card + C.card = A.card := card_filter_add_card_filter_not mid
  have allPairs : A.card = (h-1).choose 2 := by
    unfold A
    rw [card_powersetCard,uc]
  have bd : 2 * B.card ≤ U.card := midpoint_count U y
  omega

/-- The one-label price with the sharp midpoint allowance. -/
theorem individual_sharp (hp : Longest X P) (one : X.card = P.card+1)
    (low : 10 ≤ h) (high : h ≤ X.card) (miss : ¬ LargeClose.Near h X) :
    (h-1).choose 2 - (h-1)/2 ≤ (privateSet X).card := by
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr (show ¬ X ⊆ P from
    fun sub => by have := card_le_card sub; omega)
  obtain ⟨yx,out⟩ := mem_sdiff.mp hy
  have eq : X = insert y P := by
    symm
    apply eq_of_subset_of_card_le (insert_subset yx hp.sub)
    rw [card_insert_of_notMem out,one]
  have lp := hp.ap.line
  obtain ⟨j,_,reprP⟩ := lp.exact
  have cardP : P.card = j+1 := by
    conv => lhs; rw [reprP,seqAP_card _ lp.pos]
  let U := seqAP (lo P) (step P) (h-1)
  have us : U ⊆ P := by
    intro a ha
    obtain ⟨i,lt,he⟩ := mem_seqAP.mp ha
    rw [reprP]
    exact mem_seqAP.mpr ⟨i,by omega,he⟩
  have lu : Line U (step P) := seqAP_line _ lp.pos (by omega)
  have uc : U.card = h-1 := seqAP_card _ lp.pos
  exact segment_price hp lp eq out us lu uc low miss

theorem individual (hp : Longest X P) (one : X.card = P.card+1)
    (lo : 10 ≤ h) (hi : h ≤ X.card) (miss : ¬ LargeClose.Near h X) :
    (h-1).choose 2 - (h-1) ≤ (privateSet X).card := by
  have hs := individual_sharp hp one lo hi miss
  omega

end
end Conjectures.Erdos272.Middle.LargeLabel
