module

public import LeanNext.ADClip

/-! paper/tex/pairs.tex, Lemma lem:pairs-clipped, eq:pairs-volume.
For n ≤ 99 the two exterior steps together with the anchor distance
fit in 98 places.  A class threatening the price at low intersection
height cannot occupy a whole interval of length 61 or more. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClip99
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t r p m cut : ℕ}
  {c x y : ℤ} {b : Bool}

def sides (g r : ℕ) : ℕ := if 2*r+g ≤ 98 then 2 else if r+g ≤ 98 then 1 else 0

def useAt (g t q u p : ℕ) :=
  let r := g/(u/p)
  if u ≤ 3*q ∧ t*r ≤ 98 then sides g r else 0

def value (g t q u : ℕ) := ∑ p ∈ u.primeFactors, useAt g t q u p

def room (x y : ℤ) (b : Bool) := if b then (99-y).toNat else (x-1).toNat
def slots (g t q a u : ℕ) := u.primeFactors.filter fun p =>
  u ≤ 3*q ∧ t*(g/(u/p)) ≤ 98 ∧ g/(u/p) ≤ a

/-- Both restrictions are necessary for each exterior certificate. -/
theorem permitted (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (hs : S ∈ G) (h : Outer S x y r p b)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    (y-x).natAbs/r*p ≤ 3*q ∧ t*r ≤ 98 := by
  constructor
  · obtain ⟨P,hP,line,hx,hy⟩ := h.inner
    have he : ((y-x).natAbs/r*p)*(r/p) = (y-x).natAbs := by
      rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h.prime),
        Nat.div_mul_cancel h.dv]
    have hw : (y-x).natAbs ≤ (P.card-1)*(r/p) := by
      have width := line.width_ge hx hy
      have cast : (((P.card-1)*(r/p) : ℕ) : ℤ) = ((P.card : ℤ)-1)*((r/p : ℕ) : ℤ) := by
        rw [Nat.cast_mul,Nat.cast_sub (card_pos.mpr line.ne),Nat.cast_one]
      omega
    have le := Nat.le_of_mul_le_mul_right (he.trans_le hw) line.pos
    have := data.volume_row sh hs
    have := card_le_card hP
    omega
  obtain ⟨z,_,⟨P,hP,_,_,_,hz⟩,least⟩ := h.ext_pt
  obtain ⟨T,hT,st,hzT⟩ := sh S hs z (hP hz)
  obtain ⟨e,line⟩ := data.good hs hT st
  have step := least e ⟨S ∩ T,inter_subset_left,line,mem_inter.mpr ⟨data.left hs,data.left hT⟩,
    mem_inter.mpr ⟨data.right hs,data.right hT⟩,mem_inter.mpr ⟨hP hz,hzT⟩⟩
  have fit := (line.bounds (inter_subset_left.trans (inside hs))).2.2
  have size : t ≤ (S ∩ T).card-1 := by
    have := data.size S hs
    have := data.size T hT
    have := card_le_card (union_subset (row_sub hs) (row_sub hT))
    have := card_union_add_card_inter S T
    omega
  exact (Nat.mul_le_mul size step).trans (by omega)

theorem outer (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ orders G x y,
      (slots (y-x).natAbs t q (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have onBoard : OffBoard G (board 99) x y :=
    fun _ hs _ hx _ _ => inside hs hx
  rw [← card_sigma (s := orders G x y) (σ := fun _ => ℕ) (t := slots g t q (room x y b))]
  apply count_cert (fun S a => Outer S x y (g/(a.1/a.2)) a.2 b)
  · intro S hs
    obtain ⟨hS,r,p,h⟩ := mem_filter.mp hs
    have hm := mem_board.mp (mem_filter.mp (h.mark_mem lt hS onBoard)).1
    have fit : r ≤ room x y b := by
      cases b <;> simp [mark,room] at hm ⊢ <;> omega
    have hp := Nat.prime_of_mem_primeFactors h.prime
    have hr : 0 < g/r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h.dv) (by omega)
    have he : g/((g/r*p)/p) = r := by
      rw [Nat.mul_div_cancel _ hp.pos,Nat.div_div_self h.dv hg]
    have hd := (mem_filter.mp (h.index hS lt)).2
    have hprime : p ∈ (g/r*p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,(Nat.mul_pos hr hp.pos).ne'⟩
    have ok := permitted data lt inside sh hS h ht hq
    refine ⟨⟨g/r*p,p⟩,mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨hprime,ok.1,?_⟩⟩,?_⟩
    · change t*(g/((g/r*p)/p)) ≤ 98 ∧ g/((g/r*p)/p) ≤ room x y b
      rw [he]
      exact ⟨ok.2,fit⟩
    change Outer S x y (g/((g/r*p)/p)) p b
    rwa [he]
  intro S hs T hT a _ h1 h2
  exact Outer.unique data.good (mem_filter.mp hs).1 (mem_filter.mp hT).1 lt h1 h2

theorem capacity (lt : x < y) (hx : x ∈ board 99) (hy : y ∈ board 99) (t q u : ℕ) :
    (slots (y-x).natAbs t q (room x y false) u).card +
      (slots (y-x).natAbs t q (room x y true) u).card ≤ value (y-x).natAbs t q u := by
  let g := (y-x).natAbs
  have := mem_board.mp hx
  have := mem_board.mp hy
  have one (p : ℕ) (_ : p ∈ u.primeFactors) :
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 98 ∧ g/(u/p) ≤ room x y false then 1 else 0) +
       (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 98 ∧ g/(u/p) ≤ room x y true then 1 else 0) ≤
        useAt g t q u p := by
    change (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 98 ∧ g/(u/p) ≤ (x-1).toNat then 1 else 0) +
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 98 ∧ g/(u/p) ≤ (99-y).toNat then 1 else 0) ≤
        useAt g t q u p
    dsimp only [useAt,sides,g]
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,slots,value] using sum_le_sum one

def total (cut g t q : ℕ) :=
  ∑ u ∈ g.divisors, if cut ≤ g ∧ u = g then ADSharp.missing u
    else max (ADSharp.missing u) (value g t q u)

def Pass (cut t q m : ℕ) := ∀ g ∈ range 99, total cut g t q ≤ m
instance (cut t q m : ℕ) : Decidable (Pass cut t q m) := by unfold Pass; infer_instance

theorem combine (D : Finset ℕ) (sub : D ⊆ g.divisors) (skip : cut ≤ g → g ∉ D)
    (t q : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D, value g t q u) ≤ total cut g t q := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then value g t q u else 0) ≤
        (if cut ≤ g ∧ u = g then ADSharp.missing u
         else max (ADSharp.missing u) (value g t q u)) := by
    by_cases h : cut ≤ g ∧ u = g
    · have absent : u ∉ D := h.2.symm ▸ skip h.1
      rw [ite_eq_right absent,ite_eq_right absent,ite_eq_left h,Nat.add_zero]
    rw [ite_eq_right h]
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h
  exact h

theorem bounded (data : ClassData G x y k) (lt : x < y) (inside : Inside 99 G)
    (sh : Shared G) (ne : G.Nonempty)
    (skip : cut ≤ (y-x).natAbs → (y-x).natAbs ∉ orders G x y) (pass : Pass cut t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) : G.card ≤ m := by
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have gap : (y-x).natAbs < 99 := by
    have := mem_board.mp hx
    have := mem_board.mp hy
    omega
  have two := Nat.add_le_add (outer data lt inside sh ht hq false)
    (outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => capacity lt hx hy t q u)
  have h := combine (g := (y-x).natAbs) (orders G x y) (filter_subset ..) skip t q
  exact (ADHeight.cover data lt sh).trans ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans
    (h.trans (pass _ (mem_range.mpr gap))))

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem start : Pass 99 0 99 29 := by decide +kernel
private theorem seven : Pass 99 7 99 21 := by decide +kernel
private theorem seven' : Pass 99 7 19 17 := by decide +kernel
private theorem eleven : Pass 99 11 99 16 := by decide +kernel
private theorem eleven' : Pass 99 11 14 12 := by decide +kernel
private theorem sixteen : Pass 99 16 10 11 := by decide +kernel
private theorem seventeen : Pass 99 17 9 9 := by decide +kernel
private theorem clipped : Pass 60 0 99 24 := by decide +kernel
private theorem four : Pass 60 4 99 22 := by decide +kernel
private theorem six : Pass 60 6 99 20 := by decide +kernel

end

/-- An attempted violation bounds the excess occupied volume by the
row count minus two. The high intersection estimates can therefore be
applied again with a successively smaller excess volume. -/
theorem check (k : ℕ) : CoreCheck 99 k (27-k) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+99 := by
    have sub : occupied H ⊆ board 99 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have pad : Inside 149 H := by
    intro S hs z hz
    have := mem_board.mp (inside hs hz)
    exact mem_board.mpr (by omega)
  have small : 99 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    obtain ⟨S,hs⟩ := ne
    have := mem_board.mp (inside hs (data.left hs))
    have := mem_board.mp (inside hs (data.right hs))
    omega
  have rowbound {T Q M : ℕ} (pass : Pass 99 T Q M)
      (hT : T+(occupied H).card+1 ≤ 2*k ∨ T = 0)
      (hQ : (occupied H).card ≤ k+Q) : H.card ≤ M :=
    bounded data lt inside sh ne small pass hT hQ
  by_contra! bad
  have h0 := rowbound start (.inr rfl) size
  by_cases high : 7+(occupied H).card+1 ≤ 2*k
  · have h7 := rowbound seven (.inl high) size
    have h7' := rowbound seven' (.inl high) (by omega)
    by_cases ha : 11+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h11 := rowbound eleven (.inl ha) size
    have h11' := rowbound eleven' (.inl ha) (by omega)
    by_cases hb : 16+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h16 := rowbound sixteen (.inl hb) (by omega)
    by_cases hc : 17+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h17 := rowbound seventeen (.inl hc) (by omega)
    omega
  have skip : 60 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    intro hg full
    have ext := ADClip.occupied_full data lt pad sh full
    omega
  have clipped0 := bounded data lt inside sh ne skip clipped (.inr rfl) size
  by_cases ha : 4+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h4 := bounded data lt inside sh ne skip four (.inl ha) size
  by_cases hb : 6+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h6 := bounded data lt inside sh ne skip six (.inl hb) size
  omega

theorem cap (w : Witness F n c B) (hn : 14 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-(B.card-(27-B.card))) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w le_rfl hu (check B.card)
  rwa [show n-B.card+(27-B.card) = n-(B.card-(27-B.card)) by omega] at p

theorem exact_price (w : Witness F n c B) (hn : 27 ≤ B.card) (hu : n ≤ 99) :
    Price ((board n).erase c) (avoidRows F c) (n-B.card) := by
  have p := cap w (by omega) hu
  rwa [Nat.sub_eq_zero_of_le hn,Nat.sub_zero] at p

end
end Conjectures.Erdos272.Middle.ADClip99
