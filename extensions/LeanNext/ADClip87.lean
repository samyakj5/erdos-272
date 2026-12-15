module

public import LeanNext.ADClip

/-! paper/tex/pairs.tex, Lemma lem:pairs-clipped, eq:pairs-volume.
For n ≤ 87 the two exterior steps together with the anchor distance
fit in 86 places.  When the entire anchor gap occurs as an order, all
of its divisors are present and the missing-order terms vanish. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClip87
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t r p m cut : ℕ}
  {c x y : ℤ} {b : Bool}

def sides (g r : ℕ) : ℕ := if 2*r+g ≤ 86 then 2 else if r+g ≤ 86 then 1 else 0

def useAt (g t q u p : ℕ) :=
  let r := g/(u/p)
  if u ≤ 3*q ∧ t*r ≤ 86 then sides g r else 0

def value (g t q u : ℕ) := ∑ p ∈ u.primeFactors, useAt g t q u p

def room (x y : ℤ) (b : Bool) := if b then (87-y).toNat else (x-1).toNat
def slots (g t q a u : ℕ) := u.primeFactors.filter fun p =>
  u ≤ 3*q ∧ t*(g/(u/p)) ≤ 86 ∧ g/(u/p) ≤ a

/-- Both restrictions are necessary for each exterior certificate. -/
theorem permitted (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (hs : S ∈ G) (h : Outer S x y r p b)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    (y-x).natAbs/r*p ≤ 3*q ∧ t*r ≤ 86 := by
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

theorem outer (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ orders G x y,
      (slots (y-x).natAbs t q (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have onBoard : OffBoard G (board 87) x y :=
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
    · change t*(g/((g/r*p)/p)) ≤ 86 ∧ g/((g/r*p)/p) ≤ room x y b
      rw [he]
      exact ⟨ok.2,fit⟩
    change Outer S x y (g/((g/r*p)/p)) p b
    rwa [he]
  intro S hs T hT a _ h1 h2
  exact Outer.unique data.good (mem_filter.mp hs).1 (mem_filter.mp hT).1 lt h1 h2

theorem capacity (lt : x < y) (hx : x ∈ board 87) (hy : y ∈ board 87) (t q u : ℕ) :
    (slots (y-x).natAbs t q (room x y false) u).card +
      (slots (y-x).natAbs t q (room x y true) u).card ≤ value (y-x).natAbs t q u := by
  let g := (y-x).natAbs
  have := mem_board.mp hx
  have := mem_board.mp hy
  have one (p : ℕ) (_ : p ∈ u.primeFactors) :
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 86 ∧ g/(u/p) ≤ room x y false then 1 else 0) +
       (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 86 ∧ g/(u/p) ≤ room x y true then 1 else 0) ≤
        useAt g t q u p := by
    change (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 86 ∧ g/(u/p) ≤ (x-1).toNat then 1 else 0) +
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 86 ∧ g/(u/p) ≤ (87-y).toNat then 1 else 0) ≤
        useAt g t q u p
    dsimp only [useAt,sides,g]
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,slots,value] using sum_le_sum one

def total (cut g t q : ℕ) :=
  ∑ u ∈ g.divisors, if cut ≤ g ∧ u = g then ADSharp.missing u
    else max (ADSharp.missing u) (value g t q u)

def Pass (cut t q m : ℕ) := ∀ g ∈ range 87, total cut g t q ≤ m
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

theorem bounded (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (ne : G.Nonempty)
    (skip : cut ≤ (y-x).natAbs → (y-x).natAbs ∉ orders G x y) (pass : Pass cut t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) : G.card ≤ m := by
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have gap : (y-x).natAbs < 87 := by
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


/-- With full order present, no row can have a hole and the exterior
certificates alone bound the row count. -/
theorem filled (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G) (full : (y-x).natAbs ∈ orders G x y)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ ∑ u ∈ (y-x).natAbs.divisors, value (y-x).natAbs t q u := by
  obtain ⟨_,S,hs,join⟩ := (mem_filter.mp full).2
  rw [Nat.div_self (show 0 < (y-x).natAbs by omega)] at join
  have gaps : ADSharp.gaps G x y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht'
    obtain ⟨ht',r,hole⟩ := mem_filter.mp ht'
    exact ADSharp.forbidden data.good lt ht' hs hole
      (subray join (one_dvd _) hole.dv (Nat.pos_of_dvd_of_pos hole.dv (by omega)))
  have charge := ADHeight.cover data lt sh
  rw [gaps,card_empty,zero_add] at charge
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (outer data lt inside sh ht hq false)
    (outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => capacity lt hx hy t q u)
  exact (charge.trans e).trans (sum_le_sum_of_subset (filter_subset ..))

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem start : Pass 87 0 87 24 := by decide +kernel
private theorem six : Pass 87 6 87 21 := by decide +kernel
private theorem six' : Pass 87 6 19 17 := by decide +kernel
private theorem eight : Pass 87 8 15 14 := by decide +kernel
private theorem eleven : Pass 87 11 12 11 := by decide +kernel
private theorem fourteen : Pass 0 14 9 10 := by decide +kernel
private theorem fourteen' : ∀ g ∈ range 87, (∑ u ∈ g.divisors, value g 14 9 u) ≤ 10 := by
  decide +kernel
private theorem fifteen : Pass 87 15 8 9 := by decide +kernel
private theorem clipped : Pass 60 0 87 22 := by decide +kernel
private theorem three : Pass 60 3 87 20 := by decide +kernel
private theorem five : Pass 60 5 18 18 := by decide +kernel

end

/-- Restrict the excess volume by the certificate count and then use
the resulting larger minimum intersection to count again. -/
theorem check (k : ℕ) : CoreCheck 87 k (24-k) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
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
  have gap : (b-a).natAbs < 87 := by
    obtain ⟨S,hs⟩ := ne
    have := mem_board.mp (inside hs (data.left hs))
    have := mem_board.mp (inside hs (data.right hs))
    omega
  have small : 87 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by omega
  have rowbound {T Q M : ℕ} (pass : Pass 87 T Q M)
      (hT : T+(occupied H).card+1 ≤ 2*k ∨ T = 0)
      (hQ : (occupied H).card ≤ k+Q) : H.card ≤ M :=
    bounded data lt inside sh ne small pass hT hQ
  by_contra! bad
  have h0 := rowbound start (.inr rfl) size
  by_cases high : 6+(occupied H).card+1 ≤ 2*k
  · have h6 := rowbound six (.inl high) size
    have h6' := rowbound six' (.inl high) (by omega)
    by_cases ha : 8+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h8 := rowbound eight (.inl ha) (by omega)
    by_cases hb : 11+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h11 := rowbound eleven (.inl hb) (by omega)
    by_cases hc : 14+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h14 : H.card ≤ 10 := by
      by_cases full : (b-a).natAbs ∈ orders H a b
      · exact (filled data lt inside sh full (t := 14) (q := 9) (.inl hc) (by omega)).trans
          (fourteen' _ (mem_range.mpr gap))
      exact bounded data lt inside sh ne (fun _ => full) fourteen (.inl hc) (by omega)
    by_cases hd : 15+(occupied H).card+1 ≤ 2*k
    case neg => omega
    have h15 := rowbound fifteen (.inl hd) (by omega)
    omega
  have skip : 60 ≤ (b-a).natAbs → (b-a).natAbs ∉ orders H a b := by
    intro hg full
    have ext := ADClip.occupied_full data lt pad sh full
    omega
  have clipped0 := bounded data lt inside sh ne skip clipped (.inr rfl) size
  by_cases ha : 3+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h3 := bounded data lt inside sh ne skip three (.inl ha) size
  by_cases hb : 5+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h5 := bounded data lt inside sh ne skip five (.inl hb) (by omega)
  omega

theorem cap (w : Witness F n c B) (hn : 12 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-(B.card-(24-B.card))) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w le_rfl hu (check B.card)
  rwa [show n-B.card+(24-B.card) = n-(B.card-(24-B.card)) by omega] at p

theorem exact_price (w : Witness F n c B) (hn : 24 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-B.card) := by
  have p := cap w (by omega) hu
  rwa [Nat.sub_eq_zero_of_le hn,Nat.sub_zero] at p

end
end Conjectures.Erdos272.Middle.ADClip87

