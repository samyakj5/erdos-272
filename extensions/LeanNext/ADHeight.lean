module

public import LeanNext.ADSharp

/-! paper/tex/pairs.tex, Lemma lem:pairs-clipped, eq:pairs-volume.
Write q for occupied positions minus the minimum size k. For an
exterior extension, a row sharing the exterior point yields an
intersection of at least k−q terms. Its step cannot be smaller than
the exterior step. The represented order is bounded by 3q because
the original volume estimate holds separately for each member. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADHeight
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t r p m : ℕ}
  {c x y : ℤ} {b : Bool}

def sides (g r : ℕ) : ℕ := if 2*r+g ≤ 148 then 2 else if r+g ≤ 148 then 1 else 0

def useAt (g t q u p : ℕ) :=
  let r := g/(u/p)
  if u ≤ 3*q ∧ t*r ≤ 148 then sides g r else 0

def value (g t q u : ℕ) := ∑ p ∈ u.primeFactors, useAt g t q u p

def total (g t q : ℕ) :=
  ∑ u ∈ g.divisors, max (ADSharp.missing u) (value g t q u)

def Pass (t q m : ℕ) := ∀ g ∈ range 149, total g t q ≤ m

instance (t q m : ℕ) : Decidable (Pass t q m) := by unfold Pass; infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem start : Pass 0 150 37 := by decide +kernel
theorem three : Pass 3 150 34 := by decide +kernel
theorem five : Pass 5 150 29 := by decide +kernel
theorem ten : Pass 10 150 26 := by decide +kernel
theorem thirteen : Pass 13 150 23 := by decide +kernel
theorem fifteen : Pass 15 150 20 := by decide +kernel
theorem clipped : Pass 15 18 13 := by decide +kernel

end

def room (x y : ℤ) (b : Bool) := if b then (149-y).toNat else (x-1).toNat
def slots (g t q a u : ℕ) := u.primeFactors.filter fun p =>
  u ≤ 3*q ∧ t*(g/(u/p)) ≤ 148 ∧ g/(u/p) ≤ a

/-- Both restrictions are necessary for each exterior certificate. -/
theorem permitted (data : ClassData G x y k) (lt : x < y) (inside : Inside 149 G)
    (sh : Shared G) (hs : S ∈ G) (h : Outer S x y r p b)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    (y-x).natAbs/r*p ≤ 3*q ∧ t*r ≤ 148 := by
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

theorem outer (data : ClassData G x y k) (lt : x < y) (inside : Inside 149 G)
    (sh : Shared G) (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ orders G x y,
      (slots (y-x).natAbs t q (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have onBoard : OffBoard G (board 149) x y :=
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
    · change t*(g/((g/r*p)/p)) ≤ 148 ∧ g/((g/r*p)/p) ≤ room x y b
      rw [he]
      exact ⟨ok.2,fit⟩
    change Outer S x y (g/((g/r*p)/p)) p b
    rwa [he]
  intro S hs T hT a _ h1 h2
  exact Outer.unique data.good (mem_filter.mp hs).1 (mem_filter.mp hT).1 lt h1 h2

theorem capacity (lt : x < y) (hx : x ∈ board 149) (hy : y ∈ board 149) (t q u : ℕ) :
    (slots (y-x).natAbs t q (room x y false) u).card +
      (slots (y-x).natAbs t q (room x y true) u).card ≤ value (y-x).natAbs t q u := by
  let g := (y-x).natAbs
  have := mem_board.mp hx
  have := mem_board.mp hy
  have one (p : ℕ) (_ : p ∈ u.primeFactors) :
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 148 ∧ g/(u/p) ≤ room x y false then 1 else 0) +
       (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 148 ∧ g/(u/p) ≤ room x y true then 1 else 0) ≤
        useAt g t q u p := by
    change (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 148 ∧ g/(u/p) ≤ (x-1).toNat then 1 else 0) +
      (if u ≤ 3*q ∧ t*(g/(u/p)) ≤ 148 ∧ g/(u/p) ≤ (149-y).toNat then 1 else 0) ≤
        useAt g t q u p
    dsimp only [useAt,sides,g]
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,slots,value] using sum_le_sum one

theorem combine (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D, value g t q u) ≤ total g t q := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then value g t q u else 0) ≤
        max (ADSharp.missing u) (value g t q u) := by
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at h
  exact h

theorem cover (data : ClassData G x y k) (lt : x < y) (sh : Shared G) :
    G.card ≤ (ADSharp.gaps G x y).card +
      ((outsiders G x y false).card + (outsiders G x y true).card) := by
  refine le_trans ?_ (Nat.add_le_add_left (card_union_le _ _) _)
  apply count_union
  intro S hs
  have bad : ¬ AP (PairRay.reach S x y) := by
    have eq : PairRay.reach S x y = S := by
      unfold PairRay.reach
      apply filter_true_of_mem
      intro z hz
      obtain ⟨T,ht,st,hzt⟩ := sh S hs z hz
      exact ⟨S ∩ T,inter_subset_left,data.good hs ht st,
        mem_inter.mpr ⟨data.left hs,data.left ht⟩,mem_inter.mpr ⟨data.right hs,data.right ht⟩,
        mem_inter.mpr ⟨hz,hzt⟩⟩
    rw [eq]
    exact data.bad S hs
  rcases certificates lt (data.left hs) (data.right hs) bad with h|⟨r,p,b,h⟩
  · exact .inl (mem_filter.mpr ⟨hs,h⟩)
  right
  cases b
  · exact mem_union_left _ (mem_filter.mpr ⟨hs,r,p,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hs,r,p,h⟩)

theorem bounded (data : ClassData G x y k) (lt : x < y) (inside : Inside 149 G)
    (sh : Shared G) (ne : G.Nonempty) (pass : Pass t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) : G.card ≤ m := by
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have gap : (y-x).natAbs < 149 := by
    have := mem_board.mp hx
    have := mem_board.mp hy
    omega
  have two := Nat.add_le_add (outer data lt inside sh ht hq false)
    (outer data lt inside sh ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => capacity lt hx hy t q u)
  have h := combine (g := (y-x).natAbs) (orders G x y) (filter_subset ..) t q
  exact (cover data lt sh).trans ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans
    (h.trans (pass _ (mem_range.mpr gap))))

/-- Seven parameter choices cover all residual sizes and all heights.
In the final range a potential violation first forces q ≤ 18. -/
theorem check (k : ℕ) : CoreCheck 149 k (39-k) := by
  intro H a b lt inside data sh three_rows _ volume _ _
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+150 := by
    have sub : occupied H ⊆ board 149 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have rowbound {T Q M : ℕ} (pass : Pass T Q M)
      (hT : T+(occupied H).card+1 ≤ 2*k ∨ T = 0)
      (hQ : (occupied H).card ≤ k+Q) : H.card ≤ M :=
    bounded data lt inside sh ne pass hT hQ
  have h0 := rowbound start (Or.inr rfl) size
  by_cases ha : 3+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h3 := rowbound three (Or.inl ha) size
  by_cases hb : 5+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h5 := rowbound five (Or.inl hb) size
  by_cases hc : 10+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h10 := rowbound ten (Or.inl hc) size
  by_cases hd : 13+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h13 := rowbound thirteen (Or.inl hd) size
  by_cases he : 15+(occupied H).card+1 ≤ 2*k
  case neg => omega
  have h15 := rowbound fifteen (Or.inl he) size
  by_cases small : (occupied H).card ≤ k+18
  · have h18 := rowbound clipped (Or.inl he) small
    omega
  omega

theorem cap (w : Witness F n c B) (hn : 20 ≤ B.card) (hu : n ≤ 149) :
    Price ((board n).erase c) (avoidRows F c) (n-(B.card-(39-B.card))) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w le_rfl hu (check B.card)
  rwa [show n-B.card+(39-B.card) = n-(B.card-(39-B.card)) by omega] at p

theorem exact_price (w : Witness F n c B) (hn : 39 ≤ B.card) (hu : n ≤ 149) :
    Price ((board n).erase c) (avoidRows F c) (n-B.card) := by
  have p := cap w (by omega) hu
  rwa [Nat.sub_eq_zero_of_le hn,Nat.sub_zero] at p

end
end Conjectures.Erdos272.Middle.ADHeight
