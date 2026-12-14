module

public import LeanNext.CoreDivisors

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped, lem:pairs-size.
At a fixed pair of anchors we count an exterior extension only when
its first exterior point fits on the board. A missing order cannot
also be represented, so the larger of these two costs suffices.
The resulting bound depends on the actual minimum size of an avoider. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSharp
open Finset WorstPoint CoverGraph PriceLink PairRay
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {S T B W : Block} {x y c : ℤ} {n k r g a j : ℕ}

def missing (u : ℕ) := if 2 ≤ u.primeFactors.card then 1 else 0

/-- Even a different member of the family cannot realize a hole. -/
theorem forbidden (hf : Good G) (lt : x < y) (hs : S ∈ G) (ht : T ∈ G)
    (a : Hole S x y r) (b : joins T x y r) : False := by
  have ne : S ≠ T := fun e => a.missing (e.symm ▸ b)
  obtain ⟨d,hd⟩ := hf hs ht ne
  have both (p : ℕ) (hp : p ∈ ((y-x).natAbs/r).primeFactors) : d ∣ r*p := by
    have dvd := Nat.mul_dvd_of_dvd_div a.dv (Nat.dvd_of_mem_primeFactors hp)
    exact common_dvd lt (a.present p hp) (subray b (dvd_mul_right _ _) dvd
      (Nat.pos_of_dvd_of_pos dvd (by omega))) hd
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp a.many
  have hc := Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) |>.mpr hpq
  have hr : d ∣ r := by
    simpa [Nat.gcd_mul_left,hc.gcd_eq_one] using Nat.dvd_gcd (both p hp) (both q hq)
  obtain ⟨_,hs',_,hx,hy⟩ := a.present p hp
  obtain ⟨_,ht',_,hx',hy'⟩ := b
  have hj : joins S x y d := ⟨_,inter_subset_left,hd,
    mem_inter.mpr ⟨hs' hx,ht' hx'⟩,mem_inter.mpr ⟨hs' hy,ht' hy'⟩⟩
  exact a.missing (subray hj hr a.dv (Nat.pos_of_dvd_of_pos a.dv (by omega)))

def gaps (G : Family) (x y : ℤ) := G.filter (fun S => ∃ r, Hole S x y r)

theorem gaps_cost (hf : Good G) (lt : x < y) :
    (gaps G x y).card ≤
      ∑ u ∈ (y-x).natAbs.divisors, if u ∈ orders G x y then 0 else missing u := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  refine le_trans (count_cover (B := g.divisors) (fun u => PairRay.holes G x y (g/u)) ?_) ?_
  · intro S hs
    obtain ⟨hS,r,hr⟩ := mem_filter.mp hs
    refine ⟨g/r,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hr.dv,hg⟩,
      mem_filter.mpr ⟨hS,?_⟩⟩
    rw [Nat.div_div_self hr.dv hg]
    exact hr
  apply sum_le_sum
  intro u hu
  split
  · rename_i rep
    obtain ⟨_,_,T,ht,hj⟩ := mem_filter.mp rep
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hs⟩
    exact forbidden hf lt (mem_filter.mp hs).1 ht (mem_filter.mp hs).2 hj
  have h := holes_bound hf lt (g/u)
  rw [show (y-x).natAbs = g from rfl,Nat.div_div_self (Nat.dvd_of_mem_divisors hu) hg] at h
  exact h

def room (x y : ℤ) (b : Bool) := if b then (159-y).toNat else (x-1).toNat
def shots (g a u : ℕ) := u.primeFactors.filter (fun p => g/(u/p) ≤ a)
def sides (g r : ℕ) : ℕ := if 2*r+g ≤ 158 then 2 else if r+g ≤ 158 then 1 else 0
def available (g u : ℕ) := ∑ p ∈ u.primeFactors, sides g (g/(u/p))
def weight (g u : ℕ) := max (6*missing u) (5*available g u - 3*u.totient)
def budget (g : ℕ) := ∑ u ∈ g.divisors, weight g u

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem small_primes : ∀ r ∈ range 159, r.primeFactors.card ≤ 3 := by decide +kernel
theorem low : ∀ g ∈ range 80, budget g ≤ 60 := by decide +kernel
theorem high : ∀ i ∈ range 79, budget (80+i) ≤ 60 := by decide +kernel

end

theorem verified (hg : g ≤ 158) : budget g ≤ 60 := by
  by_cases sm : g < 80
  · exact low g (mem_range.mpr sm)
  have := high (g-80) (mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le (by omega : 80 ≤ g)] at this

/-- The point just beyond the two anchors can be used by at most
three exterior certificates, one per prime factor of the step. -/
theorem multiplicity (hf : Good G) (lt : x < y) (hb : OffBoard G W x y)
    (hw : W ⊆ board 159) (hx : x ∈ board 159) (hy : y ∈ board 159) (b : Bool) :
    (outsiders G x y b).card ≤ (side W x y b).card * 3 := by
  let step := fun z : ℤ => if b then (z-y).natAbs else (x-z).natAbs
  refine count_cover_le (fun z => exts G x y (step z) b) ?_ 3 ?_
  · intro S hs
    obtain ⟨hS,r,p,h⟩ := mem_filter.mp hs
    have he : step (mark x y r b) = r := by
      cases b <;> simp [step,mark]
    exact ⟨_,h.mark_mem lt hS hb,mem_filter.mpr ⟨hS,p,he.symm ▸ h⟩⟩
  intro z hz
  have := mem_board.mp (hw (mem_filter.mp hz).1)
  have := mem_board.mp hx
  have := mem_board.mp hy
  have hs : step z < 159 := by unfold step; split <;> omega
  exact (exts_bound hf lt (step z) b).trans (small_primes _ (mem_range.mpr hs))

theorem outer_cost (hf : Good G) (lt : x < y) (hb : OffBoard G W x y)
    (hw : W ⊆ board 159) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ orders G x y,
      (shots (y-x).natAbs (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  rw [← card_sigma (s := orders G x y) (σ := fun _ => ℕ) (t := shots g (room x y b))]
  apply count_cert (fun S a => Outer S x y (g/(a.1/a.2)) a.2 b)
  · intro S hs
    obtain ⟨hS,r,p,h⟩ := mem_filter.mp hs
    have hm := mem_board.mp (hw (mem_filter.mp (h.mark_mem lt hS hb)).1)
    have fit : r ≤ room x y b := by
      cases b <;> simp [mark,room] at hm ⊢ <;> omega
    have hp := Nat.prime_of_mem_primeFactors h.prime
    have hr : 0 < g/r := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h.dv) (by omega)
    have he : g/((g/r*p)/p) = r := by
      rw [Nat.mul_div_cancel _ hp.pos,Nat.div_div_self h.dv hg]
    have hd := (mem_filter.mp (h.index hS lt)).2
    have hprime : p ∈ (g/r*p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,(Nat.mul_pos hr hp.pos).ne'⟩
    refine ⟨⟨g/r*p,p⟩,mem_sigma.mpr ⟨hd,mem_filter.mpr ⟨hprime,?_⟩⟩,?_⟩
    · change g/((g/r*p)/p) ≤ room x y b
      rwa [he]
    change Outer S x y (g/((g/r*p)/p)) p b
    rwa [he]
  intro S hs T ht a _ h1 h2
  exact Outer.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 lt h1 h2

theorem shot_bound (lt : x < y) (hx : x ∈ board 159) (hy : y ∈ board 159) (u : ℕ) :
    (shots (y-x).natAbs (room x y false) u).card +
      (shots (y-x).natAbs (room x y true) u).card ≤ available (y-x).natAbs u := by
  let g := (y-x).natAbs
  have := mem_board.mp hx
  have := mem_board.mp hy
  have one (p : ℕ) (_ : p ∈ u.primeFactors) :
      (if g/(u/p) ≤ room x y false then 1 else 0) +
       (if g/(u/p) ≤ room x y true then 1 else 0) ≤ sides g (g/(u/p)) := by
    change (if g/(u/p) ≤ (x-1).toNat then 1 else 0) +
       (if g/(u/p) ≤ (159-y).toNat then 1 else 0) ≤ sides g (g/(u/p))
    unfold sides g
    split_ifs <;> omega
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,shots,available] using sum_le_sum one

theorem combine (D : Finset ℕ) (sub : D ⊆ g.divisors) :
    6*(∑ u ∈ g.divisors, if u ∈ D then 0 else missing u) +
      5*(∑ u ∈ D, available g u) ≤ budget g + 3*(∑ u ∈ D, u.totient) := by
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      6*(if u ∈ D then 0 else missing u) + (if u ∈ D then 5*available g u else 0) ≤
        weight g u + (if u ∈ D then 3*u.totient else 0) := by
    unfold weight
    split <;> omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := weight g),
    ← sum_filter,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    ← mul_sum,← mul_sum,← mul_sum] at h
  exact h

theorem accounts (hf : Good G) (lt : x < y) (hb : OffBoard G W x y)
    (hw : W ⊆ board 159) (hx : x ∈ board 159) (hy : y ∈ board 159) :
    6*(gaps G x y).card + 5*((outsiders G x y false).card + (outsiders G x y true).card) ≤
      60 + 3*(∑ u ∈ orders G x y, u.totient) := by
  have hg := verified (show (y-x).natAbs ≤ 158 by
    have := mem_board.mp hx
    have := mem_board.mp hy
    omega)
  have h := combine (g := (y-x).natAbs) (orders G x y) (filter_subset ..)
  have two := Nat.add_le_add (outer_cost hf lt hb hw false) (outer_cost hf lt hb hw true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => shot_bound lt hx hy u)
  have m := gaps_cost hf lt
  omega

theorem shared_cost (data : ClassData G x y k) (lt : x < y)
    (inside : Inside 159 G) (sh : Shared G) (ne : G.Nonempty) :
    2*G.card ≤ (occupied G).card + 18 := by
  have cover : G.card ≤ (gaps G x y).card +
      (outsiders G x y false ∪ outsiders G x y true).card := by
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
  let W := ((occupied G).erase x).erase y
  have hb : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hw : W ⊆ board 159 := by
    intro z hz
    obtain ⟨T,ht,hz'⟩ := mem_biUnion.mp (mem_erase.mp (mem_erase.mp hz).2).2
    exact inside ht hz'
  have hi : (∑ u ∈ orders G x y, u.totient) ≤ (interior W x y).card :=
    interior_count lt hb
  have regions := count_regions W lt
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have hsize : W.card + 2 = (occupied G).card := by
    have h1 := row_sub hs (data.left hs)
    have h2 : y ∈ (occupied G).erase x := mem_erase.mpr ⟨data.ne.symm,row_sub hs (data.right hs)⟩
    have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,h2⟩)
    unfold W
    rw [card_erase_of_mem h2,card_erase_of_mem h1]
    rw [card_erase_of_mem h1] at hn
    omega
  have score := accounts data.good lt hb hw hx hy
  have left := multiplicity data.good lt hb hw hx hy false
  have right := multiplicity data.good lt hb hw hx hy true
  have union := card_union_le (outsiders G x y false) (outsiders G x y true)
  omega

theorem check (size : j ≤ k) (volume : 15+2*j ≤ k+(k+1)/3) :
    CoreCheck 159 k (k-j) := by
  intro H a b lt inside data sh three _ occupied_bound _ _
  have cost := shared_cost data lt inside sh (card_pos.mp (by omega))
  omega

def saving (k : ℕ) := max 4 (1+(k+(k+1)/3+1-18)/2)

theorem cap (w : Witness F n c B) (hn : 5 ≤ B.card) (hu : n ≤ 159) :
    Price ((board n).erase c) (avoidRows F c) (n-saving B.card) := by
  by_cases small : saving B.card = 4
  · rw [small]
    exact CoreDivisors.price_lt w hn
  have ht := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at ht
  have size : saving B.card ≤ B.card := by unfold saving; omega
  have vol : 15+2*saving B.card ≤ B.card+(B.card+1)/3 := by
    unfold saving at small ⊢
    omega
  have proof := price_of_check w le_rfl hu (check size vol)
  rwa [show n-B.card+(B.card-saving B.card) = n-saving B.card by omega] at proof

end
end Conjectures.Erdos272.Middle.ADSharp
