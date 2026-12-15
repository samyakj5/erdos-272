module

public import LeanNext.ADClipSeven

/-! At height ten either all small rebates except two and three
are absent or the exterior lies within one anchor gap. For a missing
even order u the order u/2 would have to be present. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipTen
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipSlack (slack give controlled)
open ADClipPrime (descend)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m cut r p : ℕ} {c x y : ℤ} {b : Bool}

/-- No order six or ten. A second extension level spends the
entire available discrepancy. At a single level all orders are prime. -/
theorem no_slack (lt : x < y) (tight : credit G x y ≤ debit G x y + 2)
    (six : 6 ∉ orders G x y) (ten : 10 ∉ orders G x y) :
    (∑ u ∈ orders G x y, slack u) = 0 := by
  let g := (y-x).natAbs
  let D := orders G x y
  have h6 : 6 ∉ D := six
  have h10 : 10 ∉ D := ten
  have h12 : 12 ∉ D := fun h => six (descend lt h (by decide) (by decide))
  by_cases big : 2 ≤ (levels D g).card
  · have each (u : ℕ) (hu : u ∈ D) :
        ((charges u).card + 2*u.primeFactors.card) + slack u ≤ u.totient + give u := by
      have h := charge_le_totient (order_lt hu)
      have hc := charges_le (order_lt hu)
      unfold slack give
      omega
    have bill := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib (f := Nat.totient) (g := give)] at bill
    have small : (∑ u ∈ D, give u) ≤ 2 := by
      simp only [give,rebate,sum_add_distrib,sum_ite_eq']
      simp [h6,h10,h12]
      split_ifs <;> omega
    change 2 * (levels D g).card + (∑ u ∈ D, u.totient) ≤
      (∑ u ∈ D, ((charges u).card + 2*u.primeFactors.card)) + 2 at tight
    change (∑ u ∈ D, slack u) = 0
    omega
  apply sum_eq_zero
  intro u hu
  have prime : u.Prime := by
    obtain ⟨a,pa,dvd⟩ := Nat.exists_prime_and_dvd (order_lt hu).ne'
    have hd (v : ℕ) (hv : v ∈ D) : v ∣ g := order_dvd hv
    have hg : g ≠ 0 := by unfold g; omega
    have mem : a ∈ D := descend lt hu dvd pa.one_lt
    have h1 : 1 ∈ levels D g := level_present hd hg pa (by simpa only [one_mul] using mem)
    have mul : u/a*a = u := Nat.div_mul_cancel dvd
    have hm : u/a*a ∈ D := by rw [mul]; exact hu
    have hv := level_present hd hg pa hm
    have eq := card_le_one.mp (show (levels D g).card ≤ 1 by omega) _ hv _ h1
    rw [eq,one_mul] at mul
    exact mul ▸ pa
  have ne6 : u ≠ 6 := fun e => six (e ▸ hu)
  have ne10 : u ≠ 10 := fun e => ten (e ▸ hu)
  have ne12 : u ≠ 12 := fun e => h12 (e ▸ hu)
  unfold slack give rebate
  rw [Nat.totient_prime prime,prime.minFac_eq,prime.primeFactors,card_singleton]
  split_ifs <;> omega

def missed (u : ℕ) := if 2 ∣ u ∧ 2 < u ∧ 1 < slack (u/2) then 0 else ADSharp.missing u

/-- Every even missing order greater than two forces its half to be
represented, with at most one unit of discrepancy. -/
theorem gap_cost (hf : Good G) (lt : x < y)
    (budget : (∑ u ∈ orders G x y, slack u) ≤ 1) :
    (ADSharp.gaps G x y).card ≤
      ∑ u ∈ (y-x).natAbs.divisors, if u ∈ orders G x y then 0 else missed u := by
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
    exact ADSharp.forbidden hf lt (mem_filter.mp hs).1 ht (mem_filter.mp hs).2 hj
  have dvd := Nat.dvd_of_mem_divisors hu
  unfold missed
  split
  · rename_i bad
    obtain ⟨two,gt,big⟩ := bad
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨S,hs⟩
    obtain ⟨hs,hr⟩ := mem_filter.mp hs
    have hp : 2 ∈ (g/(g/u)).primeFactors := by
      rw [Nat.div_div_self dvd hg]
      exact Nat.mem_primeFactors.mpr ⟨by decide,two,by omega⟩
    have hd : g/u*2 ∣ g := Nat.mul_dvd_of_dvd_div hr.dv (Nat.dvd_of_mem_primeFactors hp)
    have eq : g/(g/u*2) = u/2 := by rw [← Nat.div_div_eq_div_mul,Nat.div_div_self dvd hg]
    have h : u/2 ∈ orders G x y := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd two).trans dvd,hg⟩,
        by omega,S,hs,?_⟩
      change joins S x y (g/(u/2))
      rw [← eq,Nat.div_div_self hd hg]
      exact hr.present 2 hp
    have small : slack (u/2) ≤ ∑ v ∈ orders G x y, slack v :=
      single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) h
    omega
  have h := holes_bound hf lt (g/u)
  rw [show (y-x).natAbs = g from rfl,Nat.div_div_self dvd hg] at h
  exact h

theorem large_order (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (near : ∀ z ∈ occupied G, x-(y-x) ≤ z ∧ z ≤ y+(y-x))
    (ht : (occupied G).card + 5 ≤ 2*k)
    (hs : S ∈ G) (h : Outer S x y r p b) :
    4 ≤ (y-x).natAbs/r*p := by
  by_contra! eq
  have hp := (Nat.prime_of_mem_primeFactors h.prime).two_le
  have hdiv : (y-x).natAbs / r = 1 := by
    have := Nat.mul_le_mul_left ((y-x).natAbs / r) hp
    have hpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h.dv)
      (by omega : 0 < (y-x).natAbs)
    omega
  have hr := Nat.div_mul_cancel h.dv
  rw [hdiv,one_mul] at hr
  obtain ⟨z,_,⟨P,hP,_,_,_,hz⟩,least⟩ := h.ext_pt
  obtain ⟨T,hT,st,hzT⟩ := sh S hs z (hP hz)
  obtain ⟨e,line⟩ := data.good hs hT st
  have step := least e ⟨S ∩ T,inter_subset_left,line,mem_inter.mpr ⟨data.left hs,data.left hT⟩,
    mem_inter.mpr ⟨data.right hs,data.right hT⟩,mem_inter.mpr ⟨hP hz,hzT⟩⟩
  have size : 4 ≤ (S ∩ T).card-1 := by
    have := data.size S hs
    have := data.size T hT
    have := card_le_card (union_subset (row_sub hs) (row_sub hT))
    have := card_union_add_card_inter S T
    omega
  have lo' := near _ (row_sub hs (mem_inter.mp (lo_mem line.ne)).1)
  have hi' := near _ (row_sub hs (mem_inter.mp (hi_mem line.ne)).1)
  have width : ((((S ∩ T).card-1)*e : ℕ) : ℤ) = hi (S ∩ T) - lo (S ∩ T) := by
    rw [line.width,Nat.cast_mul,Nat.cast_sub (card_pos.mpr line.ne),Nat.cast_one]
  have := Nat.mul_le_mul size step
  omega

theorem selected (cut : ℕ) (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → cut ≤ (y-x).natAbs/r*p) (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ (orders G x y).filter (fun u => cut ≤ u),
      (slots (y-x).natAbs t q (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have onBoard : OffBoard G (board 87) x y :=
    fun _ hs _ hx _ _ => inside hs hx
  rw [← card_sigma (s := (orders G x y).filter (fun u => cut ≤ u)) (σ := fun _ => ℕ) (t := slots g t q (room x y b))]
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
    refine ⟨⟨g/r*p,p⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hd,ban S hS r p b h⟩,mem_filter.mpr ⟨hprime,ok.1,?_⟩⟩,?_⟩
    · change t*(g/((g/r*p)/p)) ≤ 86 ∧ g/((g/r*p)/p) ≤ room x y b
      rw [he]
      exact ⟨ok.2,fit⟩
    change Outer S x y (g/((g/r*p)/p)) p b
    rwa [he]
  intro S hs T hT a _ h1 h2
  exact Outer.unique data.good (mem_filter.mp hs).1 (mem_filter.mp hT).1 lt h1 h2


def fee (cut : ℕ) (g t q u : ℕ) :=
  max (missed u) ((if cut ≤ u then value g t q u else 0) - 2*slack u)

def PassFee (cut : ℕ) (t q m : ℕ) :=
  ∀ g ∈ range 87, (∑ u ∈ g.divisors, fee cut g t q u) ≤ m

instance (cut : ℕ) (t q m : ℕ) : Decidable (PassFee cut t q m) := by
  unfold PassFee
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem seed : ADClipLow.PassCost 0 87 3 9 := by decide +kernel
private theorem mixed : PassFee 0 3 6 9 := by decide +kernel
private theorem wide : PassFee 4 4 5 7 := by decide +kernel
private theorem short : PassFee 4 6 3 6 := by decide +kernel
private theorem plain : ADClipSeven.CheckTag false 0 87 1 10 := by decide +kernel
private theorem finalCap : ADClipSix.PassFee false 5 5 8 := by decide +kernel

end

theorem combine_cost (cut : ℕ) (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else missed u) +
      (∑ u ∈ D.filter (fun u => cut ≤ u), value g t q u) ≤
    (∑ u ∈ g.divisors, fee cut g t q u) + 2*(∑ u ∈ D, slack u) := by
  let v (u : ℕ) := if cut ≤ u then value g t q u else 0
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else missed u) + (if u ∈ D then v u else 0) ≤
        fee cut g t q u + (if u ∈ D then 2*slack u else 0) := by
    unfold fee
    change _ ≤ max (missed u) (v u - 2*slack u) + _
    by_cases h : u ∈ D
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
      omega
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    omega
  have patch (f : ℕ → ℕ) :
      (∑ u ∈ g.divisors, if u ∈ D then f u else 0) = ∑ u ∈ D, f u := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := fee cut g t q),
    patch v,patch (fun u => 2*slack u),← mul_sum] at h
  rw [sum_filter]
  exact h

theorem clipped (cut : ℕ) (data : ClassData G x y k) (lt : x < y)
    (budget : (∑ u ∈ orders G x y, slack u) ≤ 1) (inside : Inside 87 G) (sh : Shared G) (ne : G.Nonempty)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → cut ≤ (y-x).natAbs/r*p)
    (pass : PassFee cut t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + 2*(∑ u ∈ orders G x y, slack u) := by
  have cap := pass _ (ADClipLow.gap_mem data lt inside ne)
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (selected cut data lt inside sh ban (.inl ht) hq false)
    (selected cut data lt inside sh ban (.inl ht) hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) cut (orders G x y) (filter_subset ..) t q
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (gap_cost data.good lt budget) e).trans h)
  omega


theorem check : CoreCheck 87 10 4 := by
  intro H a b lt inside data sh three_rows _ volume _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ 10+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  by_contra! bad
  by_cases mix : 6 ∈ orders H a b ∨ 10 ∈ orders H a b
  · obtain ⟨budget,zone,_⟩ := ADClipSeven.locate_two data lt sh (j := 1) (by omega) mix
    have init := ADClipLow.short_bound data lt inside sh ne seed (.inr rfl) size
    have one := clipped 0 data lt budget inside sh ne
      (fun _ _ _ _ _ _ => Nat.zero_le _) mixed (by omega) (by omega)
    have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → 4 ≤ (b-a).natAbs/r*p := by
      intro S hs r p d out
      exact large_order data lt sh (zone (by omega)) (by omega) hs out
    have two := clipped 4 data lt budget inside sh ne ban wide (by omega) (by omega)
    have three := clipped 4 data lt budget inside sh ne ban short (by omega) (by omega)
    omega
  have six : 6 ∉ orders H a b := fun h => mix (.inl h)
  have ten : 10 ∉ orders H a b := fun h => mix (.inr h)
  have zero := no_slack lt (G := H) (by omega) six ten
  have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → ADClipSix.allow false ((b-a).natAbs/r*p) := by
    intro S hs r p d out
    apply decide_eq_true
    intro dvd
    exact six (descend lt (mem_filter.mp (out.index hs lt)).2 dvd (by decide))
  have first := ADClipSeven.narrow false data lt inside sh ne ban plain (.inr rfl) size
  have last := ADClipSix.clipped false data lt inside sh ne ban finalCap (by omega) (by omega)
  omega

theorem six (w : Witness F n c B) (hn : 10 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-6) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu check
  rwa [show n-10+4 = n-6 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipTen

