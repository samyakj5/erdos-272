module

public import LeanNext.ADClipMix

/-! With six as a represented order, subtract its two units of
discrepancy before testing any other order or hole. Without six,
omit all multiples of six from the exterior count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipEleven
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipSlack (slack give controlled)
open ADClipPrime (descend)
open ADClipMix (bill paid distant high_order)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p cut z d : ℕ} {c x y : ℤ} {b : Bool}

def ok (d u : ℕ) := u = 6 ∨ bill u ≤ d
instance (d u : ℕ) : Decidable (ok d u) := by unfold ok; infer_instance

def missed (d u : ℕ) :=
  if u = 6 ∨ (2 ∣ u ∧ 2 < u ∧ ¬ok d (u/2)) then 0 else ADSharp.missing u

theorem support {D : Finset ℕ} (six : 6 ∈ D) (budget : (∑ u ∈ D, bill u) ≤ d+2) :
    ∀ u ∈ D, ok d u := by
  intro u hu
  by_cases eq : u = 6
  · exact Or.inl eq
  have step : bill u ≤ ∑ v ∈ D.erase 6, bill v :=
    single_le_sum (f := bill) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨eq,hu⟩)
  have h6 : bill 6 = 2 := by decide +kernel
  rw [← add_sum_erase _ _ six] at budget
  exact Or.inr (by omega)
theorem gap_cost (hf : Good G) (lt : x < y)
    (six : 6 ∈ orders G x y) (incl : ∀ u ∈ orders G x y, ok d u) :
    (ADSharp.gaps G x y).card ≤
      ∑ u ∈ (y-x).natAbs.divisors, if u ∈ orders G x y then 0 else missed d u := by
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
  rename_i notin
  have dvd := Nat.dvd_of_mem_divisors hu
  unfold missed
  split
  · rename_i bad
    rcases bad with eq|⟨two,gt,big⟩
    · exact (notin (eq.symm ▸ six)).elim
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
    exact big (incl _ h)
  have h := holes_bound hf lt (g/u)
  rw [show (y-x).natAbs = g from rfl,Nat.div_div_self dvd hg] at h
  exact h

theorem no_slack (lt : x < y) (tight : credit G x y ≤ debit G x y + 3)
    (six : 6 ∉ orders G x y) (ten : 10 ∉ orders G x y) :
    (∑ u ∈ orders G x y, slack u) ≤ 1 := by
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
      (∑ u ∈ D, ((charges u).card + 2*u.primeFactors.card)) + 3 at tight
    change (∑ u ∈ D, slack u) ≤ 1
    omega
  refine le_trans (b := 0) ?_ (by decide)
  apply Nat.le_zero.mpr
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

def fee (d cut : ℕ) (g t q z u : ℕ) :=
  max (missed d u) ((if cut ≤ u ∧ ok d u then value g t q u else 0) - z*bill u)

def PassFee (d cut : ℕ) (t q z m : ℕ) :=
  ∀ g ∈ range 87, 6 ∣ g → (∑ u ∈ g.divisors, fee d cut g t q z u) ≤ m

instance (d cut : ℕ) (t q z m : ℕ) : Decidable (PassFee d cut t q z m) := by
  unfold PassFee
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem start11 : PassFee 1 0 0 87 0 11 := by decide +kernel
private theorem last11 : PassFee 1 4 5 5 0 7 := by decide +kernel
private theorem start13 : PassFee 2 0 0 87 2 7 := by decide +kernel
private theorem lower13 : PassFee 2 0 4 8 1 9 := by decide +kernel
private theorem last13 : PassFee 2 4 6 6 0 10 := by decide +kernel
private theorem plain : ADClipSeven.CheckTag false 0 87 1 10 := by decide +kernel
private theorem with10 : ADClipSeven.CheckTag false 4 6 0 11 := by decide +kernel
private theorem middle : ADClipSeven.CheckTag false 5 5 0 10 := by decide +kernel
private theorem stop11 : ADClipSeven.CheckTag false 6 4 0 8 := by decide +kernel
private theorem end13 : ADClipSeven.CheckTag false 6 5 0 9 := by decide +kernel
private theorem stop13 : ADClipSeven.CheckTag false 5 7 1 8 := by decide +kernel

end

theorem combine_cost (d cut : ℕ) (D : Finset ℕ) (sub : D ⊆ g.divisors) (incl : ∀ u ∈ D, ok d u) (t q z : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else missed d u) +
      (∑ u ∈ D.filter (fun u => cut ≤ u), value g t q u) ≤
    (∑ u ∈ g.divisors, fee d cut g t q z u) + z*(∑ u ∈ D, bill u) := by
  let v (u : ℕ) := if cut ≤ u then value g t q u else 0
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else missed d u) + (if u ∈ D then v u else 0) ≤
        fee d cut g t q z u + (if u ∈ D then z*bill u else 0) := by
    unfold fee
    by_cases h : u ∈ D
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
      simp only [incl _ h,and_true]
      unfold v
      omega
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    omega
  have patch (f : ℕ → ℕ) :
      (∑ u ∈ g.divisors, if u ∈ D then f u else 0) = ∑ u ∈ D, f u := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := fee d cut g t q z),
    patch v,patch (fun u => z*bill u),← mul_sum] at h
  rw [sum_filter]
  exact h

theorem clipped (d cut : ℕ) (data : ClassData G x y k) (lt : x < y)
    (six : 6 ∈ orders G x y) (budget : (∑ u ∈ orders G x y, bill u) ≤ d+2) (inside : Inside 87 G) (sh : Shared G) (ne : G.Nonempty)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → cut ≤ (y-x).natAbs/r*p)
    (pass : PassFee d cut t q z m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t=0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + z*(∑ u ∈ orders G x y, bill u) := by
  have cap := pass _ (ADClipLow.gap_mem data lt inside ne) (order_dvd six)
  have incl := support six budget
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (ADClipTen.selected cut data lt inside sh ban ht hq false)
    (ADClipTen.selected cut data lt inside sh ban ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) d cut (orders G x y) (filter_subset ..) incl t q z
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (gap_cost data.good lt six incl) e).trans h)
  omega


theorem check (k j : ℕ) (pair : k = 11 ∧ j = 7 ∨ k = 13 ∧ j = 8) : CoreCheck 87 k (k-j) := by
  intro H a b lt inside data sh three_rows _ _ _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have volume := ADVolume.volume data sh ne
  have balance := paid data lt sh ne
  by_contra! bad
  by_cases six : 6 ∈ orders H a b
  · have two : 2 ≤ ∑ u ∈ orders H a b, bill u := by
      have h6 : bill 6 = 2 := by decide +kernel
      have h := single_le_sum (f := bill) (fun _ _ => Nat.zero_le _) six
      omega
    have noBan : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → 0 ≤ (b-a).natAbs/r*p :=
      fun _ _ _ _ _ _ => Nat.zero_le _
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have cap := clipped 1 0 data lt six (by omega) inside sh ne noBan start11 (.inr rfl) size
      have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → 4 ≤ (b-a).natAbs/r*p := by
        intro S hs r p d out
        exact high_order data lt sh (by omega) hs out
      have last := clipped 1 4 data lt six (by omega) inside sh ne ban last11
        (.inl (by omega)) (by omega)
      omega
    have cap := clipped 2 0 data lt six (by omega) inside sh ne noBan start13 (.inr rfl) size
    have low := clipped 2 0 data lt six (by omega) inside sh ne noBan lower13
      (.inl (by omega)) (by omega)
    have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → 4 ≤ (b-a).natAbs/r*p := by
      intro S hs r p d out
      exact high_order data lt sh (by omega) hs out
    have last := clipped 2 4 data lt six (by omega) inside sh ne ban last13
      (.inl (by omega)) (by omega)
    omega
  have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → ADClipSix.allow false ((b-a).natAbs/r*p) := by
    intro S hs r p d out
    apply decide_eq_true
    intro dvd
    exact six (descend lt (mem_filter.mp (out.index hs lt)).2 dvd (by decide))
  have start := ADClipSeven.narrow false data lt inside sh ne ban plain (.inr rfl) size
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have budget : (∑ u ∈ orders H a b, slack u) ≤ 2 := by
      by_cases ten : 10 ∈ orders H a b
      · exact (ADClipSeven.locate_two data lt sh (j := 2) (by omega) (.inr ten)).1
      have h := no_slack lt (G := H) (by omega) six ten
      omega
    have cap := ADClipSeven.narrow false data lt inside sh ne ban with10 (.inl (by omega)) (by omega)
    have low := ADClipSeven.narrow false data lt inside sh ne ban middle (.inl (by omega)) (by omega)
    have last := ADClipSeven.narrow false data lt inside sh ne ban stop11 (.inl (by omega)) (by omega)
    omega
  have h := controlled (G := H) lt
  have cap := ADClipSeven.narrow false data lt inside sh ne ban stop13 (.inl (by omega)) (by omega)
  have last := ADClipSeven.narrow false data lt inside sh ne ban end13 (.inl (by omega)) (by omega)
  omega

theorem seven (w : Witness F n c B) (hn : 11 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-7) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 11 7 (.inl ⟨rfl,rfl⟩))
  rwa [show n-11+(11-7) = n-7 by omega] at p

theorem eight (w : Witness F n c B) (hn : 13 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-8) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 13 8 (.inr ⟨rfl,rfl⟩))
  rwa [show n-13+(13-8) = n-8 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipEleven

