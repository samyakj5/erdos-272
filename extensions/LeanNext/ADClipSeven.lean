module

public import LeanNext.ADClipSix

/-! With one more unit of permissible discrepancy, at most one
occupied point lies beyond the first anchor gap on either side.
Sharedness bounds its distance by one additional gap. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipSeven
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87 ADClipSix
open ADClipSlack (slack controlled)
open ADClipPrime (descend discount earlier)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p z : ℕ} {c x y : ℤ} {b : Bool}

theorem locate_two (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (bad : (occupied G).card ≤ G.card + j + 3) (mix : 6 ∈ orders G x y ∨ 10 ∈ orders G x y) :
    (∑ u ∈ orders G x y, slack u) ≤ j ∧
    ((occupied G).card ≤ G.card + 4 → ∀ z ∈ occupied G, x-(y-x) ≤ z ∧ z ≤ y+(y-x)) ∧
    ((occupied G).card ≤ G.card + 5 → ∀ z ∈ occupied G, x-2*(y-x) ≤ z ∧ z ≤ y+2*(y-x)) := by
  have dis : (ADSharp.gaps G x y).card + 1 ≤ ∑ a ∈ orders G x y, (charges a).card := by
    rcases mix with six|ten
    · have three := descend lt six (v := 3) (by decide) (by decide)
      exact discount data.good lt three
        (earlier (p := 2) (by decide) (by decide) (by decide)) (fun h => h.2 six)
    have five := descend lt ten (v := 5) (by decide) (by decide)
    exact discount data.good lt five
      (earlier (p := 2) (by decide) (by decide) (by decide)) (fun h => h.2 ten)
  obtain ⟨u,hu,one⟩ : ∃ u ∈ orders G x y, slack u = 1 := by
    rcases mix with six|ten
    · exact ⟨6,six,by decide +kernel⟩
    exact ⟨10,ten,by decide +kernel⟩
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ a ∈ orders G x y, a.totient ≤ (interior (ADClipSix.close W x y) x y).card := by
    refine (interior_count lt hw).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz',hl,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz',by omega⟩,hl,hr⟩
  have hl := side_bound_near data.good lt hw false
  have hr := side_bound_near data.good lt hw true
  have ht := count_regions (ADClipSix.close W x y) lt
  have hc := ADHeight.cover data lt sh
  obtain ⟨_,_,S,hs,_⟩ := mem_filter.mp hu
  have hx := row_sub hs (data.left hs)
  have hy : y ∈ (occupied G).erase x := mem_erase.mpr ⟨lt.ne.symm,row_sub hs (data.right hs)⟩
  have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,hy⟩)
  have hwc : W.card + 2 = (occupied G).card := by
    unfold W
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hn
    omega
  have creditCap := controlled (G := G) lt
  unfold debit credit at creditCap
  rw [sum_add_distrib,← mul_sum] at creditCap
  have pos : 1 ≤ ∑ u ∈ orders G x y, slack u := by
    have step : slack u ≤ ∑ u ∈ orders G x y, slack u :=
      single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) hu
    omega
  have sub : ADClipSix.close W x y ⊆ W := filter_subset ..
  have size := card_le_card sub
  refine ⟨by omega,?_,?_⟩
  · intro bound z hz
    have eq : ADClipSix.close W x y = W := eq_of_subset_of_card_le sub (by omega)
    by_cases zx : z = x
    · omega
    by_cases zy : z = y
    · omega
    have hwz : z ∈ W := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩
    have hc' : z ∈ ADClipSix.close W x y := by rwa [eq]
    exact (mem_filter.mp hc').2
  intro bound
  have thin : (W \ ADClipSix.close W x y).card ≤ 1 := by
    rw [card_sdiff_of_subset sub]
    omega
  have far (z : ℤ) (hz : z ∈ occupied G) (outside : z < x-(y-x) ∨ y+(y-x) < z) :
      z ∈ W \ ADClipSix.close W x y := by
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hz⟩⟩,?_⟩
    intro he
    have := (mem_filter.mp he).2
    omega
  intro z hz
  obtain ⟨U,hu,huz⟩ := mem_biUnion.mp hz
  obtain ⟨T,hT,ut,hzT⟩ := sh U hu z huz
  obtain ⟨d,line⟩ := data.good hu hT ut
  have hz' : z ∈ U ∩ T := mem_inter.mpr ⟨huz,hzT⟩
  have hx' : x ∈ U ∩ T := mem_inter.mpr ⟨data.left hu,data.left hT⟩
  have hy' : y ∈ U ∩ T := mem_inter.mpr ⟨data.right hu,data.right hT⟩
  have step := line.sep hx' hy' lt
  have hp := line.pos
  constructor
  · by_contra! violation
    have nxt := line.next hz' hx' (by omega)
    have same := card_le_one.mp thin z (far z (row_sub hu huz) (by omega))
      _ (far _ (row_sub hu (mem_inter.mp nxt).1) (by omega))
    omega
  · by_contra! violation
    have prev := line.prev hy' hz' (by omega)
    have same := card_le_one.mp thin z (far z (row_sub hu huz) (by omega))
      _ (far _ (row_sub hu (mem_inter.mp prev).1) (by omega))
    omega

theorem no_two_double (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (near : ∀ z ∈ occupied G, x-2*(y-x) ≤ z ∧ z ≤ y+2*(y-x))
    (ht : (occupied G).card + 7 ≤ 2*k)
    (hs : S ∈ G) (h : Outer S x y r p b) :
    (y-x).natAbs/r*p ≠ 2 := by
  intro eq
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
  have size : 6 ≤ (S ∩ T).card-1 := by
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

def priceTag (mask : Bool) (g t q z u : ℕ) :=
  max (ADSharp.missing u) ((if allow mask u then value g t q u else 0) - z * slack u)

def CheckTag (mask : Bool) (t q z m : ℕ) :=
  ∀ g ∈ range 87, (∑ u ∈ g.divisors, priceTag mask g t q z u) ≤ m

instance (mask : Bool) (t q z m : ℕ) : Decidable (CheckTag mask t q z m) := by
  unfold CheckTag
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem seed : ADClipLow.PassCost 0 87 3 9 := by decide +kernel
private theorem rough : ADClipLow.PassCost 3 8 1 12 := by decide +kernel
private theorem rough' : ADClipLow.PassCost 3 10 1 13 := by decide +kernel
private theorem middle : ADClipLow.PassCost 4 9 1 10 := by decide +kernel
private theorem small : ADClipLow.PassCost 8 5 1 7 := by decide +kernel
private theorem excluded : CheckTag false 0 87 1 10 := by decide +kernel
private theorem excluded' : CheckTag false 5 6 0 10 := by decide +kernel
private theorem near : PassFee true 6 5 8 := by decide +kernel

end

theorem combine_price (mask : Bool) (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q z : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D.filter (fun u => allow mask u), value g t q u) ≤
    (∑ u ∈ g.divisors, priceTag mask g t q z u) + z*(∑ u ∈ D, slack u) := by
  let v (u : ℕ) := if allow mask u then value g t q u else 0
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then v u else 0) ≤
        priceTag mask g t q z u + (if u ∈ D then z*slack u else 0) := by
    unfold priceTag
    change _ ≤ max (ADSharp.missing u) (v u - z * slack u) + _
    by_cases h : u ∈ D
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
      omega
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    omega
  have patch (f : ℕ → ℕ) :
      (∑ u ∈ g.divisors, if u ∈ D then f u else 0) = ∑ u ∈ D, f u := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := priceTag mask g t q z),
    patch v,patch (fun u => z*slack u),← mul_sum] at h
  rw [sum_filter]
  exact h

theorem narrow (mask : Bool) (data : ClassData G x y k) (lt : x < y)
    (inside : Inside 87 G) (sh : Shared G) (ne : G.Nonempty)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → allow mask ((y-x).natAbs/r*p))
    (pass : CheckTag mask t q z m)
    (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + z*(∑ u ∈ orders G x y, slack u) := by
  have cap := pass _ (ADClipLow.gap_mem data lt inside ne)
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (selected mask data lt inside sh ban ht hq false)
    (selected mask data lt inside sh ban ht hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_price (g := (y-x).natAbs) mask (orders G x y) (filter_subset ..) t q z
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans h)
  omega


theorem check (k j : ℕ) (pair : k = 12 ∧ j = 7 ∨ k = 14 ∧ j = 8) :
    CoreCheck 87 k (k-j) := by
  intro H a b lt inside data sh three_rows _ volume _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ k+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have balance := controlled (G := H) lt
  by_contra! bad
  by_cases six : 6 ∈ orders H a b
  · obtain ⟨bound,_,zone⟩ := locate_two data lt sh (j := j-5) (by omega) (.inl six)
    have start := ADClipLow.short_bound data lt inside sh ne seed (.inr rfl) size
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have cap := ADClipLow.short_bound data lt inside sh ne rough (.inl (by omega)) (by omega)
      have low := ADClipLow.short_bound data lt inside sh ne middle (.inl (by omega)) (by omega)
      have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → allow true ((b-a).natAbs/r*p) := by
        intro S hs r p d out
        exact decide_eq_true (no_two_double data lt sh (zone (by omega)) (by omega) hs out)
      have last := ADClipSix.clipped true data lt inside sh ne ban near (by omega) (by omega)
      omega
    have cap := ADClipLow.short_bound data lt inside sh ne rough' (.inl (by omega)) (by omega)
    have low := ADClipLow.short_bound data lt inside sh ne middle (.inl (by omega)) (by omega)
    have last := ADClipLow.short_bound data lt inside sh ne small (.inl (by omega)) (by omega)
    omega
  have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → allow false ((b-a).natAbs/r*p) := by
    intro S hs r p d out
    apply decide_eq_true
    intro dvd
    exact six (descend lt (mem_filter.mp (out.index hs lt)).2 dvd (by decide))
  have first := narrow false data lt inside sh ne ban excluded (.inr rfl) size
  have last := narrow false data lt inside sh ne ban excluded' (.inl (by omega)) (by omega)
  omega

theorem seven (w : Witness F n c B) (hn : 12 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-7) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 12 7 (.inl ⟨rfl,rfl⟩))
  rwa [show n-12+(12-7) = n-7 by omega] at p

theorem eight (w : Witness F n c B) (hn : 14 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-8) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu (check 14 8 (.inr ⟨rfl,rfl⟩))
  rwa [show n-14+(14-8) = n-8 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipSeven

