module

public import LeanNext.ADClipLow
public import LeanNext.ADClipPrime

/-! For a class with six as a represented order the index at
three with prime two cannot be spent on a hole. At deficit four
this leaves no spare exterior position beyond one anchor gap. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipSix
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipSlack (slack controlled)
open ADClipPrime (descend discount earlier)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p : ℕ} {c x y : ℤ} {b : Bool}

def close (B : Block) (x y : ℤ) := B.filter fun z => x-(y-x) ≤ z ∧ z ≤ y+(y-x)

/-- Each active extension uses a mark at distance at most y−x. -/
theorem side_bound_near (hf : Good F) (hxy : x < y) (hb : OffBoard F B x y) (b : Bool) :
    (outsiders F x y b).card + (levels (orders F x y) (y-x).natAbs).card ≤
      (∑ u ∈ orders F x y, u.primeFactors.card) + (side (close B x y) x y b).card := by
  let D := orders F x y
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  let H := levels D g
  let C := fun h => exts F x y (g/h) b
  let A := H.filter fun h => (C h).Nonempty
  have hc : (outsiders F x y b).card ≤ ∑ h ∈ H, (C h).card := by
    apply count_cover C
    intro S hs
    obtain ⟨hS,r,p,ha⟩ := mem_filter.mp hs
    have hh : g/r ∈ H := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd ha.dv,hg⟩,⟨p,ha.index hS hxy⟩⟩
    refine ⟨g/r,hh,mem_filter.mpr ⟨hS,p,?_⟩⟩
    rw [Nat.div_div_self ha.dv hg]
    exact ha
  have ha : A.card ≤ (side (close B x y) x y b).card := by
    apply count_inj (fun h => mark x y (g/h) b)
    · intro h hh
      obtain ⟨_,S,hS⟩ := mem_filter.mp hh
      obtain ⟨hs,p,hp⟩ := mem_filter.mp hS
      have hm := mem_filter.mp (hp.mark_mem hxy hs hb)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm.1,?_⟩,hm.2⟩
      have hle := Nat.div_le_self g h
      have hn : (0 : ℤ) ≤ ((g/h : ℕ) : ℤ) := Int.natCast_nonneg _
      have hw : g = (y-x).natAbs := rfl
      cases b
      · change x-(y-x) ≤ x-((g/h : ℕ) : ℤ) ∧ x-((g/h : ℕ) : ℤ) ≤ y+(y-x)
        omega
      · change x-(y-x) ≤ y+((g/h : ℕ) : ℤ) ∧ y+((g/h : ℕ) : ℤ) ≤ y+(y-x)
        omega
    · intro h hh k hk he
      have hin : h ∣ g := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hh).1).1
      have kin : k ∣ g := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp hk).1).1
      calc
        h = g / (g/h) := (Nat.div_div_self hin hg).symm
        _ = g / (g/k) := congrArg (fun a => g/a) (mark_inj x y b he)
        _ = k := Nat.div_div_self kin hg
  have hsum : (∑ h ∈ H, (C h).card) + H.card ≤
      (∑ h ∈ H, (extensions D g h).card) + A.card := by
    have kw : ∀ h ∈ H, (C h).card + 1 ≤
        (extensions D g h).card + (if (C h).Nonempty then 1 else 0) := by
      intro h hh
      obtain ⟨hd,he⟩ := mem_filter.mp hh
      have hle : (C h).card ≤ (extensions D g h).card := extension_bound hf hxy hd b
      have hn := card_pos.mpr he
      split
      · exact Nat.add_le_add_right hle _
      · rename_i hn'
        rw [not_nonempty_iff_eq_empty.mp hn', card_empty]
        exact Nat.le_trans hn (Nat.le_add_right _ _)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id,A]
      using sum_le_sum kw
  exact (Nat.add_le_add_right hc H.card).trans (hsum.trans
    (Nat.add_le_add (extension_sum D g) ha))


/-- With order six present, equality in the hole and side accounts
forces all occupied points into the enlarged interval. -/
theorem locate (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (bad : (occupied G).card ≤ G.card + 4) (six : 6 ∈ orders G x y) :
    (∑ u ∈ orders G x y, slack u) ≤ 1 ∧
    ∀ z ∈ occupied G, x-(y-x) ≤ z ∧ z ≤ y+(y-x) := by
  have three := descend lt six (v := 3) (by decide) (by decide)
  have dis := discount data.good lt three
    (earlier (p := 2) (by decide) (by decide) (by decide)) (fun h => h.2 six)
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ a ∈ orders G x y, a.totient ≤ (interior (close W x y) x y).card := by
    refine (interior_count lt hw).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz',hl,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz',by omega⟩,hl,hr⟩
  have hl := side_bound_near data.good lt hw false
  have hr := side_bound_near data.good lt hw true
  have ht := count_regions (close W x y) lt
  have hc := ADHeight.cover data lt sh
  obtain ⟨_,_,S,hs,_⟩ := mem_filter.mp six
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
    have one : slack 6 = 1 := by decide +kernel
    have step : slack 6 ≤ ∑ u ∈ orders G x y, slack u :=
      single_le_sum (f := slack) (fun _ _ => Nat.zero_le _) six
    omega
  have sub : close W x y ⊆ W := filter_subset ..
  have size := card_le_card sub
  have eq : close W x y = W := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_⟩
  intro z hz
  by_cases zx : z = x
  · omega
  by_cases zy : z = y
  · omega
  have hwz : z ∈ W := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩
  have hc' : z ∈ close W x y := by rwa [eq]
  exact (mem_filter.mp hc').2

/-- An outer certificate of order two requires an intersection
with step at least the full anchor gap. -/
theorem no_two (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (near : ∀ z ∈ occupied G, x-(y-x) ≤ z ∧ z ≤ y+(y-x))
    (ht : (occupied G).card + 5 ≤ 2*k)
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

def allow (mask : Bool) (u : ℕ) : Bool := if mask then decide (u ≠ 2) else decide (¬ 6 ∣ u)

theorem selected (mask : Bool) (data : ClassData G x y k) (lt : x < y) (inside : Inside 87 G)
    (sh : Shared G)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → allow mask ((y-x).natAbs/r*p)) (ht : t+(occupied G).card+1 ≤ 2*k ∨ t = 0)
    (hq : (occupied G).card ≤ k+q) (b : Bool) :
    (outsiders G x y b).card ≤ ∑ u ∈ (orders G x y).filter (fun u => allow mask u),
      (slots (y-x).natAbs t q (room x y b) u).card := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  have onBoard : OffBoard G (board 87) x y :=
    fun _ hs _ hx _ _ => inside hs hx
  rw [← card_sigma (s := (orders G x y).filter (fun u => allow mask u)) (σ := fun _ => ℕ) (t := slots g t q (room x y b))]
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


def fee (mask : Bool) (g t q u : ℕ) :=
  max (ADSharp.missing u) ((if allow mask u then value g t q u else 0) - slack u)

def PassFee (mask : Bool) (t q m : ℕ) :=
  ∀ g ∈ range 87, (∑ u ∈ g.divisors, fee mask g t q u) ≤ m

instance (mask : Bool) (t q m : ℕ) : Decidable (PassFee mask t q m) := by
  unfold PassFee
  infer_instance

section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem seed : ADClipLow.PassCost 0 87 3 9 := by decide +kernel
private theorem large : PassFee false 2 8 10 := by decide +kernel
private theorem low : PassFee false 5 5 8 := by decide +kernel
private theorem near : PassFee true 5 5 9 := by decide +kernel

end

theorem combine_cost (mask : Bool) (D : Finset ℕ) (sub : D ⊆ g.divisors) (t q : ℕ) :
    (∑ u ∈ g.divisors, if u ∈ D then 0 else ADSharp.missing u) +
      (∑ u ∈ D.filter (fun u => allow mask u), value g t q u) ≤
    (∑ u ∈ g.divisors, fee mask g t q u) + (∑ u ∈ D, slack u) := by
  let v (u : ℕ) := if allow mask u then value g t q u else 0
  have one (u : ℕ) (_ : u ∈ g.divisors) :
      (if u ∈ D then 0 else ADSharp.missing u) + (if u ∈ D then v u else 0) ≤
        fee mask g t q u + (if u ∈ D then slack u else 0) := by
    unfold fee
    change _ ≤ max (ADSharp.missing u) (v u - slack u) + _
    by_cases h : u ∈ D
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
      omega
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    omega
  have patch (f : ℕ → ℕ) :
      (∑ u ∈ g.divisors, if u ∈ D then f u else 0) = ∑ u ∈ D, f u := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib (f := fee mask g t q),
    patch v,patch slack] at h
  rw [sum_filter]
  exact h

theorem clipped (mask : Bool) (data : ClassData G x y k) (lt : x < y)
    (inside : Inside 87 G) (sh : Shared G) (ne : G.Nonempty)
    (ban : ∀ S ∈ G, ∀ r p b, Outer S x y r p b → allow mask ((y-x).natAbs/r*p))
    (pass : PassFee mask t q m)
    (ht : t+(occupied G).card+1 ≤ 2*k)
    (hq : (occupied G).card ≤ k+q) :
    G.card ≤ m + (∑ u ∈ orders G x y, slack u) := by
  have cap := pass _ (ADClipLow.gap_mem data lt inside ne)
  obtain ⟨S,hs⟩ := ne
  have hx := inside hs (data.left hs)
  have hy := inside hs (data.right hs)
  have two := Nat.add_le_add (selected mask data lt inside sh ban (.inl ht) hq false)
    (selected mask data lt inside sh ban (.inl ht) hq true)
  rw [← sum_add_distrib] at two
  have e := two.trans (sum_le_sum fun u _ => ADClip87.capacity lt hx hy t q u)
  have h := combine_cost (g := (y-x).natAbs) mask (orders G x y) (filter_subset ..) t q
  have charge := (ADHeight.cover data lt sh).trans
    ((Nat.add_le_add (ADSharp.gaps_cost data.good lt) e).trans h)
  omega

theorem check : CoreCheck 87 11 5 := by
  intro H a b lt inside data sh three_rows _ volume _ tight
  have ne : H.Nonempty := card_pos.mp (by omega)
  have size : (occupied H).card ≤ 11+87 := by
    have sub : occupied H ⊆ board 87 := by
      intro z hz
      obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hz
      exact inside hs hz'
    have := card_le_card sub
    rw [card_board] at this
    omega
  have balance := controlled (G := H) lt
  have start := ADClipLow.short_bound data lt inside sh ne seed (.inr rfl) size
  by_contra! bad
  by_cases six : 6 ∈ orders H a b
  · obtain ⟨bound,zone⟩ := locate data lt sh (by omega) six
    have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → allow true ((b-a).natAbs/r*p) := by
      intro S hs r p d out
      exact decide_eq_true (no_two data lt sh zone (by omega) hs out)
    have last := clipped true data lt inside sh ne ban near (by omega) (by omega)
    omega
  have ban : ∀ S ∈ H, ∀ r p d, Outer S a b r p d → allow false ((b-a).natAbs/r*p) := by
    intro S hs r p d out
    apply decide_eq_true
    intro dvd
    exact six (descend lt (mem_filter.mp (out.index hs lt)).2 dvd (by decide))
  have first := clipped false data lt inside sh ne ban large (by omega) (by omega)
  have last := clipped false data lt inside sh ne ban low (by omega) (by omega)
  omega

theorem six (w : Witness F n c B) (hn : 11 ≤ B.card) (hu : n ≤ 87) :
    Price ((board n).erase c) (avoidRows F c) (n-6) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn hu check
  rwa [show n-11+5 = n-6 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipSix

