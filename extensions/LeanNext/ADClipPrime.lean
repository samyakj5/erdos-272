module

public import LeanNext.ADHeight

/-! In a two-anchor class, a missing order can only be charged at a
prime which is itself represented. A charge whose product is already
represented cannot occur either. At one unit of slack, these exclusions
force the same single extension level as at zero slack. With minimum
size six, slots at two and three then fit in the occupied exterior.
The resulting price is independent of board size. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipPrime
open Finset WorstPoint CoverGraph PriceLink PairRay CoreDivisors
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {S T B : Block} {n k u v p r : ℕ} {c x y : ℤ}

theorem descend (lt : x < y) (hu : u ∈ orders G x y) (dvd : v ∣ u) (hv : 1 < v) :
    v ∈ orders G x y := by
  obtain ⟨gu,_,A,ha,j⟩ := mem_filter.mp hu
  have hg : (y-x).natAbs ≠ 0 := by omega
  have du := Nat.dvd_of_mem_divisors gu
  have dv := dvd.trans du
  have step : (y-x).natAbs/u ∣ (y-x).natAbs/v := by
    apply Nat.dvd_div_of_mul_dvd
    exact (mul_dvd_mul dvd (dvd_refl _)).trans (dvd_of_eq (Nat.mul_div_cancel' du))
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,hg⟩,hv,A,ha,subray j step
    (Nat.div_dvd_of_dvd dv) (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dv) (by omega))⟩

/-- Keep the two restrictions on the ordinary hole index. -/
theorem indexed (hf : Good G) (lt : x < y) (hs : S ∈ G) (h : Hole S x y r) :
    ∃ u ∈ orders G x y, ∃ p ∈ charges u,
      r = (y-x).natAbs / (u*p) ∧ p ∈ orders G x y ∧ u*p ∉ orders G x y := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  let v := g/r
  have hw : 1 < v.primeFactors.card := h.many
  have hv : 1 < v := Nat.nonempty_primeFactors.mp (card_pos.mp (by omega))
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime hv.ne'
  have hpv : p ∣ v := Nat.minFac_dvd v
  have hpm : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpv,by omega⟩
  obtain ⟨q,hq,hqp⟩ : ∃ q ∈ v.primeFactors, q ≠ p := by
    obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hw
    by_cases he : a = p
    · exact ⟨b,hb,he ▸ hn.symm⟩
    · exact ⟨a,ha,he⟩
  let u := v/p
  have hu : u*p = v := Nat.div_mul_cancel hpv
  have hu0 : u ≠ 0 := by
    intro he
    rw [he,zero_mul] at hu
    omega
  have hqu : q ∈ u.primeFactors := by
    have : q ∈ (u*p).primeFactors := hu.symm ▸ hq
    rw [Nat.primeFactors_mul hu0 hp.ne_zero,hp.primeFactors,mem_union,mem_singleton] at this
    exact this.resolve_right hqp
  have hu1 := Nat.nonempty_primeFactors.mp (show u.primeFactors.Nonempty from ⟨q,hqu⟩)
  have member (a : ℕ) (ha : a ∈ v.primeFactors) (hb : 1 < v/a) : v/a ∈ orders G x y := by
    have hd : r*a ∣ g := Nat.mul_dvd_of_dvd_div h.dv (Nat.dvd_of_mem_primeFactors ha)
    have he : g/(r*a) = v/a := (Nat.div_div_eq_div_mul g r a).symm
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hg⟩,hb,S,hs,?_⟩
    · rw [← he]
      exact Nat.div_dvd_of_dvd hd
    change joins S x y (g/(v/a))
    rw [← he,Nat.div_div_self hd hg]
    exact h.present a ha
  have pq : p ∣ v/q := by
    apply Nat.dvd_div_of_mul_dvd
    rw [← hu]
    exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hqu) (dvd_refl _)
  have hqp' : 1 < v/q := lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hq)) (by omega)) pq)
  have hpu : p ≤ u.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hu1.ne').two_le (dvd_trans (Nat.minFac_dvd u) (Nat.div_dvd_of_dvd hpv))
  refine ⟨u,member p hpm hu1,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpu⟩,
    hp,q,hqu,hqp⟩,?_,descend lt (member q hq hqp') pq hp.one_lt,?_⟩
  · rw [hu]
    exact (Nat.div_div_self h.dv hg).symm
  · rw [hu]
    intro he
    obtain ⟨_,_,T,ht,j⟩ := mem_filter.mp he
    change joins T x y (g/(g/r)) at j
    rw [Nat.div_div_self h.dv hg] at j
    exact ADSharp.forbidden hf lt hs ht h j

theorem discount (hf : Good G) (lt : x < y) (hu : u ∈ orders G x y) (hp : p ∈ charges u)
    (miss : ¬ (p ∈ orders G x y ∧ u*p ∉ orders G x y)) :
    (ADSharp.gaps G x y).card + 1 ≤ ∑ a ∈ orders G x y, (charges a).card := by
  let C := (orders G x y).sigma charges
  let i : Σ _ : ℕ, ℕ := ⟨u,p⟩
  have hi : i ∈ C := mem_sigma.mpr ⟨hu,hp⟩
  have h : (ADSharp.gaps G x y).card ≤ (C.erase i).card := by
    apply count_cert (fun S a => Hole S x y ((y-x).natAbs/(a.1*a.2)))
    · intro S hs
      obtain ⟨hS,r,hr⟩ := mem_filter.mp hs
      obtain ⟨a,ha,b,hb,eq,pr,notin⟩ := indexed hf lt hS hr
      have ne : (⟨a,b⟩ : Σ _ : ℕ, ℕ) ≠ i := by
        intro e
        have eu : a = u := congrArg Sigma.fst e
        have ep : b = p := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) e
        subst a
        subst b
        exact miss ⟨pr,notin⟩
      exact ⟨⟨a,b⟩,mem_erase.mpr ⟨ne,mem_sigma.mpr ⟨ha,hb⟩⟩,eq ▸ hr⟩
    intro S hs T ht a _ h1 h2
    exact Hole.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 lt h1 h2
  rw [card_erase_of_mem hi] at h
  have pos := card_pos.mpr (show C.Nonempty from ⟨i,hi⟩)
  rw [← card_sigma (s := orders G x y) (σ := fun _ => ℕ) (t := charges)]
  change _ ≤ C.card
  omega

/-- At one unit of slack every charged index has to be usable. -/
theorem paid (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (bad : (occupied G).card ≤ G.card + 3) (extra : debit G x y < credit G x y)
    (hu : u ∈ orders G x y) (hp : p ∈ charges u) :
    p ∈ orders G x y ∧ u*p ∉ orders G x y := by
  by_contra miss
  have dis := discount data.good lt hu hp miss
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ a ∈ orders G x y, a.totient ≤ (interior W x y).card := interior_count lt hw
  have hl := side_bound data.good lt hw false
  have hr := side_bound data.good lt hw true
  have ht := count_regions W lt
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
  unfold debit credit at extra
  rw [sum_add_distrib,← mul_sum] at extra
  omega

theorem earlier (hu : u.Prime) (hp : p.Prime) (lt : p < u) : p ∈ charges u := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,?_⟩,hp,u,?_,lt.ne'⟩
  · rw [hu.minFac_eq]
    exact lt.le
  · rw [hu.primeFactors,mem_singleton]

theorem many_orders (lt : x < y) (inc : Incomparable G x y) :
    1 < (orders G x y).card := by
  obtain ⟨S,hs,T,ht,d,e,hd,he,nd,ne⟩ := inc
  have hg : (y-x).natAbs ≠ 0 := by omega
  have d' := order_mem hs lt hd.1 (fun eq => ne (eq.symm ▸ he.1.dvd))
  have e' := order_mem ht lt he.1 (fun eq => nd (eq.symm ▸ hd.1.dvd))
  refine one_lt_card.mpr ⟨_,d',_,e',?_⟩
  intro eq
  have de : d = e := by
    calc
      d = (y-x).natAbs / ((y-x).natAbs / d) := (Nat.div_div_self hd.1.dvd hg).symm
      _ = e := by rw [eq,Nat.div_div_self he.1.dvd hg]
  exact nd (dvd_of_eq de)

/-- The mixed orders six and ten would each waste a particular
hole index. Twelve cannot occur without six. One extension level
therefore suffices to pay the remaining rebates. -/
theorem tight (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (inc : Incomparable G x y) (bad : (occupied G).card ≤ G.card + 3) :
    Tight (orders G x y) (y-x).natAbs := by
  by_cases bal : credit G x y ≤ debit G x y
  · exact tight_orders lt inc bal
  have extra := Nat.lt_of_not_ge bal
  let D := orders G x y
  let g := (y-x).natAbs
  have hd (a : ℕ) (ha : a ∈ D) : a ∣ g := order_dvd ha
  have hg : g ≠ 0 := by unfold g; omega
  have pay {a b : ℕ} (ha : a ∈ D) (hb : b ∈ charges a) : b ∈ D ∧ a*b ∉ D :=
    paid data lt sh bad extra ha hb
  have six : 6 ∉ D := by
    intro h
    have ht := descend lt h (v := 3) (by decide) (by decide)
    exact (pay ht (earlier (p := 2) (by decide) (by decide) (by decide))).2 h
  have ten : 10 ∉ D := by
    intro h
    have ht := descend lt h (v := 5) (by decide) (by decide)
    exact (pay ht (earlier (p := 2) (by decide) (by decide) (by decide))).2 h
  have twelve : 12 ∉ D := fun h => six (descend lt h (by decide) (by decide))
  have many : 1 < D.card := many_orders lt inc
  have ne : G.Nonempty := by
    obtain ⟨S,hs,_⟩ := inc
    exact ⟨S,hs⟩
  have cost := data.balance lt sh ne
  unfold debit credit at cost
  have compare : 2 * (levels D g).card + (∑ a ∈ D, a.totient) ≤
      (∑ a ∈ D, ((charges a).card + 2*a.primeFactors.card)) + 1 := by
    unfold D g
    omega
  have per (a : ℕ) (ha : a ∈ D) := charge_le_totient (order_lt ha)
  have total := sum_le_sum per
  rw [sum_add_distrib (f := Nat.totient) (g := rebate)] at total
  have hr : (∑ a ∈ D, rebate a) =
      (if 2 ∈ D then 1 else 0) + (if 3 ∈ D then 1 else 0) := by
    simp only [rebate,sum_add_distrib,sum_ite_eq']
    simp [six,ten,twelve]
  rw [hr] at total
  have prime_order (a : ℕ) (ha : a ∈ D) : ∃ q ∈ D, q.Prime ∧ q ∣ a := by
    obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd (order_lt ha).ne'
    exact ⟨q,descend lt ha hqa hq.one_lt,hq,hqa⟩
  have level1 : 1 ∈ levels D g := by
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < D.card)
    obtain ⟨q,hq,pr,_⟩ := prime_order a ha
    exact level_present hd hg pr (by simpa only [one_mul] using hq)
  have one : (levels D g).card ≤ 1 := by
    split at total <;> split at total <;> omega
  have unique : ∀ a ∈ levels D g, a = 1 := fun a ha => card_le_one.mp one a ha 1 level1
  have pr (a : ℕ) (ha : a ∈ D) : a.Prime := by
    obtain ⟨q,_,pq,dvd⟩ := prime_order a ha
    have eq : a / q * q = a := Nat.div_mul_cancel dvd
    have hm : a / q * q ∈ D := by rwa [eq]
    have hh := unique _ (level_present hd hg pq hm)
    rw [hh,one_mul] at eq
    exact eq ▸ pq
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp many
  obtain ⟨d,hd',gt⟩ : ∃ d ∈ D, 2 < d := by
    have h1 := order_lt ha
    have h2 := order_lt hb
    by_cases a2 : 2 < a
    · exact ⟨a,ha,a2⟩
    exact ⟨b,hb,by omega⟩
  have p := pr d hd'
  have h2 : 2 ∈ D := (pay hd' (earlier p (by decide) gt)).1
  have h3 : 3 ∈ D := by
    by_cases e : d = 3
    · exact e ▸ hd'
    exact (pay hd' (earlier p (by decide) (by omega : 3 < d))).1
  refine ⟨h2,h3,unique,?_⟩
  have hc : D.card ≤ ∑ a ∈ D, a.primeFactors.card := by
    calc
      D.card = ∑ _a ∈ D, 1 := by simp
      _ ≤ _ := sum_le_sum (fun a ha => card_pos.mpr (Nat.nonempty_primeFactors.mpr (order_lt ha)))
  rw [sum_add_distrib,← mul_sum,ite_eq_left h2,ite_eq_left h3] at total
  change (∑ a ∈ D, (charges a).card) + 2 * D.card ≤ (∑ a ∈ D, a.totient) + 2
  omega

/-- At most one slot for a fixed prime and a fixed side of the anchors. -/
theorem slot_points (hf : Good G) (lt : x < y) (p : ℕ) :
    (slot G x y p).card ≤ (exterior G x y).card := by
  apply count_cert (fun S z => ∃ b, Outer S x y (y-x).natAbs p b ∧
    (if b then y < z else z < x))
  · intro S hs
    obtain ⟨hg,_,b,hb⟩ := mem_filter.mp hs
    obtain ⟨z,hz,⟨P,sub,_,_,_,hp⟩,_⟩ := hb.ext_pt
    refine ⟨z,mem_filter.mpr ⟨row_sub hg (sub hp),?_⟩,b,hb,hz⟩
    cases b
    · exact Or.inl hz
    · exact Or.inr hz
  intro S hs T ht z _ h1 h2
  obtain ⟨a,ha,hza⟩ := h1
  obtain ⟨b,hb,hzb⟩ := h2
  have eq : a = b := by
    cases a <;> cases b <;> simp at hza hzb ⊢ <;> omega
  subst b
  exact Outer.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 lt ha hb

/-- A six-element row entered at two needs at least three exterior
points. With exactly three such points the row is determined. -/
theorem both (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) (size : 6 ≤ k) :
    (slot G x y 2).card + (slot G x y 3).card ≤ (exterior G x y).card := by
  have two := slot_two data.good lt 2
  have three := slot_two data.good lt 3
  by_cases big : 4 ≤ (exterior G x y).card
  · omega
  by_cases used : (slot G x y 2).Nonempty
  · let E := exterior G x y
    let D := insert (x + (((y-x).natAbs/2 : ℕ) : ℤ)) E
    let C := insert x (insert y D)
    have cap : C.card ≤ (exterior G x y).card + 3 := by
      have h1 : C.card ≤ (insert y D).card + 1 := card_insert_le ..
      have h2 := card_insert_le y D
      have h3 : D.card ≤ (exterior G x y).card + 1 := card_insert_le ..
      omega
    have lower (A : Block) (ha : A ∈ slot G x y 2) : 6 ≤ A.card :=
      size.trans (data.size A (mem_filter.mp ha).1)
    have eq (A : Block) (ha : A ∈ slot G x y 2) : A = C := by
      have := lower A ha
      exact eq_of_subset_of_card_le (slot_midpoint data sh lt t ha) (by omega)
    have one : (slot G x y 2).card ≤ 1 :=
      card_le_one.mpr (fun S hs T ht => (eq S hs).trans (eq T ht).symm)
    obtain ⟨A,ha⟩ := used
    have h6 := lower A ha
    rw [eq A ha] at h6
    omega
  rw [not_nonempty_iff_eq_empty.mp used,card_empty,zero_add]
  exact slot_points data.good lt 3

theorem slots (data : ClassData G x y k) (sh : Shared G) (lt : x < y)
    (t : Tight (orders G x y) (y-x).natAbs) (size : 6 ≤ k) :
    (∑ p ∈ orders G x y, (slot G x y p).card) + 4 ≤
      2*(orders G x y).card + (exterior G x y).card := by
  let D := orders G x y
  have d2 : 2 ≤ D.card := one_lt_card.mpr ⟨2,t.two,3,t.three,by decide⟩
  have h2 : 2 ∈ D := t.two
  have h3 : 3 ∈ D.erase 2 := mem_erase.mpr ⟨by decide,t.three⟩
  have rest := sum_le_sum (s := (D.erase 2).erase 3) fun p _ => slot_two data.good lt p
  rw [sum_const,smul_eq_mul,card_erase_of_mem h3,card_erase_of_mem h2] at rest
  have pair := both data sh lt t size
  rw [← add_sum_erase _ _ h2,← add_sum_erase _ _ h3]
  change (slot G x y 2).card + ((slot G x y 3).card +
    (∑ p ∈ (D.erase 2).erase 3, (slot G x y p).card)) + 4 ≤
      2*D.card + (exterior G x y).card
  omega

theorem check (n : ℕ) : CoreCheck n 6 1 := by
  intro H a b lt _ data sh h3 inc _ _ _
  by_contra! bad
  have t := tight data lt sh inc (by omega)
  have ne : H.Nonempty := card_pos.mp (by omega)
  have budget := t.budget
  have price := slots data sh lt t le_rfl
  have count := class_count data sh lt t
  have lower := occupied_lower data lt ne
  omega

theorem five (w : Witness F n c B) (hn : 6 ≤ B.card) :
    Price ((board n).erase c) (avoidRows F c) (n-5) := by
  have h := card_le_card (w.inside (mem_avoids.mp w.misses).1)
  rw [card_board] at h
  have p := price_of_check w hn le_rfl (check n)
  rwa [show n-6+1 = n-5 by omega] at p

end
end Conjectures.Erdos272.Middle.ADClipPrime

