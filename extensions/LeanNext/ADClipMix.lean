module

public import LeanNext.ADClipTen
public import LeanNext.ADVolume

/-! Each represented order v with two distinct prime factors prevents
a different hole charge. Remove the index (v/p,p) for the least prime
factor p and charge the discrepancy to v. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipMix
open Finset WorstPoint CoverGraph PriceLink PairRay ADClip87
open ADClipSlack (slack controlled)
open ADClipPrime (descend indexed)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g q t m j r p : ℕ} {c x y : ℤ} {b : Bool}

def loss (u : ℕ) := slack u + (if u = 8 then 1 else 0)
def bill (u : ℕ) := loss u + ADSharp.missing u

theorem control (lt : x < y) :
    debit G x y + (∑ u ∈ orders G x y, loss u) ≤ credit G x y := by
  have each (u : ℕ) (hu : u ∈ orders G x y) :
      ((charges u).card + 2*u.primeFactors.card) + loss u ≤ u.totient + ADClipSlack.give u := by
    by_cases eight : u = 8
    · subst u
      have hn : (charges 8).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨range',_,q,hq,ne⟩ := mem_filter.mp hp
        obtain ⟨lo,hi⟩ := mem_Icc.mp range'
        have f : (8 : ℕ).minFac = 2 := by decide +kernel
        have prime : (8 : ℕ).primeFactors = {2} := by decide +kernel
        rw [prime,mem_singleton] at hq
        omega
      rw [hn]
      decide +kernel
    have h := charge_le_totient (order_lt hu)
    have hc := charges_le (order_lt hu)
    unfold loss slack ADClipSlack.give
    rw [ite_eq_right eight]
    omega
  have score := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib (f := Nat.totient) (g := ADClipSlack.give)] at score
  have pay := ADClipSlack.allowance (D := orders G x y) (g := (y-x).natAbs)
    (fun _ hu => order_dvd hu) (by omega)
  unfold debit credit
  omega

theorem gap_cost (hf : Good G) (lt : x < y) :
    (ADSharp.gaps G x y).card + (∑ u ∈ orders G x y, ADSharp.missing u) ≤
      ∑ u ∈ orders G x y, (charges u).card := by
  let g := (y-x).natAbs
  let D := orders G x y
  let C := D.sigma charges
  let used := C.filter fun a => a.1*a.2 ∈ D
  let other := C.filter fun a => a.1*a.2 ∉ D
  let M := D.filter fun v => 2 ≤ v.primeFactors.card
  have h : (ADSharp.gaps G x y).card ≤ other.card := by
    apply count_cert (fun S a => Hole S x y (g/(a.1*a.2)))
    · intro S hs
      obtain ⟨hS,r,hr⟩ := mem_filter.mp hs
      obtain ⟨a,ha,b,hb,eq,_,notin⟩ := indexed hf lt hS hr
      exact ⟨⟨a,b⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨ha,hb⟩,notin⟩,eq ▸ hr⟩
    intro S hs T ht a _ h1 h2
    exact Hole.unique hf (mem_filter.mp hs).1 (mem_filter.mp ht).1 lt h1 h2
  let idx (v : ℕ) : Σ _ : ℕ, ℕ := ⟨v/v.minFac,v.minFac⟩
  have prod (v : ℕ) : (idx v).1*(idx v).2 = v := Nat.div_mul_cancel (Nat.minFac_dvd v)
  have hm : M.card ≤ used.card := by
    apply count_inj idx
    · intro v hv
      obtain ⟨hm,hw⟩ := mem_filter.mp hv
      have hv' := order_lt hm
      let p := v.minFac
      have hp : p.Prime := Nat.minFac_prime hv'.ne'
      have hpv : p ∣ v := Nat.minFac_dvd v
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
      have hpu : p ≤ u.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime hu1.ne').two_le (dvd_trans (Nat.minFac_dvd u) (Nat.div_dvd_of_dvd hpv))
      exact mem_filter.mpr ⟨mem_sigma.mpr ⟨descend lt hm (Nat.div_dvd_of_dvd hpv) hu1,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hpu⟩,hp,q,hqu,hqp⟩⟩,by rw [prod]; exact hm⟩
    · intro a _ b _ eq
      calc
        a = (idx a).1*(idx a).2 := (prod a).symm
        _ = b := by rw [eq,prod]
  have total : used.card + other.card = C.card := card_filter_add_card_filter_not ..
  have eq : (∑ u ∈ D, ADSharp.missing u) = M.card := by
    unfold ADSharp.missing
    rw [sum_boole,Nat.cast_id]
  rw [← card_sigma (s := orders G x y) (σ := fun _ => ℕ) (t := charges)]
  change _ + (∑ u ∈ D, ADSharp.missing u) ≤ C.card
  omega


def distant (G : Family) (x y : ℤ) :=
  (occupied G).filter fun z => z < x-(y-x) ∨ y+(y-x) < z

/-- Every point beyond the first exterior gap spends extra volume,
as does the unusable index of each represented mixed order. -/
theorem paid (data : ClassData G x y k) (lt : x < y) (sh : Shared G) (ne : G.Nonempty) :
    G.card + 2 + (distant G x y).card + (∑ u ∈ orders G x y, bill u) ≤
      (occupied G).card := by
  have dis := gap_cost data.good lt
  let W := ((occupied G).erase x).erase y
  have hw : OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ a ∈ orders G x y, a.totient ≤ (interior (ADClipSix.close W x y) x y).card := by
    refine (interior_count lt hw).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz',hl,hr⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz',by omega⟩,hl,hr⟩
  have hl := ADClipSix.side_bound_near data.good lt hw false
  have hr := ADClipSix.side_bound_near data.good lt hw true
  have ht := count_regions (ADClipSix.close W x y) lt
  have hc := ADHeight.cover data lt sh
  obtain ⟨S,hs⟩ := ne
  have hx := row_sub hs (data.left hs)
  have hy : y ∈ (occupied G).erase x := mem_erase.mpr ⟨lt.ne.symm,row_sub hs (data.right hs)⟩
  have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,hy⟩)
  have hwc : W.card + 2 = (occupied G).card := by
    unfold W
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hn
    omega
  have creditCap := control (G := G) lt
  unfold debit credit at creditCap
  rw [sum_add_distrib,← mul_sum] at creditCap
  have sub : ADClipSix.close W x y ⊆ W := filter_subset ..
  have dist : distant G x y ⊆ W \ ADClipSix.close W x y := by
    intro z hz
    obtain ⟨hz',out⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hz'⟩⟩,?_⟩
    intro he
    have := (mem_filter.mp he).2
    omega
  have charge := card_le_card dist
  rw [card_sdiff_of_subset sub] at charge
  have := card_le_card sub
  unfold bill
  rw [sum_add_distrib]
  omega

/-- At most four points of an intersection with step at least the
anchor gap can lie within the central interval. -/
theorem high_order (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (wide : (occupied G).card + (distant G x y).card + 5 ≤ 2*k)
    (hs : S ∈ G) (out : Outer S x y r p b) : 4 ≤ (y-x).natAbs/r*p := by
  by_contra! eq
  have hp := (Nat.prime_of_mem_primeFactors out.prime).two_le
  have hdiv : (y-x).natAbs / r = 1 := by
    have := Nat.mul_le_mul_left ((y-x).natAbs / r) hp
    have hpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd out.dv)
      (by omega : 0 < (y-x).natAbs)
    omega
  have hr := Nat.div_mul_cancel out.dv
  rw [hdiv,one_mul] at hr
  obtain ⟨z,_,⟨P,hP,_,_,_,hz⟩,least⟩ := out.ext_pt
  obtain ⟨T,hT,st,hzT⟩ := sh S hs z (hP hz)
  obtain ⟨e,line⟩ := data.good hs hT st
  have hx : x ∈ S ∩ T := mem_inter.mpr ⟨data.left hs,data.left hT⟩
  have hy : y ∈ S ∩ T := mem_inter.mpr ⟨data.right hs,data.right hT⟩
  have step := least e ⟨S ∩ T,inter_subset_left,line,hx,hy,mem_inter.mpr ⟨hP hz,hzT⟩⟩
  let W : Block := {x-(y-x),x,y,y+(y-x)}
  have cap : W.card ≤ 4 := by
    have h₁ := card_insert_le (x-(y-x)) ({x,y,y+(y-x)} : Block)
    have h₂ := card_insert_le x ({y,y+(y-x)} : Block)
    have h₃ := card_insert_le y ({y+(y-x)} : Block)
    rw [card_singleton] at h₃
    unfold W
    omega
  have sub : S ∩ T ⊆ W ∪ distant G x y := by
    intro a ha
    by_cases far : a < x-(y-x) ∨ y+(y-x) < a
    · exact mem_union_right _ (mem_filter.mpr ⟨row_sub hs (mem_inter.mp ha).1,far⟩)
    apply mem_union_left
    simp only [W,mem_insert,mem_singleton]
    rcases lt_trichotomy a x with left|same|right
    · have := line.sep ha hx left
      omega
    · omega
    rcases lt_trichotomy a y with mid|same|last
    · have := line.sep hx ha right
      omega
    · omega
    have := line.sep hy ha last
    omega
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have := data.size S hs
  have := data.size T hT
  have := card_le_card (union_subset (row_sub hs) (row_sub hT))
  have := card_union_add_card_inter S T
  omega

end
end Conjectures.Erdos272.Middle.ADClipMix

