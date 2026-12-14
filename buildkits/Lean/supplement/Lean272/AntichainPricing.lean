module

public import Conjectures.Erdos272.PairRay
public import Conjectures.Erdos272.RowBudget

/-! The simultaneous visible-pair estimate of low80, lemma lg:low-antichain.
We use steps, dual to the orders on the segment. Thus no order normalization
is needed. The width here is the actual finite divisibility width. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.AntichainPricing
open Finset
open scoped Classical BigOperators
noncomputable section

variable {n t d e : ℕ} {F G : Family} {S T Q : Block} {x y z : ℤ}

/-- Largest size of a divisibility antichain among the positive divisors. -/
def divisorWidth (m : ℕ) : ℕ :=
  (m.divisors.powerset.filter fun A =>
    ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b).sup Finset.card

theorem width_bound {m : ℕ} {A : Finset ℕ} (h : A ⊆ m.divisors)
    (ha : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) : A.card ≤ divisorWidth m := by
  unfold divisorWidth
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h, ha⟩)

/-- One mark needs no divisibility hypothesis. For two or more, it suffices
to check divisibility and incomparability on every ordered pair of rows. -/
theorem charge_bound {m : ℕ} (hm : m ≠ 0) (f : Block → ℕ)
    (hc : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → f S ∣ m ∧ ¬ f T ∣ f S) :
    G.card ≤ divisorWidth m := by
  by_cases h : G.card ≤ 1
  · have sub : ({1} : Finset ℕ) ⊆ m.divisors :=
      singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _, hm⟩)
    have hw := width_bound sub (by simp)
    rw [card_singleton] at hw
    exact h.trans hw
  obtain ⟨U,hu,V,hv,huv⟩ := one_lt_card.mp (lt_of_not_ge h)
  have sub : G.image f ⊆ m.divisors := by
    intro a ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hm⟩
    by_cases he : S = U
    · subst S
      exact (hc U hu V hv huv).1
    exact (hc S hs U hu he).1
  have hinj (S : Block) (hs : S ∈ G) (T : Block) (ht : T ∈ G)
      (hd : f S ∣ f T) : S = T := by
    by_contra hn
    exact (hc T ht S hs (Ne.symm hn)).2 hd
  have hk : G.card ≤ (G.image f).card :=
    count_inj f (fun S hs => mem_image_of_mem f hs) (by
      intro S hs T ht he
      exact hinj S hs T ht (dvd_of_eq he))
  apply hk.trans (width_bound sub ?_)
  intro a ha b hb hab
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hb
  exact congrArg f (hinj S hs T ht hab)

/-- Union of the selected intervals through both anchors. -/
def visible (F : Family) (x y : ℤ) : Block :=
  (F.filter fun Q => Line Q 1 ∧ x ∈ Q ∧ y ∈ Q).biUnion id

/-- A longest progression must contain both designated points in this version. -/
def anchoredClip (t : ℕ) (x y : ℤ) (S : Block) : ℕ :=
  min t (S.card - (S.powerset.filter fun P =>
    AP P ∧ x ∈ P ∧ y ∈ P).sup Finset.card)

theorem clipped_le_anchored (hx : x ∈ S) :
    clipped t S ≤ anchoredClip t x y S := by
  have hl := core_longest (show S.Nonempty from ⟨x,hx⟩)
  have hu : (S.powerset.filter fun P => AP P ∧ x ∈ P ∧ y ∈ P).sup Finset.card
      ≤ (core S).card := by
    apply Finset.sup_le
    intro P hp
    obtain ⟨hp,ha,_⟩ := mem_filter.mp hp
    exact hl.longest (mem_powerset.mp hp) ha
  have hcard := core_card S
  unfold clipped anchoredClip
  omega

/-- Any one ordinary interval through the pair determines the least trace
step for divisibility, not only for numerical size. -/
theorem trace_dvd (hxy : x < y) (hq : Line Q 1) (xq : x ∈ Q) (yq : y ∈ Q)
    (hl : Line (S ∩ Q) d) (hj : joins S x y e) : d ∣ e := by
  obtain ⟨P,hp,hline,xp,yp⟩ := hj
  have he := hline.sep xp yp hxy
  have hv : x + (e : ℤ) ∈ Q :=
    hq.fills xq yq (by omega) (by omega) (by simp)
  have hx : x ∈ S ∩ Q := mem_inter.mpr ⟨hp xp,xq⟩
  have hn : x + (e : ℤ) ∈ S ∩ Q :=
    mem_inter.mpr ⟨hp (hline.next xp yp hxy),hv⟩
  exact Int.natCast_dvd_natCast.mp (by simpa using hl.divides hx hn)

theorem trace_line (hf : Good F) (hs : S ∈ F) (hq : Q ∈ F) (hl : Line Q 1) :
    Line (S ∩ Q) (step (S ∩ Q)) := by
  apply AP.line
  by_cases he : S = Q
  · simpa [he] using hl.ap
  exact hf hs hq he

/-- All off-progression positions, even if the clipping threshold is small. -/
def marks (Q : Block) (x : ℤ) (S : Block) : Block :=
  S \ reachable S x (step (S ∩ Q))

theorem cost_le_marks (hj : joins S x y (step (S ∩ Q))) :
    anchoredClip t x y S ≤ (marks Q x S).card := by
  let d := step (S ∩ Q)
  let P := reachable S x d
  have sub : P ⊆ S := filter_subset ..
  obtain ⟨T,ht,hl,xt,yt⟩ := hj
  have xp : x ∈ P := mem_filter.mpr ⟨ht xt,T,ht,hl,xt,xt⟩
  have yp : y ∈ P := mem_filter.mpr ⟨ht yt,T,ht,hl,xt,yt⟩
  have hp : Line P d := by
    apply line_of_centre hl.pos xp
    intro z hz _
    obtain ⟨_,U,hu,hu',xu,zu⟩ := mem_filter.mp hz
    exact ⟨U,fun a ha => mem_filter.mpr ⟨hu ha,U,hu,hu',xu,ha⟩,hu',xu,zu⟩
  have hP : P ∈ S.powerset.filter (fun U => AP U ∧ x ∈ U ∧ y ∈ U) :=
    mem_filter.mpr ⟨mem_powerset.mpr sub,hp.ap,xp,yp⟩
  have hm := Finset.le_sup (f := Finset.card) hP
  unfold anchoredClip
  apply (min_le_right _ _).trans
  change _ ≤ (S \ P).card
  rw [card_sdiff_of_subset sub]
  exact Nat.sub_le_sub_left hm _

theorem marks_exterior (hf : Good F) (hs : S ∈ F) (xs : x ∈ S) (ys : y ∈ S)
    (hxy : x < y) (hq : Q ∈ F) (hl : Line Q 1) (xq : x ∈ Q) (yq : y ∈ Q)
    (hz : z ∈ marks Q x S) : z ∉ visible F x y := by
  intro hv
  obtain ⟨T,ht,zt⟩ := mem_biUnion.mp hv
  obtain ⟨ht,ht',xt,yt⟩ := mem_filter.mp ht
  have ha := trace_line hf hs hq hl
  have hb := trace_line hf hs ht ht'
  have h1 : joins S x y (step (S ∩ Q)) :=
    ⟨_,inter_subset_left,ha,mem_inter.mpr ⟨xs,xq⟩,mem_inter.mpr ⟨ys,yq⟩⟩
  have h2 : joins S x y (step (S ∩ T)) :=
    ⟨_,inter_subset_left,hb,mem_inter.mpr ⟨xs,xt⟩,mem_inter.mpr ⟨ys,yt⟩⟩
  have he := Nat.dvd_antisymm (trace_dvd hxy hl xq yq ha h2)
    (trace_dvd hxy ht' xt yt hb h1)
  obtain ⟨zs,hn⟩ := mem_sdiff.mp hz
  apply hn
  rw [he]
  exact mem_filter.mpr ⟨zs,S ∩ T,inter_subset_left,hb,mem_inter.mpr ⟨xs,xt⟩,
    mem_inter.mpr ⟨zs,zt⟩⟩

/-- If another row also reaches the mark, its trace step cannot divide
the marked row's step. The latter step divides both relevant distances. -/
theorem shared_mark (hxy : x < y) (hl : Line Q 1) (xq : x ∈ Q) (yq : y ∈ Q)
    (xs : x ∈ S) (ys : y ∈ S) (xt : x ∈ T) (yt : y ∈ T)
    (ha : Line (S ∩ Q) d) (hb : Line (T ∩ Q) e) (hh : AP (S ∩ T))
    (hz : z ∈ S \ reachable S x d) (zt : z ∈ T) :
    d ∣ Nat.gcd (y-x).natAbs (z-x).natAbs ∧ ¬ e ∣ d := by
  obtain ⟨r,hr⟩ := hh
  have xu := mem_inter.mpr (show x ∈ S ∧ x ∈ T from ⟨xs,xt⟩)
  have yu := mem_inter.mpr (show y ∈ S ∧ y ∈ T from ⟨ys,yt⟩)
  obtain ⟨zs,hn⟩ := mem_sdiff.mp hz
  have zu : z ∈ S ∩ T := mem_inter.mpr ⟨zs,zt⟩
  have hj : joins S x y d :=
    ⟨_,inter_subset_left,ha,mem_inter.mpr ⟨xs,xq⟩,mem_inter.mpr ⟨ys,yq⟩⟩
  have hk : joins T x y e :=
    ⟨_,inter_subset_left,hb,mem_inter.mpr ⟨xt,xq⟩,mem_inter.mpr ⟨yt,yq⟩⟩
  have hdr := trace_dvd hxy hl xq yq ha (show joins S x y r from
    ⟨_,inter_subset_left,hr,xu,yu⟩)
  refine ⟨Nat.dvd_gcd hj.dvd (dvd_trans hdr (Int.natCast_dvd.mp (hr.divides xu zu))), ?_⟩
  intro hed
  have htd := PairRay.subray hk hed hj.dvd ha.pos
  have heq := Nat.dvd_antisymm (PairRay.common_dvd hxy hj htd hr) hdr
  subst r
  exact hn (mem_filter.mpr ⟨zs,S ∩ T,inter_subset_left,hr,xu,zu⟩)

/-- The finite simultaneous bound. A class G may be any subfamily of F
through both anchors. Nonempty visibility provides one ordinary interval
from which all the trace steps are recovered. -/
theorem anchored_sum_le (hf : Good F) (hb : Inside n F) (hg : G ⊆ F)
    (hx : Star G x) (hy : Star G y) (hxy : x < y)
    (hv : (visible F x y).Nonempty) (t : ℕ) :
    ∑ S ∈ G, anchoredClip t x y S ≤
      ∑ z ∈ board n \ visible F x y, divisorWidth (Nat.gcd (y-x).natAbs (z-x).natAbs) := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨Q,hq,_⟩ := mem_biUnion.mp hw
  obtain ⟨hq,hl,xq,yq⟩ := mem_filter.mp hq
  have tr (S : Block) (hs : S ∈ G) := trace_line hf (hg hs) hq hl
  have sub (S : Block) (hs : S ∈ G) : marks Q x S ⊆ board n \ visible F x y := by
    intro z hz
    exact mem_sdiff.mpr ⟨hb (hg hs) (mem_sdiff.mp hz).1,
      marks_exterior hf (hg hs) (hx hs) (hy hs) hxy hq hl xq yq hz⟩
  calc
    _ ≤ ∑ S ∈ G, (marks Q x S).card := by
      apply sum_le_sum
      intro S hs
      exact cost_le_marks ⟨_,inter_subset_left,tr S hs,mem_inter.mpr ⟨hx hs,xq⟩,
        mem_inter.mpr ⟨hy hs,yq⟩⟩
    _ = ∑ z ∈ board n \ visible F x y, (G.filter fun S => z ∈ marks Q x S).card :=
      incidence_eq G _ (marks Q x) sub
    _ ≤ _ := by
      apply sum_le_sum
      intro z _
      have hp : 0 < (y-x).natAbs := by omega
      have hm : Nat.gcd (y-x).natAbs (z-x).natAbs ≠ 0 := by
        intro he
        have hd := Nat.gcd_dvd_left (y-x).natAbs (z-x).natAbs
        rw [he,zero_dvd_iff] at hd
        exact hp.ne' hd
      apply charge_bound hm (fun S => step (S ∩ Q))
      intro S hs T ht hne
      obtain ⟨hs,hzs⟩ := mem_filter.mp hs
      obtain ⟨ht,hzt⟩ := mem_filter.mp ht
      exact shared_mark hxy hl xq yq (hx hs) (hy hs) (hx ht) (hy ht)
        (tr S hs) (tr T ht) (hf (hg hs) (hg ht) hne) hzs (mem_sdiff.mp hzt).1

theorem clipped_sum_le (hf : Good F) (hb : Inside n F) (hg : G ⊆ F)
    (hx : Star G x) (hy : Star G y) (hxy : x < y)
    (hv : (visible F x y).Nonempty) (t : ℕ) :
    ∑ S ∈ G, clipped t S ≤
      ∑ z ∈ board n \ visible F x y, divisorWidth (Nat.gcd (y-x).natAbs (z-x).natAbs) := by
  exact (sum_le_sum (fun _ hs => clipped_le_anchored (t := t) (y := y) (hx hs))).trans
    (anchored_sum_le hf hb hg hx hy hxy hv t)

end
end Conjectures.Erdos272.Middle.AntichainPricing
