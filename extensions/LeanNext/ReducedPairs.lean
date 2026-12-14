module

public import Conjectures.Erdos272.PairRayIntervals
public import Conjectures.Erdos272.PairRayFixed

/-!
paper/tex/pairs.tex, Lemmas pairs-fixed and pairs-ordinary, and the
leaf reduction in the proof of Proposition pairs-pre (lines 599–615).

PairRay.interval_avoiders is already the full ordinary-avoider lemma.
Here we use it to extract a grid containing the leaves of a pair star.
For the resulting count U+s we need the fixed-progression version of
the two-anchor bound. We use the first gap of the common progression
for interior and left charges, and its last gap for right charges.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ReducedPairs

open Finset PairRay
open scoped BigOperators Classical

variable {F G : Family} {B P S T : Block} {x y u v c : ℤ} {n g d r p : ℕ}

/-- After removing rows with a private point, every point is shared. -/
def Shared (F : Family) : Prop :=
  ∀ S ∈ F, ∀ z ∈ S, ∃ T ∈ F, S ≠ T ∧ z ∈ T

private theorem Shared.full (sh : Shared F) (hf : Good F) (hs : S ∈ F)
    (hx : Star F x) (hy : Star F y) : reach S x y = S := by
  apply filter_true_of_mem
  intro z hz
  obtain ⟨T, ht, hne, hzt⟩ := sh S hs z hz
  exact ⟨S ∩ T, inter_subset_left, hf hs ht hne, mem_inter.mpr ⟨hx hs, hx ht⟩,
    mem_inter.mpr ⟨hy hs, hy ht⟩, mem_inter.mpr ⟨hz, hzt⟩⟩

/-- A subdivision present in one gap extends across the entire common
progression. Intersect with a second row at its first subdivision point. -/
theorem Shared.extend (sh : Shared F) (hf : Good F) (hs : S ∈ F)
    (hP : Line P g) (fixed : ∀ T ∈ F, P ⊆ T)
    (hx : x ∈ P) (hgap : y - x = (g : ℤ))
    (hj : joins S x y d) : ∃ Q ⊆ S, Line Q d ∧ P ⊆ Q := by
  have hd := join_pos hj
  have hdg := hj.dvd
  rw [hgap, Int.natAbs_natCast] at hdg
  obtain ⟨A, ha, hl, hax, hay⟩ := hj
  have hg := hP.pos
  have hz := ha (hl.next hax hay (by omega))
  obtain ⟨T, ht, hne, hzt⟩ := sh S hs _ hz
  obtain ⟨e, he⟩ := hf hs ht hne
  have sub := subset_inter (fixed S hs) (fixed T ht)
  have hed : e ∣ d := Int.natCast_dvd_natCast.mp (by
    simpa using he.divides (sub hx) (mem_inter.mpr ⟨hz,hzt⟩))
  let Q := (S ∩ T).filter fun z => (d : ℤ) ∣ z - x
  have hPQ : P ⊆ Q := fun z hz' => mem_filter.mpr
    ⟨sub hz', dvd_trans (Int.natCast_dvd_natCast.mpr hdg) (hP.divides hx hz')⟩
  refine ⟨Q, (filter_subset ..).trans inter_subset_left, ⟨hd, ⟨x,hPQ hx⟩, ?_, ?_⟩, hPQ⟩
  · intro a b ha' hb'
    simpa using dvd_sub (mem_filter.mp hb').2 (mem_filter.mp ha').2
  · intro a b z ha' hb' haz hzb hz'
    refine mem_filter.mpr ⟨he.fills (mem_filter.mp ha').1 (mem_filter.mp hb').1
      haz hzb (dvd_trans (Int.natCast_dvd_natCast.mpr hed) hz'), ?_⟩
    simpa using dvd_add hz' (mem_filter.mp ha').2

private theorem same_orders (sh : Shared F) (hf : Good F)
    (hP : Line P g) (fixed : ∀ T ∈ F, P ⊆ T)
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hxy : y - x = (g : ℤ)) (huv : v - u = (g : ℤ)) :
    orders F u v = orders F x y := by
  ext i
  rw [orders, orders, mem_filter, mem_filter, hxy, huv]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨S, hs, hj⟩
    obtain ⟨Q, hq, hl, hsub⟩ := sh.extend hf hs hP fixed hu huv hj
    exact ⟨S, hs, Q, hq, hl, hsub hx, hsub hy⟩
  · rintro ⟨S, hs, hj⟩
    obtain ⟨Q, hq, hl, hsub⟩ := sh.extend hf hs hP fixed hx hxy hj
    exact ⟨S, hs, Q, hq, hl, hsub hu, hsub hv⟩

/-- A right extension that is exceptional at the first gap must extend
strictly past the final gap. Its certificate transfers without changing
either the step or its selected prime. -/
private theorem move_right (sh : Shared F) (hf : Good F) (hs : S ∈ F)
    (hP : Line P g) (fixed : ∀ T ∈ F, P ⊆ T)
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P)
    (hxy : y - x = (g : ℤ)) (huv : v - u = (g : ℤ)) (hxu : x ≤ u)
    (ho : Outer S x y r p true) : Outer S u v r p true := by
  have hg := hP.pos
  have hrg := ho.dv
  rw [hxy, Int.natAbs_natCast] at hrg
  obtain ⟨Q, hq, hl, hsub⟩ := sh.extend hf hs hP fixed hx hxy ho.inner
  refine ⟨by rw [huv, Int.natAbs_natCast]; exact hrg, ho.prime,
    ⟨Q, hq, hl, hsub hu, hsub hv⟩, ?_⟩
  obtain ⟨z, hz, htouch, hmin⟩ := ho.ext_pt
  change y < z at hz
  have hvz : v < z := by
    by_contra! hn
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ho.prime)
    have hzq := hl.fills (hsub hx) (hsub hv) (by omega : x ≤ z) hn
      (dvd_trans (Int.natCast_dvd_natCast.mpr hd) htouch.dvd)
    exact (Nat.div_lt_self (Nat.pos_of_dvd_of_pos hrg hg)
      (Nat.prime_of_mem_primeFactors ho.prime).one_lt).not_ge
        (hmin (r/p) ⟨Q,hq,hl,hsub hx,hsub hy,hzq⟩)
  refine ⟨z, hvz, ?_, ?_⟩
  · obtain ⟨A, ha, hline, hax, _, haz⟩ := htouch
    have hstep := Int.natCast_dvd_natCast.mpr hrg
    exact ⟨A, ha, hline,
      hline.fills hax haz hxu (by omega) (dvd_trans hstep (hP.divides hx hu)),
      hline.fills hax haz (by omega) hvz.le (dvd_trans hstep (hP.divides hx hv)), haz⟩
  · intro e he
    obtain ⟨W, hw, hwl, hwp⟩ := sh.extend hf hs hP fixed hu huv he.join
    obtain ⟨A, ha, hal, hau, _, haz⟩ := he
    exact hmin e ⟨W ∪ A, union_subset hw ha, hwl.join hal (hwp hu) hau,
      mem_union_left _ (hwp hx), mem_union_left _ (hwp hy), mem_union_right _ haz⟩

private theorem three_regions (B : Block) (hP : Line P g)
    (hx : x = lo P) (hv : v = hi P) (hxy : y - x = (g : ℤ)) (hy : y ∈ P) :
    (interior B x y).card + (side B x y false).card + (side B u v true).card ≤
      (B \ P).card := by
  have hg := hP.pos
  have hi : interior B x y ⊆ interior (B \ P) x y := by
    intro z hz
    obtain ⟨hb, h₁, h₂⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, ?_⟩, h₁, h₂⟩
    intro hp
    have := hP.sep (show x ∈ P from hx.symm ▸ lo_mem hP.ne) hp h₁
    omega
  have hl : side B x y false ⊆ side (B \ P) x y false := by
    intro z hz
    obtain ⟨hb, hzx⟩ := mem_filter.mp hz
    change z < x at hzx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, fun hp => by have := lo_le hp; omega⟩, hzx⟩
  have hr : side B u v true ⊆ side (B \ P) x y true := by
    intro z hz
    obtain ⟨hb, hvz⟩ := mem_filter.mp hz
    change v < z at hvz
    have := le_hi hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, ?_⟩, (by omega : y < z)⟩
    intro hp
    have := le_hi hp
    omega
  exact (Nat.add_le_add (Nat.add_le_add (card_le_card hi) (card_le_card hl))
    (card_le_card hr)).trans (count_regions (B \ P) (by omega : x < y))

/-- Apply the two single-side estimates at opposite ends. Since the same
orders occur, the interior totient and the prime-factor rebate are paid once. -/
private theorem shared_bound (sh : Shared F) (hf : Good F) (hb : ∀ S ∈ F, S ⊆ B)
    (hP : Line P g) (hlen : 2 ≤ P.card) (fixed : ∀ T ∈ F, P ⊆ T)
    (hc : ∀ S ∈ F, ¬ AP S) : F.card ≤ (B \ P).card := by
  let x := lo P
  let y := x + (g : ℤ)
  let v := hi P
  let u := v - (g : ℤ)
  have hx : x ∈ P := lo_mem hP.ne
  have hv : v ∈ P := hi_mem hP.ne
  have hy : y ∈ P := hP.next hx hv (card_ge_two.mp hlen)
  have hu : u ∈ P := hP.prev hx hv (card_ge_two.mp hlen)
  have hg := hP.pos
  have hxy : y - x = (g : ℤ) := by unfold y; omega
  have huv : v - u = (g : ℤ) := by unfold u; omega
  have hlt : x < y := by omega
  have hlt' : u < v := by omega
  have hxu : x ≤ u := lo_le hu
  have Ho : OffBoard F B x y := fun S hs _ hz _ _ => hb S hs hz
  have Ho' : OffBoard F B u v := fun S hs _ hz _ _ => hb S hs hz
  have hxF : Star F x := fun S hs => fixed S hs hx
  have hyF : Star F y := fun S hs => fixed S hs hy
  let L := F.filter fun S => ∃ r, Hole S x y r
  have hcover : F.card ≤ L.card +
      (outsiders F x y false ∪ outsiders F u v true).card := by
    apply count_union
    intro S hs
    have hbad : ¬ AP (reach S x y) := by rw [sh.full hf hs hxF hyF]; exact hc S hs
    rcases certificates hlt (hxF hs) (hyF hs) hbad with h | ⟨r, p, b, ho⟩
    · exact .inl (mem_filter.mpr ⟨hs,h⟩)
    right
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,r,p,ho⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,r,p,
      move_right sh hf hs hP fixed hx hy hu hv hxy huv hxu ho⟩)
  have hcu := card_union_le (outsiders F x y false) (outsiders F u v true)
  have hh : L.card ≤ ∑ i ∈ orders F x y, (charges i).card := hole_count hf hlt
  have hl := side_bound hf hlt Ho false
  have hr := side_bound hf hlt' Ho' true
  have ho := same_orders sh hf hP fixed hx hy hu hv hxy huv
  have heq : (v-u).natAbs = (y-x).natAbs := by rw [huv, hxy]
  rw [ho, heq] at hr
  have hd := sum_le_sum (s := orders F x y) (fun _ h => charge_le_totient (order_lt h))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hd
  have hint : (∑ i ∈ orders F x y, i.totient) ≤ (interior B x y).card :=
    interior_count hlt Ho
  have hreb := rebate_bound (D := orders F x y) (g := (y-x).natAbs)
    (fun _ h => order_dvd h) (by omega)
  have room := three_regions (u := u) B hP (x := x) (v := v) rfl rfl hxy hy
  omega

/-- Lemma pairs-fixed on a finite board with arbitrary holes, allowing
all the points of the fixed progression to be deducted. -/
theorem fixed_progression (hf : Good F) (hb : ∀ S ∈ F, S ⊆ B)
    (hP : AP P) (hlen : 2 ≤ P.card) (fixed : ∀ T ∈ F, P ⊆ T)
    (hc : ∀ S ∈ F, ¬ AP S) : F.card ≤ (B \ P).card := by
  induction F using Finset.strongInductionOn generalizing B with
  | _ F ih =>
    by_cases hsmall : F.card ≤ 1
    · by_cases he : F.Nonempty
      · obtain ⟨S,hs⟩ := he
        have hne : (B \ P).Nonempty := by
          apply sdiff_nonempty.mpr
          intro h
          exact hc S hs ((Subset.antisymm (fixed S hs) ((hb S hs).trans h)) ▸ hP)
        have := card_pos.mpr hne
        omega
      rw [not_nonempty_iff_eq_empty.mp he, card_empty]
      exact Nat.zero_le _
    by_contra! hcounter
    apply hcounter.not_ge
    refine shared_bound ?_ hf hb hP.line hlen fixed hc
    intro S hS z hz
    by_contra hn
    have hpriv : ∀ T ∈ F, S ≠ T → z ∉ T := fun T ht hst hzt =>
      hn ⟨T, ht, hst, hzt⟩
    obtain ⟨T,ht,hts⟩ := exists_mem_ne (show 2 ≤ F.card by omega) S
    have hzb : z ∈ B \ P := mem_sdiff.mpr
      ⟨hb S hS hz, fun hp => hpriv T ht hts.symm (fixed T ht hp)⟩
    have hsub := erase_subset S F
    have hb' : ∀ A ∈ F.erase S, A ⊆ B.erase z := by
      intro A ha w hw
      obtain ⟨has,ha'⟩ := mem_erase.mp ha
      refine mem_erase.mpr ⟨?_, hb A ha' hw⟩
      rintro rfl
      exact hpriv A ha' has.symm hw
    have hi := ih (F.erase S) (erase_ssubset hS) (hf.sub hsub) hb'
      (fun A ha => fixed A (hsub ha)) (fun A ha => hc A (hsub ha))
    have he : B.erase z \ P = (B \ P).erase z := by
      ext w
      rw [mem_sdiff, mem_erase, mem_erase, mem_sdiff]
      exact and_assoc
    rw [card_erase_of_mem hS, he, card_erase_of_mem hzb] at hi
    have := card_pos.mpr (show (B \ P).Nonempty from ⟨z,hzb⟩)
    omega

/-- The intersection of at least two rows of a good family is a progression
when nonempty. Minimize among all progressions containing that intersection
inside one fixed pair of rows. -/
theorem common_ap (hf : Good F) (many : 2 ≤ F.card) (hp : P.Nonempty)
    (hP : ∀ z, z ∈ P ↔ ∀ T ∈ F, z ∈ T) : AP P := by
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨T,ht,hts⟩ := exists_mem_ne many S
  have sub : ∀ A ∈ F, P ⊆ A := fun A ha z hz => (hP z).mp hz A ha
  let L := (S ∩ T).powerset.filter fun R => AP R ∧ P ⊆ R
  have hl : L.Nonempty := ⟨S ∩ T, mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, hf hs ht hts.symm, subset_inter (sub S hs) (sub T ht)⟩⟩
  obtain ⟨Q,hq,hmin⟩ := exists_min_image L card hl
  obtain ⟨hq',hap,hsub⟩ := mem_filter.mp hq
  have hqp : Q ⊆ P := by
    intro z hz
    apply (hP z).mpr
    intro A ha
    obtain ⟨C,hc,hca⟩ := exists_mem_ne many A
    have hpa := subset_inter hsub (subset_inter (sub A ha) (sub C hc))
    have hm : Q ∩ (A ∩ C) ∈ L := mem_filter.mpr
      ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp hq')),
        hap.inter (hf ha hc hca.symm) (hp.mono hpa), hpa⟩
    have he : Q ∩ (A ∩ C) = Q := eq_of_subset_of_card_le inter_subset_left (hmin _ hm)
    exact (mem_inter.mp (mem_inter.mp (show z ∈ Q ∩ (A ∩ C) by rw [he]; exact hz)).2).1
  rw [Subset.antisymm hsub hqp]
  exact hap

/-- The common positions of the avoiders form a progression of nonunit
step in a counterexample with at least two such positions. This applies
Lemma pairs-ordinary without its numerical range restriction. -/
theorem common_grid (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (many : 2 ≤ (available F c n).card) :
    AP (available F c n) ∧ 2 ≤ step (available F c n) := by
  have hm : 2 ≤ (avoids F c).card := by have := gap_many hf hb hc big; omega
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have hp := card_pos.mp (show 0 < (available F c n).card by omega)
  have ha : AP (available F c n) := by
    refine common_ap (hf.sub (avoids_sub F c)) hm hp (fun z => ⟨?_,?_⟩)
    · exact fun hz => (mem_available.mp hz).2
    · exact fun h => mem_available.mpr ⟨hb (avoids_sub F c hB) (h B hB),h⟩
  refine ⟨ha, ?_⟩
  obtain ⟨x,hx⟩ := hp
  have star : Star (avoids F c) x := fun S hs => (mem_available.mp hx).2 S hs
  by_contra! hstep
  apply big.not_ge
  apply interval_avoiders hf hb hc star
  intro S hs T ht hne
  obtain ⟨e,he⟩ := hf (avoids_sub F c hs) (avoids_sub F c ht) hne
  have sub : available F c n ⊆ S ∩ T := fun z hz => mem_inter.mpr
    ⟨(mem_available.mp hz).2 S hs, (mem_available.mp hz).2 T ht⟩
  have hle := Nat.le_of_dvd ha.line.pos (he.dvd_of_subset ha.line sub many)
  have := he.pos
  have heq : e = 1 := by omega
  exact heq ▸ he

/-- Proposition pairs-pre, the leaf reduction. Deduct every common
position, even if the corresponding rooted pair is absent. No lower
bound on the number of crooked avoiders is needed. -/
theorem leaf_reduction (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (many : 2 ≤ (available F c n).card) :
    2 * (available F c n).card ≤ n + 1 ∧
    (crooked (avoids F c)).card + (available F c n).card ≤ n - 1 := by
  obtain ⟨ha, hstep⟩ := common_grid hf hb hc big many
  have off : ∀ T ∈ avoids F c, T ⊆ (board n).erase c := by
    intro T ht z hz
    refine mem_erase.mpr ⟨?_,hb (avoids_sub F c ht) hz⟩
    rintro rfl
    exact (mem_avoids.mp ht).2 hz
  have hm := gap_many hf hb hc big
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (avoids F c).card by omega)
  have sub : ∀ T ∈ avoids F c, available F c n ⊆ T :=
    fun T ht _ hz => (mem_available.mp hz).2 T ht
  have sub' := (sub B hB).trans (off B hB)
  constructor
  · have hwidth := (ha.line.bounds (sub'.trans (erase_subset c (board n)))).2.2
    have := Nat.mul_le_mul_left ((available F c n).card - 1) hstep
    omega
  · have hg : crooked (avoids F c) ⊆ avoids F c := filter_subset ..
    have hcount := fixed_progression (hf.sub (hg.trans (avoids_sub F c)))
      (fun T ht => off T (hg ht)) ha many (fun T ht => sub T (hg ht))
      (fun _ ht => (mem_crooked.mp ht).2)
    have he := card_sdiff_add_card_eq_card sub'
    rw [card_erase_of_mem hc, card_board] at he
    omega

/-- In the usual notation, two or more rooted pairs force both
2s ≤ n+1 and U+s ≤ n-1 in a counterexample. -/
theorem rooted_pairs (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (many : 2 ≤ (tiny (through F c)).card) :
    2 * (tiny (through F c)).card ≤ n + 1 ∧
    (crooked (avoids F c)).card + (tiny (through F c)).card ≤ n - 1 := by
  have h := tiny_count hf hb (through_sub F c) (star_through F c)
  obtain ⟨hs,hu⟩ := leaf_reduction hf hb hc big (many.trans h)
  omega

/-- In fact at least one regular avoider is necessary, plus one for
each opening of the rooted count. No restriction on tiny avoiders
is assumed, since at most one could equal the common progression. -/
theorem regular_required (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (big : szabo n < F.card) (many : 2 ≤ (available F c n).card) :
    (GatePay.openings F n c).card + 1 ≤ (regular (avoids F c)).card := by
  have heq : ∀ S ∈ tiny (avoids F c), available F c n = S := by
    intro S hs
    obtain ⟨ht,hl⟩ := mem_tiny.mp hs
    exact eq_of_subset_of_card_le (fun _ hz => (mem_available.mp hz).2 S ht) (hl.trans many)
  have ht : (tiny (avoids F c)).card ≤ 1 := card_le_one.mpr fun S hs T hT =>
    (heq S hs).symm.trans (heq T hT)
  have hu := (leaf_reduction hf hb hc big many).2
  have hm := (gap_many hf hb hc big).trans (card_le_card (avoids_sub F c))
  have hr := GatePay.rooted hf hb hc (by omega)
  have hs := split_regular (avoids F c)
  have hd := split_through F c
  have he := base_decomp hc
  have hn := mem_board.mp hc
  unfold szabo at big
  omega

end Conjectures.Erdos272.Middle.ReducedPairs
