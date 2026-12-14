module

public import LeanNext.ADMidConclusion
public import Lean272.WitnessSplit

/-!
large.tex, Two witnesses, equation lg:tails. Also pairs.tex,
Proposition prop:pairs-long and equation eq:pairs-two. This extends
the weighted comparison to second avoidance sizes at least four.
The two first-hit lists below are clipped to the remaining positions,
so the estimates do not require a padding hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HighAvoid
open Finset WorstPoint CoverGraph ReserveGrid
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {W Y A B D S : Block} {n k m b t U J E : ℕ} {c u x : ℤ}

/-- First-hit capacity with b partners per hit, t possible first hits
and a starting board of size m. Each hit consumes its own position. -/
def layers (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, m => ((m-1).choose 2 - (m-1-b).choose 2) + layers b i (m-1)

def width (h k : ℕ) := if k < h then k-1 else k

def allowance (n h k : ℕ) := layers (width h k) (width h k) (n-1)

theorem first_hits (good : Good G) (bad : ∀ S ∈ G, ¬ AP S)
    (inside : ∀ S ∈ G, S ⊆ A) (sub : D ⊆ A) (size : D.card ≤ t)
    (hit : ∀ S ∈ G, ∃ x ∈ D, x ∈ S)
    (partners : ∀ x ∈ D, ∃ T : Block, x ∉ T ∧ T.card ≤ b ∧ ∀ S ∈ G, ∃ y ∈ T, y ∈ S) :
    G.card ≤ layers b t A.card := by
  induction t generalizing A D G with
  | zero =>
    have empty : G = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
      obtain ⟨x,hx,_⟩ := hit S hs
      exact size.not_gt (card_pos.mpr ⟨x,hx⟩)
    rw [empty,card_empty]
    exact Nat.zero_le _
  | succ t ih =>
    by_cases he : G.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      exact Nat.zero_le _
    obtain ⟨S,hs⟩ := he
    obtain ⟨x,hx,_⟩ := hit S hs
    obtain ⟨T,xt,small,meet⟩ := partners x hx
    have xa := sub hx
    have first := through_sub G x
    have rest := avoids_sub G x
    have f : (through G x).card + ((A.erase x).card - (T ∩ A).card).choose 2 ≤
        (A.erase x).card.choose 2 := by
      apply PairRay.first_hit (good.sub first) (star_through G x) (notMem_erase x A)
        (fun _ h => bad _ (first h))
      · exact fun _ h _ hz ne => mem_erase.mpr ⟨ne,inside _ (first h) hz⟩
      · intro y hy
        obtain ⟨yt,ya⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun eq => xt (eq ▸ yt),ya⟩
      intro P hp
      obtain ⟨y,yt,yp⟩ := meet P (first hp)
      exact ⟨y,mem_inter.mpr ⟨yt,inside _ (first hp) yp⟩,yp⟩
    have tail : (avoids G x).card ≤ layers b t (A.erase x).card := by
      apply ih (D := D.erase x) (good.sub rest) (fun _ h => bad _ (rest h))
      · intro P hp z hz
        exact mem_erase.mpr ⟨fun eq => (mem_avoids.mp hp).2 (eq ▸ hz),inside P (rest hp) hz⟩
      · intro z hz
        exact mem_erase.mpr ⟨(mem_erase.mp hz).1,sub (mem_erase.mp hz).2⟩
      · rw [card_erase_of_mem hx]
        omega
      · intro P hp
        obtain ⟨z,zd,zp⟩ := hit P (rest hp)
        exact ⟨z,mem_erase.mpr ⟨fun eq => (mem_avoids.mp hp).2 (eq ▸ zp),zd⟩,zp⟩
      intro z hz
      obtain ⟨R,zr,hr,hr'⟩ := partners z (mem_erase.mp hz).2
      exact ⟨R,zr,hr,fun P hp => hr' P (rest hp)⟩
    have count := split_through G x
    have cap : (T ∩ A).card ≤ b := (card_le_card inter_subset_left).trans small
    rw [card_erase_of_mem xa] at f tail
    have mono := Nat.choose_le_choose 2 (Nat.sub_le_sub_left cap (A.card-1))
    rw [layers]
    omega

private theorem width_le (w : Witness F n c W) (hs : S ∈ F) (small : S.card ≤ k) :
    (S.erase c).card ≤ width W.card k := by
  unfold width
  split
  · rename_i high
    have cs : c ∈ S := by
      by_contra miss
      exact high.not_ge ((w.lower S (mem_avoids.mpr ⟨hs,miss⟩)).trans small)
    rw [card_erase_of_mem cs]
    omega
  exact (card_le_card (erase_subset ..)).trans small

/-- The partner list may depend on the actual first hit. One may also
use a shorter initial witness, for instance a pair or a triple. -/
theorem witness_price (w : Witness F n c W) (r : Second F c u Y)
    (hs : S ∈ F) (size : (S.erase c).card ≤ t) :
    (avoidRows F c).card ≤ layers (width W.card Y.card) t (n-1) := by
  let A := (board n).erase c
  have room : A.card = n-1 := by unfold A; rw [card_erase_of_mem w.point,card_board]
  have sub : avoidRows F c ⊆ F := fun _ h => (mem_crooked.mp (mem_avoids.mp h).1).1
  have inside (P : Block) (hp : P ∈ avoidRows F c) : P ⊆ A := by
    intro z hz
    exact mem_erase.mpr ⟨fun eq => (mem_avoids.mp hp).2 (eq ▸ hz),w.inside (sub hp) hz⟩
  have meet (T : Block) (ht : T ∈ F) (P : Block) (hp : P ∈ avoidRows F c) :
      ∃ z ∈ T.erase c, z ∈ P := by
    obtain ⟨z,zt,zp⟩ := w.good.hits ht (sub hp) (w.good.ne w.many ht)
    exact ⟨z,mem_erase.mpr ⟨fun eq => (mem_avoids.mp hp).2 (eq ▸ zp),zt⟩,zp⟩
  have cut : S.erase c ⊆ A := fun _ hz =>
    mem_erase.mpr ⟨(mem_erase.mp hz).1,w.inside hs (mem_erase.mp hz).2⟩
  rw [← room]
  apply first_hits (w.good.sub sub) (fun _ h => (mem_crooked.mp (mem_avoids.mp h).1).2)
    inside cut size (meet S hs)
  intro z hz
  obtain ⟨T,ht,miss,small⟩ := r.rest z (mem_erase.mp hz).1
  exact ⟨T.erase c,fun h => miss (mem_erase.mp h).2,width_le w ht small,meet T ht⟩

theorem avoiders (w : Witness F n c W) (r : Second F c u Y) :
    (avoidRows F c).card ≤ allowance n W.card Y.card := by
  have hY := (mem_avoids.mp r.misses).1
  exact witness_price w r hY (width_le w hY le_rfl)

theorem four_price (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 4) (high : 4 < W.card) (hn : 7 ≤ n) :
    (avoidRows F c).card ≤ 9*(n-5) := by
  have bound := avoiders w r
  rw [allowance,hk,width,ite_eq_left high] at bound
  change (avoidRows F c).card ≤ layers 3 3 (n-1) at bound
  have bin (a : ℕ) (ha : 4 ≤ a) : (a-1).choose 2 - (a-1-3).choose 2 = 3*(a-3) := by
    let j := a-4
    rw [show a-1 = j+3 by unfold j; omega, show j+3-3 = j by omega]
    have step (i : ℕ) : (i+1).choose 2 = i + i.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [step (j+2),step (j+1),step j]
    unfold j
    omega
  rw [layers,bin (n-1) (by omega),layers,bin (n-1-1) (by omega),layers,
    bin (n-1-1-1) (by omega),layers] at bound
  omega

private theorem partition (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    F.card ≤ 1 + (avoidRows F c).card + (regular F).card +
      (crooked (through F c)).card := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  omega

/-- All triples use both distinguished points when k is at least four. -/
theorem regular_three (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    (smallProgressions F 4).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (UnequalEnd.completions_le c u)
  intro S hs
  obtain ⟨reg,small⟩ := mem_filter.mp hs
  obtain ⟨inside,line,large⟩ := mem_regular.mp reg
  obtain ⟨cs,us⟩ := WitnessSplit.short_points w r inside (by omega)
  exact UnequalEnd.completion line.line (by omega) cs us r.diff

theorem crooked_three (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    (triples F).card ≤ n-2 := by
  have sub : triples F ⊆ F := fun _ h => (mem_crooked.mp (mem_filter.mp h).1).1
  have both (S : Block) (hs : S ∈ triples F) : c ∈ S ∧ u ∈ S :=
    WitnessSplit.short_points w r (sub hs) (by rw [(mem_filter.mp hs).2]; omega)
  by_cases he : (triples F).Nonempty
  · have count := PairRay.fixed_pair (w.good.sub sub) (w.inside.sub sub)
      (fun {_} h => (both _ h).1) (fun {_} h => (both _ h).2) r.diff
      (fun _ h => (mem_crooked.mp (mem_filter.mp h).1).2) he
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

/-- A direct sufficient comparison valid also in the equal-minimum case. -/
def Direct (n h k : ℕ) : Prop :=
  4 + allowance n h k + UnequalEnd.cost n ≤ n+(n-1)/4 + (n-1-h).choose 2

theorem direct (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (test : Direct n W.card Y.card) : F.card ≤ szabo n := by
  have rows := partition w r hk
  have small := regular_three w r hk
  have long := UnequalEnd.long_price w
  have above := avoiders w r
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold Direct at test
  unfold szabo
  omega

def Charge (F : Family) (n : ℕ) (c : ℤ) (E : ℕ) : Prop :=
  100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2 + E

def Paid (n h E U J : ℕ) : Prop :=
  2*(E + 115*U) < 230*(n+(n-1)/4) +
    15*max (2*(n-1-h).choose 2) ((n-1).choose 2-J-UnequalHigh.exceptional n)

theorem finish (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (charge : Charge F n c E) (small : (avoidRows F c).card ≤ U)
    (few : (triples F).card ≤ J) (test : Paid n W.card E U J) :
    F.card ≤ szabo n := by
  have rows := partition w r hk
  have saved := ADWideGraph.saved w few
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold Charge at charge
  unfold Paid at test
  unfold szabo
  omega

/-- Total regular avoider capacity at the actual first minimum. -/
def visiting (n h : ℕ) := ∑ d ∈ Icc 1 (PairBlockers.limit n h), StarEarly.fee n h d

theorem visitor_bound (w : Witness F n c W) (hm : 3 ≤ W.card) :
    (avoids (regular F) c).card ≤ visiting n W.card := by
  have total : (avoids (regular F) c).card ≤
      ∑ d ∈ Icc 1 (PairBlockers.limit n W.card), (visitors F c d).card := by
    apply count_cover (visitors F c)
    intro S hs
    obtain ⟨reg,miss⟩ := mem_avoids.mp hs
    have pos := (mem_regular.mp reg).2.1.line.pos
    have bound := PairBlockers.visitor_step w.inside w.lower w.two hs
    exact ⟨step S,mem_Icc.mpr ⟨pos,bound⟩,mem_avoids.mpr
      ⟨mem_byStep.mpr ⟨reg,rfl⟩,miss⟩⟩
  exact total.trans (sum_le_sum fun _ hd => StarEarly.visit_fee w hm (mem_Icc.mp hd).1)

/-- An alternative comparison retaining the coverage of rooted regular
rows. Take 19 copies of the 100:115 reservation, 300 copies of the
protected-pair inequality and 15 copies of the pure 21:20 grid bound.
The covered-pair terms cancel and both row coefficients are 2500. -/
def Combined (n h E U J : ℕ) : Prop :=
  19*E + 2500*U + 300*(J + UnequalHigh.exceptional n) + 165*n + 315*visiting n h <
    300*(n-1).choose 2 + 2500*(n+(n-1)/4)

theorem combine (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (charge : Charge F n c E) (small : (avoidRows F c).card ≤ U)
    (few : (triples F).card ≤ J) (test : Combined n W.card E U J) :
    F.card ≤ szabo n := by
  have rows := partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  have exc : (ProtectedPairs.singles F c).card ≤ UnequalHigh.exceptional n :=
    SinglePair.singles_strong w.good w.inside w.point
  have twice := ProtectedPairs.protected_bound w
  have pure := UnequalHigh.pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have reg := UnequalHigh.root_split F c
  have hs := WitnessSplit.second_le w r
  have visits := visitor_bound w (by omega)
  unfold Charge at charge
  unfold Combined at test
  unfold szabo
  omega

private theorem oriented (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n)
    (hu : n ≤ 299) (hm : 4+(n-92)/12 < W.card) :
    Charge F n c (ADWide.expense n W.card) := by
  by_cases low : n ≤ 219
  · exact ADMidConclusion.estimate w hr hn low hm
  have block : ∃ B : Finset ℕ, PairAggregate.Witnessed F c B ∧ quota n c B = 0 ∧
      120 * (∑ i ∈ StarEarly.outside F c, StarNegative.countAt F c i) ≤
        100 * (blockPool n c B).card := by
    by_cases mid : n ≤ 259
    · exact ADLowerBlock.reserve_outside w (by omega) mid hm
    exact ADBlock.reserve_outside w (by omega) hu hm
  obtain ⟨B,ho,hq,hp⟩ := block
  apply ADWide.charge w hr (by omega) hu ho hq (by omega)
  intro d hd
  refine ⟨StarEarly.visit_fee w (by omega) hd, ?_⟩
  intro pos
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < (visitors F c d).card from pos)
  obtain ⟨atStep,miss⟩ := mem_avoids.mp hs
  obtain ⟨reg,st⟩ := mem_byStep.mp atStep
  have bound := PairBlockers.visitor_step w.inside w.lower w.two (mem_avoids.mpr ⟨reg,miss⟩)
  rw [st] at bound
  have cutoff : PairBlockers.limit n W.card < 19 := by
    rw [PairBlockers.limit, Nat.div_lt_iff_lt_mul (by omega : 0 < W.card-1)]
    omega
  omega

/-- This reservation requires neither a graph hypothesis nor a choice
of orientation in the statement. -/
theorem estimate (w : Witness F n c W) (hn : 160 ≤ n) (hu : n ≤ 299)
    (hm : 4+(n-92)/12 < W.card) : Charge F n c (ADWide.expense n W.card) := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr hn hu hm
  have cost := oriented (UnequalCentre.reverse_witness w) hr hn hu (by simpa using hm)
  have rev (S : Block) : AP (reflected n S) ↔ AP S := by
    refine ⟨fun a => ?_,fun a => (a.line.reverse n).ap⟩
    simpa using (a.line.reverse n).ap
  have rr : regular (reflect n F) = reflect n (regular F) := by
    ext S
    simp only [mem_regular,mem_reflect,reflected_card,rev]
  have rc : crooked (through (reflect n F) (mirror n c)) =
      reflect n (crooked (through F c)) := by
    ext S
    simp only [mem_crooked,mem_through,mem_reflect,mem_reflected,rev]
  unfold Charge at cost
  rw [rc,rr,reflect_card,reflect_card,reflected_card] at cost
  exact cost

def Check (n h k : ℕ) : Prop :=
  let U := allowance n h k
  let E := ADWide.expense n h
  Direct n h k ∨ Paid n h E U (n-2) ∨ Combined n h E U (n-2)

instance (n h k : ℕ) : Decidable (Check n h k) := by
  unfold Check Direct Paid Combined
  infer_instance

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card)
    (hn : 160 ≤ n) (hu : n ≤ 299) (hm : 4+(n-92)/12 < W.card)
    (test : Check n W.card Y.card) : F.card ≤ szabo n := by
  rcases test with h | h | h
  · exact direct w r hk h
  · exact finish w r hk (estimate w hn hu hm) (avoiders w r) (crooked_three w r hk) h
  exact combine w r hk (estimate w hn hu hm) (avoiders w r) (crooked_three w r hk) h

/-! At k=4, separate the avoiders containing the second point u.
The remaining avoiders contain every third point of a triple in F.
The common-point test below also works without any actual triples. -/

def residual (F : Family) (c u : ℤ) := avoids (avoidRows F c) u

def forced (F : Family) (n : ℕ) (c u : ℤ) : Block :=
  (((board n).erase c).erase u).filter fun z => ∀ S ∈ residual F c u, z ∈ S

theorem forced_triples (w : Witness F n c W) (r : Second F c u Y) (hk : 4 ≤ Y.card) :
    (F.filter fun S => S.card = 3).card ≤ (forced F n c u).card := by
  let f := fun z : ℤ => ({c,u,z} : Block)
  refine le_trans (b := ((forced F n c u).image f).card) (card_le_card ?_) card_image_le
  intro S hs
  obtain ⟨sf,size⟩ := mem_filter.mp hs
  obtain ⟨cs,us⟩ := WitnessSplit.short_points w r sf (by omega)
  have u' := mem_erase.mpr ⟨r.diff.symm,us⟩
  have one : ((S.erase c).erase u).card = 1 := by
    rw [card_erase_of_mem u',card_erase_of_mem cs,size]
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  have hz : z ∈ (S.erase c).erase u := by rw [eq,mem_singleton]
  obtain ⟨zu,hz⟩ := mem_erase.mp hz
  obtain ⟨zc,zs⟩ := mem_erase.mp hz
  have shape : S = {c,u,z} := by rw [← insert_erase cs,← insert_erase u',eq]
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨zu,
    mem_erase.mpr ⟨zc,w.inside sf zs⟩⟩,?_⟩,shape.symm⟩
  intro T ht
  obtain ⟨ta,tu⟩ := mem_avoids.mp ht
  obtain ⟨tcrooked,tc⟩ := mem_avoids.mp ta
  obtain ⟨a,as',at'⟩ := w.good.hits sf (mem_crooked.mp tcrooked).1 (w.good.ne w.many sf)
  rw [shape,mem_insert,mem_insert,mem_singleton] at as'
  rcases as' with rfl | rfl | rfl
  · exact (tc at').elim
  · exact (tu at').elim
  exact at'

/-- The three successive classes through u exclude zero, one and two
points of the four-member Y. Their total price is 3n−15. -/
theorem through_four (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 4) (high : 5 ≤ W.card) (hn : 7 ≤ n) :
    (through (avoidRows F c) u).card ≤ 3*n-15 := by
  let G := avoidRows F c
  have yf := (mem_avoids.mp r.misses).1
  have yu := (mem_avoids.mp r.misses).2
  have cy : c ∈ Y := by
    by_contra miss
    have := w.lower Y (mem_avoids.mpr ⟨yf,miss⟩)
    omega
  have size : (Y.erase c).card = 3 := by rw [card_erase_of_mem cy,hk]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Y.erase c).card by omega)
  have rest : ((Y.erase c).erase a).card = 2 := by rw [card_erase_of_mem ha,size]
  obtain ⟨b,z,bz,shape⟩ := card_eq_two.mp rest
  have hb : b ∈ (Y.erase c).erase a := by rw [shape]; simp
  have hz : z ∈ (Y.erase c).erase a := by rw [shape]; simp
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨za,hz⟩ := mem_erase.mp hz
  have coord (x : ℤ) (hx : x ∈ Y.erase c) : x ∈ (board n).erase c ∧ u ≠ x := by
    obtain ⟨xc,xy⟩ := mem_erase.mp hx
    exact ⟨mem_erase.mpr ⟨xc,w.inside yf xy⟩,fun eq => yu (eq.symm ▸ xy)⟩
  obtain ⟨av,ua⟩ := coord a ha
  obtain ⟨bv,ub⟩ := coord b hb
  have uz := (coord z hz).2
  have p := CoreDivisors.price_lt w high
  let L := rows G u a ∅
  let M := rows G u b {a}
  let R := rows G u z {a,b}
  have l : L.card ≤ n-4 := p.base ua
  have m : M.card ≤ n-4-1 := p.one ub av ua ba
  have q : R.card ≤ n-4-2 := p.two uz av bv ba.symm ua ub za bz.symm
  have cover : through G u ⊆ L ∪ (M ∪ R) := by
    intro S hs
    obtain ⟨sg,us⟩ := mem_through.mp hs
    by_cases ah : a ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨sg,us,ah,by simp⟩)
    apply mem_union_right
    by_cases bh : b ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨sg,us,bh,by simp [ah]⟩)
    obtain ⟨sc,miss⟩ := mem_avoids.mp sg
    obtain ⟨x,xy,xs⟩ := w.good.hits yf (mem_crooked.mp sc).1 (w.good.ne w.many yf)
    have h : x ∈ (Y.erase c).erase a := mem_erase.mpr ⟨fun eq => ah (eq ▸ xs),
      mem_erase.mpr ⟨fun eq => miss (eq ▸ xs),xy⟩⟩
    rw [shape, mem_insert,mem_singleton] at h
    have eq := h.resolve_left (fun eq => bh (eq ▸ xs))
    exact mem_union_right _ (mem_filter.mpr ⟨sg,us,eq ▸ xs,by simp [ah,bh]⟩)
  have bound := (card_le_card cover).trans (card_union_le L (M ∪ R))
  have pair := card_union_le M R
  change (through G u).card ≤ _
  omega

theorem residual_price (w : Witness F n c W) (r : Second F c u Y)
    (hk : 4 ≤ Y.card) (hn : 7 ≤ n) (many : 2 ≤ (forced F n c u).card) :
    (residual F c u).card + (triples F).card ≤ n-1 := by
  let D := residual F c u
  let P := forced F n c u
  have few := crooked_three w r hk
  by_cases large : 2 ≤ D.card
  case neg =>
    change D.card + _ ≤ _
    omega
  have sub : D ⊆ F := fun _ h =>
    (mem_crooked.mp (mem_avoids.mp (mem_avoids.mp h).1).1).1
  have inside (S : Block) (hs : S ∈ D) : S ⊆ ((board n).erase c).erase u := by
    obtain ⟨sg,su⟩ := mem_avoids.mp hs
    have sc := (mem_avoids.mp sg).2
    exact fun _ h => mem_erase.mpr ⟨fun eq => su (eq ▸ h),
      mem_erase.mpr ⟨fun eq => sc (eq ▸ h),w.inside (sub hs) h⟩⟩
  obtain ⟨S,hs⟩ := card_pos.mp (show 0 < D.card by omega)
  have actual : AP P := by
    apply ReducedPairs.common_ap (w.good.sub sub) large
      (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many))
    intro z
    exact ⟨fun hz => (mem_filter.mp hz).2,
      fun h => mem_filter.mpr ⟨inside S hs (h S hs),h⟩⟩
  have bill := ReducedPairs.fixed_progression (w.good.sub sub) inside actual many
    (fun T ht _ hz => (mem_filter.mp hz).2 T ht)
    (fun _ h => (mem_crooked.mp (mem_avoids.mp (mem_avoids.mp h).1).1).2)
  have inc : P ⊆ ((board n).erase c).erase u := filter_subset ..
  have room := card_sdiff_add_card_eq_card inc
  have cap := card_le_card (erase_subset u ((board n).erase c))
  rw [card_erase_of_mem w.point,card_board] at cap
  have cheap : (triples F).card ≤ P.card := by
    refine le_trans (card_le_card ?_) (forced_triples w r hk)
    intro T ht
    exact mem_filter.mpr ⟨(mem_crooked.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  change D.card + _ ≤ _
  omega

theorem shared_four (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 4) (high : 5 ≤ W.card) (hn : 7 ≤ n)
    (many : 2 ≤ (forced F n c u).card) :
    (avoidRows F c).card ≤ 4*n-20 ∧ (avoidRows F c).card + (triples F).card ≤ 4*n-16 := by
  let P := forced F n c u
  let G := avoidRows F c
  have ne : P.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) many)
  have xy : lo P < hi P := card_ge_two.mp many
  have cover (S : Block) (hs : S ∈ avoids G u) :
      lo P ∈ S ∧ hi P ∈ S :=
    ⟨(mem_filter.mp (lo_mem ne)).2 S hs,(mem_filter.mp (hi_mem ne)).2 S hs⟩
  have p := CoreDivisors.price_lt w high
  have hit : (through G u).card ≤ 3*n-15 := through_four w r hk high hn
  have price : (avoids G u).card + (triples F).card ≤ n-1 :=
    residual_price w r hk.ge hn many
  have split := split_through G u
  change G.card ≤ _ ∧ G.card + _ ≤ _
  refine ⟨?_,by omega⟩
  by_cases here : u ∈ board n
  · have uv := mem_erase.mpr ⟨r.diff.symm,here⟩
    have xu := (mem_erase.mp (mem_filter.mp (lo_mem ne)).1).1
    have yu := (mem_erase.mp (mem_filter.mp (hi_mem ne)).1).1
    have small : (avoids G u).card ≤ n-4-1 := by
      refine le_trans (card_le_card ?_) (p.one xy.ne uv xu yu)
      intro S hs
      obtain ⟨sg,su⟩ := mem_avoids.mp hs
      exact mem_filter.mpr ⟨sg,(cover S hs).1,(cover S hs).2,by simp [su]⟩
    omega
  have empty : through G u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨sg,su⟩ := mem_through.mp hs
    exact here (w.inside (mem_crooked.mp (mem_avoids.mp sg).1).1 su)
  rw [empty,card_empty] at split
  omega

private theorem low_four (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 4)
    (hn : 92 ≤ n) (hu : n ≤ 299) (low : W.card ≤ UnequalEnd.heightCap n)
    (price : (avoidRows F c).card ≤ 4*n-20) : F.card ≤ szabo n := by
  have rows := partition w r hk.ge
  have small := regular_three w r hk.ge
  have long := UnequalEnd.long_price w
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have mono := Nat.choose_le_choose 2 (Nat.sub_le_sub_left low (n-1))
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  have pairs := pairs_card (board (n-1-UnequalEnd.heightCap n))
  rw [card_pairs,card_board] at pairs
  have test := UnequalEnd.checked hn hu
  unfold UnequalEnd.comparison at test
  have ok := of_decide_eq_true test
  unfold szabo
  omega

/-- The check with the largest graph price continues to work if the
triple allowance is exceeded, provided each extra triple removes a
crooked avoider. -/
theorem transfer (hn : 7 ≤ n) (high : 5 ≤ W.card)
    (price : U ≤ 4*n-20) (joint : U+J ≤ 4*n-16)
    (test : Paid n W.card E (4*n-20) W.card) : Paid n W.card E U J := by
  unfold Paid at test ⊢
  omega

/-- At second minimum four, the two common positions of the residual
family suffice for the existing payment tables. -/
theorem four (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 4)
    (hn : 164 ≤ n) (hu : n ≤ 219) (high : 5 ≤ W.card)
    (many : 2 ≤ (forced F n c u).card) : F.card ≤ szabo n := by
  obtain ⟨price,joint⟩ := shared_four w r hk high (by omega) many
  by_cases low : W.card ≤ 4+(n-92)/12
  · exact low_four w r hk (by omega) (by omega) low price
  have hm : 4+(n-92)/12 < W.card := by omega
  by_contra! big
  have checks : ADWideGraph.Checks n W.card (ADWide.expense n W.card) :=
    ADMidTable.paid hn hu hm (HeightConclusion.height w big)
  have test : Paid n W.card (ADWide.expense n W.card) (4*n-20) W.card := by
    rw [show 4*n-20 = UnequalHigh.lastBound n by unfold UnequalHigh.lastBound; omega]
    exact checks.2.2
  have cost := estimate w (by omega) (by omega) hm
  exact big.not_ge (finish w r hk.ge cost le_rfl le_rfl
    (transfer (by omega) high price joint test))

/-- In particular two distinct triples, regular or crooked, force
the preceding alternative. -/
theorem four_two_triples (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 4)
    (hn : 164 ≤ n) (hu : n ≤ 219) (high : 5 ≤ W.card)
    (two : 2 ≤ (F.filter fun S => S.card = 3).card) : F.card ≤ szabo n :=
  four w r hk hn hu high (two.trans (forced_triples w r hk.ge))

theorem four_pair (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 4)
    (hn : 164 ≤ n) (hu : n ≤ 219) (high : 5 ≤ W.card) (pair : ({c,u} : Block) ∈ F) :
    F.card ≤ szabo n := by
  have none : residual F c u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨sg,su⟩ := mem_avoids.mp hs
    obtain ⟨crook,sc⟩ := mem_avoids.mp sg
    obtain ⟨z,hz,zs⟩ := w.good.hits pair (mem_crooked.mp crook).1 ⟨c,by simp⟩
    rw [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact sc zs
    exact su zs
  have ub : u ∈ (board n).erase c := mem_erase.mpr ⟨r.diff.symm,w.inside pair (by simp)⟩
  apply four w r hk hn hu high
  have eq : forced F n c u = ((board n).erase c).erase u := by
    apply filter_true_of_mem
    intro z _ S hs
    rw [none] at hs
    exact (notMem_empty S hs).elim
  rw [eq,card_erase_of_mem ub,card_erase_of_mem w.point,card_board]
  omega

end
end Conjectures.Erdos272.Middle.HighAvoid
