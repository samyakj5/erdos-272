module

public import LeanNext.CoverGraph

/-! The one-unit case of pairs.tex, Lemmas lem:pairs-fixed,
lem:pairs-clipped and lem:pairs-size, applied to eq:pairs-M.
The exact price for h = 4 is unconditional. For larger h we remove
private positions and isolate the remaining divisor estimate on
families with several incomparable steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PriceLink
open Finset WorstPoint CoverGraph
open scoped Classical BigOperators
noncomputable section

variable {n k d e : ℕ} {F G H : Family} {x y c u : ℤ} {B Y S T P Q Z : Block}

/-- Occupied positions, including both prescribed points. -/
def occupied (G : Family) : Block := G.biUnion id

theorem row_sub (hs : S ∈ G) : S ⊆ occupied G :=
  fun _ hz => mem_biUnion.mpr ⟨S,hs,hz⟩

/-- The shared positions at the end of the deletion procedure. -/
def Shared (G : Family) : Prop :=
  ∀ S ∈ G, ∀ z ∈ S, ∃ T ∈ G, S ≠ T ∧ z ∈ T

/-- A fixed-pair class with a lower bound on row size. -/
structure ClassData (G : Family) (x y : ℤ) (k : ℕ) : Prop where
  good : Good G
  left : Star G x
  right : Star G y
  ne : x ≠ y
  bad : ∀ S ∈ G, ¬ AP S
  size : ∀ S ∈ G, k ≤ S.card

theorem ClassData.sub (h : ClassData G x y k) (s : H ⊆ G) : ClassData H x y k :=
  ⟨h.good.sub s,h.left.sub s,h.right.sub s,h.ne,
    fun T ht => h.bad T (s ht),fun T ht => h.size T (s ht)⟩

theorem ClassData.flip (h : ClassData G x y k) : ClassData G y x k :=
  ⟨h.good,h.right,h.left,h.ne.symm,h.bad,h.size⟩

/-- The ordinary two-anchor estimate on the actual union, allowing holes. -/
theorem ClassData.fixed (h : ClassData G x y k) (hne : G.Nonempty) :
    G.card + 2 ≤ (occupied G).card := by
  obtain ⟨S,hs⟩ := hne
  have hx := row_sub hs (h.left hs)
  have hy : y ∈ (occupied G).erase x :=
    mem_erase.mpr ⟨h.ne.symm,row_sub hs (h.right hs)⟩
  have off : PairRay.OffBoard G (((occupied G).erase x).erase y) x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hl := PairRay.fixed_off_board h.good h.left h.right h.ne h.bad off
  rw [card_erase_of_mem hy,card_erase_of_mem hx] at hl
  have hp := card_pos.mpr (show G.Nonempty from ⟨S,hs⟩)
  omega

/-- Private positions pay for each deleted row. If a shared family
survives, its excess over the number of occupied positions is at
least as large as that of the starting family. -/
theorem peel (hne : G.Nonempty) (size : ∀ S ∈ G, k ≤ S.card) :
    G.card + k ≤ (occupied G).card + 1 ∨
    ∃ H ⊆ G, H.Nonempty ∧ Shared H ∧
      G.card + (occupied H).card ≤ H.card + (occupied G).card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases shared : Shared G
    · exact Or.inr ⟨G,Subset.rfl,hne,shared,le_rfl⟩
    unfold Shared at shared
    push Not at shared
    obtain ⟨S,hs,z,hz,hpriv⟩ := shared
    have occ : occupied (G.erase S) ⊆ (occupied G).erase z := by
      intro t ht
      obtain ⟨T,ht,hT⟩ := mem_biUnion.mp ht
      obtain ⟨ne,hg⟩ := mem_erase.mp ht
      exact mem_erase.mpr ⟨fun e => hpriv T hg ne.symm (e ▸ hT),row_sub hg hT⟩
    have hle := card_le_card occ
    rw [card_erase_of_mem (row_sub hs hz)] at hle
    have hc := card_erase_of_mem hs
    have hp := card_pos.mpr (show (occupied G).Nonempty from ⟨z,row_sub hs hz⟩)
    by_cases hr : (G.erase S).Nonempty
    · rcases ih (G.erase S) (erase_ssubset hs) hr
          (fun T ht => size T (mem_erase.mp ht).2) with done | ⟨H,sub,hn,hsh,he⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨H,sub.trans (erase_subset ..),hn,hsh,by omega⟩
    have hem := not_nonempty_iff_eq_empty.mp hr
    rw [hem,card_empty] at hc
    have hs' := (size S hs).trans (card_le_card (row_sub hs))
    exact Or.inl (by omega)

/-- A shared crooked row cannot be covered by intersections all of
the same step. -/
theorem ClassData.varied (h : ClassData G x y k) (sh : Shared G) (hs : S ∈ G) :
    ∃ T ∈ G, ∃ P ∈ G, S ≠ T ∧ S ≠ P ∧ step (S ∩ T) < step (S ∩ P) := by
  obtain ⟨T,ht,st,_⟩ := sh S hs x (h.left hs)
  have ex : ∃ P ∈ G, S ≠ P ∧ step (S ∩ P) ≠ step (S ∩ T) := by
    by_contra! same
    apply h.bad S hs
    refine (line_of_centre (h.good hs ht st).line.pos (h.left hs) ?_).ap
    intro z hz _
    obtain ⟨P,hp,sp,hz'⟩ := sh S hs z hz
    have line := (h.good hs hp sp).line
    rw [same P hp sp] at line
    exact ⟨_,inter_subset_left,line,mem_inter.mpr ⟨h.left hs,h.left hp⟩,
      mem_inter.mpr ⟨hz,hz'⟩⟩
  obtain ⟨P,hp,sp,ne⟩ := ex
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨P,hp,T,ht,sp,st,lt⟩
  exact ⟨T,ht,P,hp,st,sp,gt⟩

/-- In a finer progression at most every other term belongs to the
coarser one. Send each shared term except the last to its successor. -/
theorem spacing (lp : Line P d) (lq : Line Q e) (lt : d < e) :
    P.card ≤ 2 * (P \ Q).card + 1 := by
  let A := (P ∩ Q).erase (hi P)
  have sub : A.image (fun z => z + (d : ℤ)) ⊆ P \ Q := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    obtain ⟨hp,hq⟩ := mem_inter.mp hz
    refine mem_sdiff.mpr ⟨lp.next hp (hi_mem lp.ne) (lt_of_le_of_ne (le_hi hp) ne),?_⟩
    intro hq'
    have pos := lp.pos
    have := lq.sep hq hq' (by omega)
    omega
  have hc := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ he => add_right_cancel he)] at hc
  have ha : (P ∩ Q).card ≤ A.card + 1 := by
    have sub' : P ∩ Q ⊆ insert (hi P) A := by
      intro z hz
      by_cases ne : z = hi P
      · exact mem_insert.mpr (.inl ne)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ne,hz⟩))
    exact (card_le_card sub').trans (card_insert_le ..)
  have hsum : (P \ Q).card + (P ∩ Q).card = P.card := by
    have eq : P \ (P ∩ Q) = P \ Q := by
      ext z
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,fun q => h.2 ⟨h.1,q⟩⟩,fun h => ⟨h.1,fun q => h.2 q.2⟩⟩
    rw [← eq,card_sdiff_add_card_eq_card inter_subset_left]
  omega

/-- Equation eq:pairs-volume, in a form retaining the size of each row. -/
theorem ClassData.volume_row (h : ClassData G x y k) (sh : Shared G) (hs : S ∈ G) :
    3*k + S.card ≤ 3*(occupied G).card + 1 := by
  obtain ⟨T,ht,P,hp,st,sp,lt⟩ := h.varied sh hs
  have gap := spacing (h.good hs ht st).line (h.good hs hp sp).line lt
  have both : ((S ∩ T) \ (S ∩ P)).card + (S ∩ P).card ≤ S.card := by
    rw [← card_union_of_disjoint (show Disjoint ((S ∩ T) \ (S ∩ P)) (S ∩ P) from
      disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hm).2 hn)]
    exact card_le_card (union_subset (fun _ hz => (mem_inter.mp (mem_sdiff.mp hz).1).1)
      inter_subset_left)
  have cap (U : Block) (hu : U ∈ G) :
      S.card + k ≤ (occupied G).card + (S ∩ U).card := by
    have hn := h.size U hu
    have hb := card_le_card (union_subset (row_sub hs) (row_sub hu))
    have he := card_union_add_card_inter S U
    omega
  have ht' := cap T ht
  have hp' := cap P hp
  omega

theorem ClassData.volume (h : ClassData G x y k) (sh : Shared G) (ne : G.Nonempty) :
    k + (k+1)/3 ≤ (occupied G).card := by
  obtain ⟨S,hs⟩ := ne
  have := h.volume_row sh hs
  have hl := h.size S hs
  omega

/-- A residual class of the clipped argument has at least three rows. -/
theorem ClassData.three (h : ClassData G x y k) (sh : Shared G) (ne : G.Nonempty) :
    3 ≤ G.card := by
  obtain ⟨S,hs⟩ := ne
  obtain ⟨T,ht,P,hp,st,sp,lt⟩ := h.varied sh hs
  have tp : T ≠ P := by
    rintro rfl
    exact lt_irrefl _ lt
  have sub : ({S,T,P} : Family) ⊆ G :=
    insert_subset hs (insert_subset ht (singleton_subset_iff.mpr hp))
  have hc : ({S,T,P} : Family).card = 3 := by simp [st,sp,tp]
  exact hc.ge.trans (card_le_card sub)

/-- Two incomparable divisors of the gap, among the finest steps
actually joining the anchors in the rows. -/
def Incomparable (G : Family) (x y : ℤ) : Prop :=
  ∃ S ∈ G, ∃ T ∈ G, ∃ d e, leastJoin S x y d ∧ leastJoin T x y e ∧
    ¬ d ∣ e ∧ ¬ e ∣ d

theorem ClassData.incomparable (h : ClassData G x y k) (sh : Shared G) (ne : G.Nonempty) :
    Incomparable G x y := by
  let f := fun S : Block => if hm : S ∈ G then
    (leastJoin.exists_of_mem (h.left hm) (h.right hm)).choose else 0
  have spec (T : Block) (ht : T ∈ G) : leastJoin T x y (f T) := by
    unfold f
    rw [dite_eq_left ht]
    exact (leastJoin.exists_of_mem (h.left ht) (h.right ht)).choose_spec
  obtain ⟨S,hs,hmax⟩ := exists_max_image G f ne
  have hs' := spec S hs
  obtain ⟨z,hz,hbad⟩ := hs'.private_point (h.bad S hs)
  obtain ⟨T,ht,st,hz'⟩ := sh S hs z hz
  have ht' := spec T ht
  have nd : ¬ f T ∣ f S := by
    intro dvd
    have hu := PairRay.subray ht'.1 dvd hs'.1.dvd (PairRay.join_pos hs'.1)
    obtain ⟨e,he⟩ := h.good hs ht st
    have hx : x ∈ S ∩ T := mem_inter.mpr ⟨h.left hs,h.left ht⟩
    have hy : y ∈ S ∩ T := mem_inter.mpr ⟨h.right hs,h.right ht⟩
    have lower := hs'.2 e ⟨_,inter_subset_left,he,hx,hy⟩
    have eq := hs'.1.forces hx hy h.ne lower he hu rfl
    subst e
    exact hbad ⟨_,inter_subset_left,he,hx,mem_inter.mpr ⟨hz,hz'⟩⟩
  refine ⟨S,hs,T,ht,f S,f T,hs',ht',?_,nd⟩
  intro dvd
  have eq := le_antisymm (Nat.le_of_dvd (PairRay.join_pos ht'.1) dvd) (hmax T ht)
  exact nd (dvd_of_eq eq.symm)

/-- For a chain of divisors there is no residual class. This applies
to gaps one and prime powers, independently of the board size. -/
theorem ClassData.chain (h : ClassData G x y k) (ne : G.Nonempty)
    (ordered : ∀ d e : ℕ, d ∣ (y-x).natAbs → e ∣ (y-x).natAbs → d ∣ e ∨ e ∣ d) :
    G.card + k ≤ (occupied G).card + 1 := by
  rcases peel ne h.size with ok | ⟨H,sub,hn,sh,_⟩
  · exact ok
  obtain ⟨_,_,_,_,d,e,hd,he,nd,ne'⟩ := (h.sub sub).incomparable sh hn
  exact ((ordered d e hd.1.dvd he.1.dvd).elim nd ne').elim

/-- The exact aggregate of the anchored order and exterior charges
from the existing fixed-pair argument. -/
def debit (G : Family) (x y : ℤ) : ℕ :=
  ∑ u ∈ PairRay.orders G x y, ((PairRay.charges u).card + 2*u.primeFactors.card)

def credit (G : Family) (x y : ℤ) : ℕ :=
  2 * (PairRay.levels (PairRay.orders G x y) (y-x).natAbs).card +
    ∑ u ∈ PairRay.orders G x y, u.totient

/-- Surplus interior positions and the side savings pay towards
the improved price before any clipped divisor calculation is needed. -/
theorem ClassData.balance (h : ClassData G x y k) (lt : x < y)
    (sh : Shared G) (ne : G.Nonempty) :
    G.card + 2 + credit G x y ≤ (occupied G).card + debit G x y := by
  have hbad (S : Block) (hs : S ∈ G) : ¬ AP (PairRay.reach S x y) := by
    have eq : PairRay.reach S x y = S := by
      unfold PairRay.reach
      apply filter_true_of_mem
      intro z hz
      obtain ⟨T,ht,st,hzt⟩ := sh S hs z hz
      exact ⟨S ∩ T,inter_subset_left,h.good hs ht st,mem_inter.mpr ⟨h.left hs,h.left ht⟩,
        mem_inter.mpr ⟨h.right hs,h.right ht⟩,mem_inter.mpr ⟨hz,hzt⟩⟩
    rw [eq]
    exact h.bad S hs
  let W := ((occupied G).erase x).erase y
  have hw : PairRay.OffBoard G W x y :=
    fun T ht z hz zx zy => mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,row_sub ht hz⟩⟩
  have hi : ∑ u ∈ PairRay.orders G x y, u.totient ≤ (PairRay.interior W x y).card :=
    PairRay.interior_count lt hw
  have hr := PairRay.row_cost h.good h.left h.right lt hw hbad
  have ht := PairRay.count_regions W lt
  obtain ⟨S,hs⟩ := ne
  have hx := row_sub hs (h.left hs)
  have hy : y ∈ (occupied G).erase x := mem_erase.mpr ⟨h.ne.symm,row_sub hs (h.right hs)⟩
  have hn := card_pos.mpr (show ((occupied G).erase x).Nonempty from ⟨y,hy⟩)
  have hwc : W.card + 2 = (occupied G).card := by
    unfold W
    rw [card_erase_of_mem hy,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hn
    omega
  unfold debit credit
  omega

/-- The residual estimate needed only after peeling. The ambient
board is padded to N, while the count uses the actual occupied points.
All the inequalities in the premises are necessary for a residual class
to need an estimate sharper than the fixed-pair argument. -/
def CoreCheck (N k bonus : ℕ) : Prop :=
  ∀ (H : Family) (x y : ℤ), x < y → Inside N H → ClassData H x y k →
    Shared H → 3 ≤ H.card → Incomparable H x y →
    k + (k+1)/3 ≤ (occupied H).card →
    (∀ S ∈ H, 3*k + S.card ≤ 3*(occupied H).card + 1) →
    credit H x y + 3 + bonus < debit H x y + k →
    H.card + k ≤ (occupied H).card + 1 + bonus

/-- The only remaining input has no private positions, and the
exterior exclusions have disappeared from its statement. -/
theorem ClassData.clipped {N bonus : ℕ} (h : ClassData G x y k)
    (lt : x < y) (inside : Inside N G) (ne : G.Nonempty)
    (check : CoreCheck N k bonus) :
    G.card + k ≤ (occupied G).card + 1 + bonus := by
  rcases peel ne h.size with ok | ⟨H,sub,hn,sh,excess⟩
  · omega
  have hh := h.sub sub
  have bal := hh.balance lt sh hn
  by_cases tight : credit H x y + 3 + bonus < debit H x y + k
  · have := check H x y lt (inside.sub sub) hh sh (hh.three sh hn)
      (hh.incomparable sh hn) (hh.volume sh hn) (fun _ hs => hh.volume_row sh hs) tight
    omega
  omega

/-- A nonempty class only needs the ordinary fixed-pair lemma if
the target leaves room for two uncharged anchor positions. -/
theorem easy_check {N bonus : ℕ} (hk : k ≤ 3 + bonus) : CoreCheck N k bonus := by
  intro H x y _ _ data _ h3 _ _ _ _
  have := data.fixed (card_pos.mp (by omega))
  omega

theorem row_data (w : Witness F n c B) (hk : k ≤ B.card) (xy : x ≠ y) (Z : Block) :
    ClassData (rows (avoidRows F c) x y Z) x y k := by
  have sub : rows (avoidRows F c) x y Z ⊆ F := by
    intro S hs
    exact (mem_crooked.mp (mem_avoids.mp (mem_filter.mp hs).1).1).1
  refine ⟨w.good.sub sub,fun _ hs => (mem_filter.mp hs).2.1,
    fun _ hs => (mem_filter.mp hs).2.2.1,xy,?_,?_⟩
  · intro S hs
    exact (mem_crooked.mp (mem_avoids.mp (mem_filter.mp hs).1).1).2
  intro S hs
  exact hk.trans (w.lower S (mem_avoids.mpr
    ⟨sub hs,(mem_avoids.mp (mem_filter.mp hs).1).2⟩))

/-- Only n−1−|Z| positions are available, including the two anchors. -/
theorem row_space (w : Witness F n c B) (hz : Z ⊆ (board n).erase c) :
    (occupied (rows (avoidRows F c) x y Z)).card + Z.card ≤ n - 1 := by
  have sub : occupied (rows (avoidRows F c) x y Z) ⊆ (board n).erase c \ Z := by
    intro z hz'
    obtain ⟨S,hs,hzS⟩ := mem_biUnion.mp hz'
    obtain ⟨ht,_,_,exc⟩ := mem_filter.mp hs
    obtain ⟨hf,hc⟩ := mem_avoids.mp ht
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => hc (eq ▸ hzS),
      w.inside (mem_crooked.mp hf).1 hzS⟩,fun hin => exc z hin hzS⟩
  have h := Nat.add_le_add_right (card_le_card sub) Z.card
  rw [card_sdiff_add_card_eq_card hz,card_erase_of_mem w.point,card_board] at h
  exact h

/-- On a gap with divisors ordered by divisibility the stronger price
n−h holds for every set of exclusions, without a residual calculation. -/
theorem chain_bound (w : Witness F n c B) (xy : x ≠ y)
    (hz : Z ⊆ (board n).erase c)
    (ordered : ∀ d e : ℕ, d ∣ (y-x).natAbs → e ∣ (y-x).natAbs → d ∣ e ∨ e ∣ d) :
    (rows (avoidRows F c) x y Z).card ≤ n - B.card - Z.card := by
  by_cases ne : (rows (avoidRows F c) x y Z).Nonempty
  · have h := (row_data w le_rfl xy Z).chain ne ordered
    have size := row_space (x := x) (y := y) w hz
    have hn := mem_board.mp w.point
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

/-- Assemble the graph input for any upper board N and lower size k. -/
theorem price_of_check {N bonus : ℕ} (w : Witness F n c B) (hk : k ≤ B.card)
    (pad : n ≤ N) (check : CoreCheck N k bonus) :
    Price ((board n).erase c) (avoidRows F c) (n - k + bonus) := by
  intro x y xy Z hz _ _ _
  let G := rows (avoidRows F c) x y Z
  by_cases ne : G.Nonempty
  · have data := row_data w hk xy Z
    have inside : Inside N G := by
      intro S hs z hzt
      have hf := (mem_crooked.mp (mem_avoids.mp (mem_filter.mp hs).1).1).1
      have := mem_board.mp (w.inside hf hzt)
      exact mem_board.mpr (by omega)
    have bound : G.card + k ≤ (occupied G).card + 1 + bonus := by
      rcases lt_or_gt_of_ne xy with lt | gt
      · exact data.clipped lt inside ne check
      exact data.flip.clipped gt inside ne check
    have hs : (occupied G).card + Z.card ≤ n - 1 := row_space w hz
    have hn := mem_board.mp w.point
    change G.card ≤ n - k + bonus - Z.card
    omega
  change G.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

/-- An unconditional price valid at every height in the graph case. -/
theorem universal_price (w : Witness F n c B) (high : 3 ≤ B.card) :
    Price ((board n).erase c) (avoidRows F c) (n - 3) :=
  price_of_check w high le_rfl (easy_check (bonus := 0) (by decide))

/-- The full piecewise price at height four, with no divisor input. -/
theorem price_four (w : Witness F n c B) (height : B.card = 4) :
    Price ((board n).erase c) (avoidRows F c) (price n B.card) := by
  unfold price
  have test : B.card ≤ (if n ≤ 60 then 6 else 28) := by split <;> omega
  rw [ite_eq_left test]
  exact price_of_check w le_rfl le_rfl (easy_check (by omega))

/-- Transfer the small and large board calculations to eq:pairs-M.
Only the residual class at the actual height is required. -/
theorem price_link (w : Witness F n c B) (hn : n ≤ 299) (high : 3 < B.card)
    (check : 5 ≤ B.card →
      CoreCheck (if n ≤ 60 then 60 else 299) B.card
        (if B.card ≤ (if n ≤ 60 then 6 else 28) then 1 else 0)) :
    Price ((board n).erase c) (avoidRows F c) (price n B.card) := by
  by_cases he : B.card = 4
  · exact price_four w he
  have pad : n ≤ (if n ≤ 60 then 60 else 299) := by split <;> omega
  exact price_of_check w le_rfl pad (check (by omega))

/-- The actual h=4 graph conclusions, without any local price hypothesis. -/
theorem height_four (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (height : B.card = 4) (hn : 5 ≤ n) :
    (avoidRows F c).card ≤ 4*(n-3) - 4 ∧
      (3*(n-3) - 2 < (avoidRows F c).card →
        Matching (adj F n c) ∧ (triples F).card ≤ 4) := by
  have h := bounds w r hk (by omega) (universal_price w (by omega)) (by omega)
  rw [height] at h
  exact h

end
end Conjectures.Erdos272.Middle.PriceLink
