module

public import LeanNext.StarMixed
public import LeanNext.StarEarly

/-!
paper/tex/pairs.tex, Proposition pairs-pre, (eq:pairs-window) and
(eq:pairs-budget). Alternate positive record test at multiplier 105.
The only mixed steps in this test are among 1 through 6. The later
steps are covered jointly by a bound on the number of visitors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarSix
open Finset WorstPoint PairShape ReserveGrid PairAggregate PairBlockers PairCells
open PairWindow PairPivot StarLeaves StarMixed
open scoped Classical BigOperators
noncomputable section

variable {n m g d k a : ℕ} {c x y P α i j β b : ℤ}
  {F : Family} {W : Block} {B C : Finset ℕ}

/-- The list for the six-step comparison is distinct from the minimal
prime-power obstruction list in the full price comparison. -/
structure EarlyList (g : ℕ) (c x : ℤ) (C : Finset ℕ) : Prop where
  shape : ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ C ⊆ {k,k+1} ∧ (C.Nonempty → k ∈ C)
  possible : ∀ d ∈ C, 2 ≤ d ∧ d ≤ 6 ∧ d ∣ g ∧ ¬ (d:ℤ) ∣ x-c

def indices (n m g : ℕ) (c x P : ℤ) : Finset ℕ :=
  (mixed n m g c x P).filter fun d => d ≤ 6

/-- Excess over the universal through allowance. One can instead
reserve the through cells alone and pay for the visitors in full,
using either a global capacity or a local count of long cells. -/
def Excess (n m d : ℕ) (c y P : ℤ) (C : Finset ℕ) (a : ℕ) : Prop :=
  105 * StarEarly.fee n m d ≤ a ∨
  ∀ α i j β, Feasible m (rightLimit n c d) α i j β (reach P d) →
    i ≤ P / (d:ℤ) → idx c d y ≤ j →
      105 * (longCells m α i j β).card ≤ a ∨
      corrected 105 m d (leftLimit c d) C α i j β (reach P d) ≤
        5 * (pureRate n d : ℤ) + a

def Check (n m g : ℕ) (c x y P : ℤ) : Prop :=
  ∀ C, EarlyList g c x C → ∃ a : ℕ → ℕ,
    (∀ d ∈ indices n m g c x P, Excess n m d c y P C (a d)) ∧
    55*n + 105 * StarEarly.tail n m g + (∑ d ∈ indices n m g c x P, a d) <
      105 * ((n-1)/4 + 1 + StarSaturated.credit m g x y) + 5 * (n-1-m).choose 2

/-- Use the full comparison or the six-step comparison independently
at each record. All remaining hypotheses of this table are arithmetic. -/
def Table (n : ℕ) : Prop :=
  ∀ m g : ℕ, ∀ c x y P : ℤ, ∀ B, StarPositive.Record n m g c x y P B →
    StarPositive.Paid n m g c x y P B ∨ Check n m g c x y P

theorem early_list (marks : Marks F n g c x y) (hk : 2 ≤ k) (hu : k ≤ 6)
    (hs : C ⊆ {k,k+1}) (hne : C.Nonempty → k ∈ C) (ho : Witnessed F c C)
    (hout : C ⊆ StarEarly.outside F c) : EarlyList g c x C := by
  refine ⟨⟨k,hk,hu,hs,hne⟩,?_⟩
  intro d hd
  have h6 := (mem_Icc.mp (mem_filter.mp (hout hd)).1).2
  have h2 : 2 ≤ d := by
    have := hs hd
    rw [mem_insert,mem_singleton] at this
    omega
  obtain ⟨S,hS,dv,hmiss⟩ := ho d hd
  obtain ⟨hsf,ap,_⟩ := mem_regular.mp hS
  have hv := Int.natCast_dvd_natCast.mpr dv
  have hc : c ∉ S := fun hc => hmiss (dvd_trans hv (ap.line.divides hc (lo_mem ap.ne)))
  have havoid := mem_avoids.mpr ⟨hsf,hc⟩
  have hx := (mem_available.mp marks.first).2 S havoid
  refine ⟨h2,h6,dvd_trans dv (marks.step havoid ap.line),?_⟩
  intro hdv
  apply hmiss
  simpa using dvd_add (dvd_trans hv (ap.line.divides hx (lo_mem ap.ne))) hdv

theorem visit_cells (ha : Aligned F c d)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card)
    (hw : ReserveGrid.Window (cells (visitors F c d) c d) α i j β)
    (hb : β ≤ b) : StarNegative.countAt F c d ≤ (longCells m α i j b).card := by
  have hs := short_sub hw (visitor_lengths ha hm)
  rw [StarNegative.countAt,← ha.card_visitors]
  apply card_le_card
  intro e he
  have hl : e ∈ longCells m α i j β :=
    mem_sdiff.mpr ⟨hw.cells he,fun h => (mem_sdiff.mp (hs h)).2 he⟩
  exact long_mono le_rfl le_rfl le_rfl hb hl

theorem paid_by_count (w : Witness F n c W) (hd : 0 < d)
    (h : 105 * StarNegative.countAt F c d ≤ a) : StarEarly.Priced F n c C d a := by
  obtain ⟨R,hR,hr,hcost⟩ := StarEarly.pure_price w C hd
  exact ⟨R,hR,hr,hcost.trans (add_le_add le_rfl (Int.ofNat_le.mpr h))⟩

/-- The active index is genuinely mixed. No through-only alternative
in the full price test is imposed at this index. -/
theorem active_price (w : Witness F n c W)
    (data : StarPositive.Data F n W.card g c x y) (hr : Right F c)
    (hp : Chosen F n W.card c P) (hd : d ∈ StarEarly.active F c) (C : Finset ℕ) :
    d ∈ indices n W.card g c x P ∧
      ∀ a, Excess n W.card d c y P C a → StarEarly.Priced F n c C d a := by
  obtain ⟨hd,ha,hcount⟩ := mem_filter.mp hd
  obtain ⟨hd1,hd6⟩ := mem_Icc.mp hd
  have hv : (visitors F c d).Nonempty := card_pos.mp hcount
  obtain ⟨α,i,j,β,l,r,hw,_,feas,cut,_,_,price⟩ :=
    PairPivot.priced w.good w.inside w.point w.lower hr hp hd1 ha hv (by decide : 100 ≤ 105) C
  obtain ⟨dv,hx,_,_,hy⟩ := visitor_marks data.marks ha hw
  have high := data.grid.high
  have pos := data.grid.positive
  refine ⟨mem_filter.mpr ⟨StarMixed.index (by omega) (by omega) hd1 dv hx feas cut,hd6⟩,?_⟩
  intro a test
  rcases test with h|h
  · exact paid_by_count w hd1 ((Nat.mul_le_mul_left 105 (StarEarly.visit_fee w high hd1)).trans h)
  rcases h _ _ _ _ feas cut hy with cheap|marked
  · have bound := visit_cells ha w.lower hw (le_max_left β (r:ℤ))
    exact paid_by_count w hd1 ((Nat.mul_le_mul_left 105 bound).trans cheap)
  have slot := mixed_slot w.good w.inside w.point hd1 ha hw l r
  refine ⟨_,slot.board,slot.label,?_⟩
  rw [stepPrice,← visitors_roots F c d,Nat.cast_add]
  unfold contribution PairCells.rowsAt at price
  exact price.trans marked

theorem six_bound (w : Witness F n c W)
    (data : StarPositive.Data F n W.card g c x y) (hr : Right F c)
    (hp : Chosen F n W.card c P) (lower : 100 ≤ n) (upper : n ≤ 299)
    (test : Check n W.card g c x y P) : F.card ≤ szabo n := by
  by_contra! big
  obtain ⟨C,k,hk,hu,hs,hne,ho,_,hout,hbad⟩ :=
    StarEarly.six_prices_list w lower upper data.grid.threshold data.saved big
  obtain ⟨a,ha,fee⟩ := test C (early_list data.marks hk hu hs hne ho hout)
  have hsub : StarEarly.active F c ⊆ indices n W.card g c x P :=
    fun _ hd => (active_price w data hr hp hd C).1
  have hsum : (∑ i ∈ StarEarly.active F c, a i) ≤
      ∑ i ∈ indices n W.card g c x P, a i := sum_le_sum_of_subset hsub
  have hineq := hbad a (fun i hd => (active_price w data hr hp hd C).2 _ (ha i (hsub hd)))
  have htail := StarEarly.tail_bound w data.grid.threshold lower upper data.marks
  omega

/-- Retain the actual chosen pivot in a record, so that either price
comparison can be used on the very same parameters. -/
theorem pivot_record (w : Witness F n c W) (data : StarPositive.Data F n W.card g c x y)
    (hp : Chosen F n W.card c P) :
    StarPositive.Record n W.card g c x y P (minimal F c (limit n W.card)) := by
  have starts : Starts F c (c+P) := fun _ hs => (hp.common (avoids_sub _ _ hs)).1
  obtain ⟨T,hT,he⟩ := hp.attained
  have hx : c+P ≤ x := he ▸ lo_le ((mem_available.mp data.marks.first).2 T
    (mem_avoids.mpr ⟨regular_sub _ (mem_avoids.mp hT).1,(mem_avoids.mp hT).2⟩))
  have ho := witnessed F c (limit n W.card)
  have ht := candidate F c (limit n W.card)
  have ok := list_ok data.marks w.inside w.lower starts ho ht
  refine ⟨data.grid,hp.pos,hp.top,hx,ok,?_⟩
  intro full
  obtain ⟨S,hS,hlo,hg⟩ := data.full full
  refine ⟨le_antisymm hx (hlo ▸ starts S hS),?_⟩
  by_cases aligned : Aligned F c g
  · left
    rw [← hlo]
    exact aligned S (mem_byStep.mpr ⟨(mem_avoids.mp hS).1,hg⟩)
  have high := data.grid.high
  exact .inr (unaligned_blocked w.good w.inside w.lower (by omega) aligned)

theorem full_bound (w : Witness F n c W)
    (data : StarPositive.Data F n W.card g c x y) (hr : Right F c)
    (hp : Chosen F n W.card c P)
    (test : StarPositive.Paid n W.card g c x y P (minimal F c (limit n W.card))) :
    F.card ≤ szabo n := by
  have high := data.grid.high
  have starts : Starts F c (c+P) := fun _ hs => (hp.common (avoids_sub _ _ hs)).1
  have ho := witnessed F c (limit n W.card)
  obtain ⟨u,hu,cap,hcap,hcost⟩ := test
  have liveOK := live_aligned w.good w.inside w.lower (by omega)
  obtain ⟨K,hk,hK⟩ := sum_steps data.marks w.good w.inside w.point w.lower hr hp liveOK hu hcap
  have fixed := fixed_le data.marks w.good w.inside w.point w.lower (by omega) starts ho u
  exact budget_suffices w.good w.inside w.point ho hk w.misses data.saved hu
    ((hK.trans (add_le_add fixed le_rfl)).trans_lt hcost)

theorem oriented (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (hr : Right F c)
    (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) : F.card ≤ szabo n := by
  by_contra! big
  obtain ⟨g,x,y,data⟩ := StarPositive.oriented_star_data w star cap upper big
  obtain ⟨d,_,hd,hv⟩ := StarEarly.early_alignment w star.high star.many cap lower upper big
  obtain ⟨P,hp⟩ := choose_pivot w.good w.inside w.lower hr hd hv
  rcases test _ _ _ _ _ _ _ (pivot_record w data hp) with full|six
  · exact big.not_ge (full_bound w data hr hp full)
  exact big.not_ge (six_bound w data hr hp lower upper six)

theorem star_bound (w : Witness F n c W) (star : PairStar F n c W)
    (cap : W.card ≤ 1+n/2) (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w star cap hr lower upper test
  have wr := PivotInside.reflect_witness w
  have many : 2 ≤ (tiny (reflect n F)).card := by
    have sub : tiny (through (reflect n F) (mirror n c)) ⊆ tiny (reflect n F) :=
      fun _ hs => mem_tiny.mpr ⟨through_sub _ _ (mem_tiny.mp hs).1,(mem_tiny.mp hs).2⟩
    refine le_trans ?_ (card_le_card sub)
    rw [PairFlags.tiny_reflect]
    exact star.many
  have high : 3 ≤ (reflected n W).card := by rw [reflected_card]; exact star.high
  have h := oriented wr (star_of_high wr many high) (by rwa [reflected_card]) hr lower upper test
  rwa [reflect_card] at h

theorem pairCase (lower : 100 ≤ n) (upper : n ≤ 299) (test : Table n) :
    MiddleBridge.PairCase n := by
  intro G x u D Y w r _ hk cap
  have many : 2 ≤ (tiny G).card := by
    by_contra! low
    have := TwoPairs.three_le_second w r (by omega)
    omega
  rcases PairShape.classify w many with ⟨i,j,k,ht⟩|star
  · exact TriangleBridge.bound w.good w.inside ht (by omega) (PairBridge.triangle_test n)
  exact star_bound w star cap lower upper test

def Residual (n : ℕ) : Prop := if n < 100 then StarSaturated.Table n else Table n

theorem pairs (lo : 22 ≤ n) (hi : n ≤ 299) (test : Residual n) :
    MiddleBridge.PairCase n := by
  unfold Residual at test
  split at test
  · exact StarSaturated.pairCase lo hi test
  exact pairCase (by omega) hi test

theorem preliminary (lo : 22 ≤ n) (hi : n ≤ 299) (test : Residual n) :
    MiddlePartition.Preliminary n :=
  MiddleBridge.preliminary lo (pairs lo hi test)

theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299)
    (test : Residual n) (triples : MiddleBridge.Triples n) (larger : MiddleBridge.Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed lo hi (pairs lo hi test) triples larger

end
end Conjectures.Erdos272.Middle.StarSix
