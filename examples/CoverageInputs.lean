import LeanNext
import ReleaseRanges

/- Necessary conditions on an actual counterexample on boards 22 through 299.
   There are no assumed bounds on an unfinished part of the middle range here.
   The final partition routes a family to a comparison. It does not discharge
   the inequality for that comparison. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Conjectures.Erdos272.Middle.PublicCoverage
open Finset WorstPoint MiddlePartition WitnessSplit ReleaseRanges

variable {n a i j l : ℕ} {F : Family} {u : ℤ} {B Y : Block}

/-- Discharge the pair hypothesis of the original partition. -/
theorem preliminary (lo : 22 ≤ n) (hi : n ≤ 299) : Preliminary n :=
  MiddleBridge.preliminary lo (StarExtraJoin.pairs lo hi)

/-- Before reflection, both successive minima are attained on the board.
    The first inequality on tiny rows also excludes two distinct pairs. -/
theorem necessary (lo : 22 ≤ n) (hi : n ≤ 299) (hf : Good F) (hb : Inside n F)
    (bad : szabo n < F.card) :
    (¬ ∃ x, Star F x) ∧ (tiny F).card ≤ 1 ∧
    ∃ c D v Z, Witness F n c D ∧ Second F c v Z ∧ v ∈ board n ∧
      3 ≤ Z.card ∧ Z.card ≤ D.card ∧ D.card ≤ 1 + n/2 := by
  have hs : ¬ ∃ x, Star F x := by
    rintro ⟨x,hx⟩
    exact bad.not_ge (sharp_star_bound hf hb hx)
  have hm : 2 ≤ F.card := by
    unfold szabo base at bad
    omega
  obtain ⟨c,D,w⟩ := exists_witness hf hb (by omega) hm hs
  obtain ⟨v,hv,Z,r,_,ord⟩ := MiddleGoal.second_on_board w (by omega)
  obtain ⟨one,cap⟩ := preliminary lo hi w bad
  exact ⟨hs,one,c,D,v,Z,w,r,hv,TwoPairs.three_le_second w r one,ord,cap⟩

/-- For fixed witnesses the three labels are mutually exclusive. -/
theorem unique_label (hk : 4 ≤ Y.card) (p : Alternative F Y j)
    (q : Alternative F Y l) : j = l := by
  have no13 (first : First F Y.card) (floor : NoShort F Y.card)
      (ext : NoSplit F Y.card) : False := by
    rcases first with ⟨S,hs,sm⟩ | ⟨S,hs,T,ht,ne,lb,ub⟩
    · exact sm.not_ge (floor S hs)
    rcases ext S hs T ht ne with e | e <;> omega
  have no12 (first : First F Y.card) (single : Single F Y.card) : False :=
    no13 first single.1 (fun S hs T ht ne => .inl (single.2 S hs T ht ne))
  have no23 (single : Single F Y.card) (cluster : Clustered F Y.card) : False := by
    obtain ⟨S,hs,T,ht,ne,top⟩ := cluster.2.2
    have := single.2 S hs T ht ne
    omega
  rcases p with ⟨x,f⟩ | ⟨x,s,_⟩ | ⟨x,c⟩ <;>
    rcases q with ⟨y,g⟩ | ⟨y,t,_⟩ | ⟨y,d⟩
  · exact x.trans y.symm
  · exact (no12 f t).elim
  · exact (no13 f d.1 d.2.1).elim
  · exact (no12 g s).elim
  · exact x.trans y.symm
  · exact (no23 s d).elim
  · exact (no13 g c.1 c.2.1).elim
  · exact (no23 t c).elim
  · exact x.trans y.symm

/-- Additional proven cutoffs, distinct from the full targets in Section 6. -/
def Filters (n k h : ℕ) : Prop :=
  100 ≤ n → ReducedMiddle.allowed n k h = true ∧
    k < FixedBridge15Top.threshold n ∧ h < LargeHeightLabelFastComplete.limit k

theorem filters (d : MiddlePartition.Frame n F a i u B Y) (bad : szabo n < F.card)
    (hk : 4 ≤ Y.card) : Filters n Y.card B.card := by
  intro lo
  have r := HundredReduction.necessary d lo hk bad
  have prev := HundredWindow.required d lo r bad
  refine ⟨ReducedMiddle.required d lo prev bad, ?_, ?_⟩
  · exact lt_of_not_ge fun z => bad.not_ge
      (FixedBridge15Top.bound d.first d.second lo d.hi z)
  · exact lt_of_not_ge fun z => bad.not_ge
      (LargeHeightLabelFastComplete.uniform d.first d.second lo d.hi hk z d.hUpper)

/-- Every surviving triple case is below 82. For larger second minima retain
    both the witness label and the actual comparison to be applied. -/
def Selected (n : ℕ) (F : Family) (B Y : Block) : Prop :=
  (Y.card = 3 ∧ n < 82 ∧ Three n B.card) ∨
  (4 ≤ Y.card ∧
    (∃! j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ Alternative F Y j ∧ Incidence n F B Y j) ∧
    Filters n Y.card B.card ∧
    (High n Y.card B.card ∨ Large n Y.card B.card ∨
      Four n Y.card B.card ∨ FiveSix n Y.card B.card))

theorem selected (d : MiddlePartition.Frame n F a i u B Y)
    (bad : szabo n < F.card) : Selected n F B Y := by
  have lb := d.kLower
  by_cases eq : Y.card = 3
  · exact .inl ⟨eq, lt_of_not_ge fun lo => bad.not_ge
      (ADJointLowerEnd.bound d.first d.second eq lo d.hi),
      ReleaseRanges.triples d.lo d.hi (lb.trans d.ordered)⟩
  have hk : 4 ≤ Y.card := by omega
  obtain ⟨b,ll,hh,alt⟩ := choose_alternative d.first d.second
  refine .inr ⟨hk, ⟨b, ⟨ll,hh,alt,incidence d.first d.second hk alt⟩,
    fun _ e => unique_label hk e.2.2.1 alt⟩, filters d bad hk, ?_⟩
  by_cases high : High n Y.card B.card
  · exact .inl high
  by_cases large : Large n Y.card B.card
  · exact .inr (.inl large)
  exact .inr (.inr ((ReleaseRanges.complement d.lo d.hi hk d.hUpper).mp
    (fun z => z.elim high large)))

/-- A counterexample, after at most one reflection of the entire family,
    has a pivot and an ordered frame and reaches a listed part of Section 9.
    The upper bounds in these parts are separate mathematical obligations. -/
theorem counterexample (lo : 22 ≤ n) (hi : n ≤ 299) (hf : Good F) (hb : Inside n F)
    (bad : szabo n < F.card) :
    ∃ G b p v D Z, (G = F ∨ G = reflect n F) ∧ G.card = F.card ∧
      MiddlePartition.Frame n G b p v D Z ∧ Selected n G D Z := by
  obtain ⟨_,_,c,D,v,Z,w,r,hv,_,_,_⟩ := necessary lo hi hf hb bad
  have run {G : Family} {b p : ℕ} {x : ℤ} {W T : Block}
      (same : G = F ∨ G = reflect n F) (card : G.card = F.card)
      (hw : Witness G n ((b : ℤ) + 1) W) (hr : Second G ((b : ℤ) + 1) x T)
      (hx : x ∈ board n) (h₁ : b < n) (h₂ : p < n) (hP : Pivot G ((p : ℤ) + 1))
      (ho : Oriented n T.card b p) :
      ∃ A a' i' u' B' Y', (A = F ∨ A = reflect n F) ∧ A.card = F.card ∧
        MiddlePartition.Frame n A a' i' u' B' Y' ∧ Selected n A B' Y' := by
    have excess : szabo n < G.card := by rwa [card]
    obtain ⟨one,cap⟩ := preliminary lo hi hw excess
    have d : MiddlePartition.Frame n G b p x W T :=
      ⟨lo,hi,hw,hr,hx,h₁,h₂,hP,ho,one,TwoPairs.three_le_second hw hr one,
        second_le hw hr,cap⟩
    exact ⟨G,b,p,x,W,T,same,card,d,selected d excess⟩
  obtain ⟨p,hp,hP⟩ := PivotInside.exists_index w.good w.inside w.many
  obtain ⟨cl,ch⟩ := mem_board.mp w.point
  let b := (c - 1).toNat
  have h₁ : b < n := by unfold b; omega
  rcases orientation (k := Z.card) h₁ hp with orient | orient
  · have he : (b : ℤ) + 1 = c := by unfold b; omega
    exact run (G := F) (b := b) (p := p) (x := v) (W := D) (T := Z) (.inl rfl) rfl
      (by rwa [he]) (by rwa [he]) hv h₁ hp hP orient
  have he : ((n - 1 - b : ℕ) : ℤ) + 1 = mirror n c := by
    unfold b mirror
    omega
  exact run (G := reflect n F) (b := n - 1 - b) (p := n - 1 - p) (x := mirror n v)
    (W := reflected n D) (T := reflected n Z) (.inr rfl) (reflect_card n F)
    (by rw [he]; exact PivotInside.reflect_witness w)
    (by rw [he]; exact PivotInside.reflect_second r n)
    (mirror_board.mpr hv) (by omega) (by omega)
    (PivotInside.reflect_index w.good w.many hp hP) (by rwa [reflected_card])

end Conjectures.Erdos272.Middle.PublicCoverage
