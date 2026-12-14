module

public import Conjectures.Erdos272.CragPrice

/-! Complementary necessary conditions on the number of crooked rows avoiding the chosen point. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {F A G : Family} {n N M k H m v L P Δ α β j i t q u b D R U : ℕ}
variable {c x a : ℤ} {B Y : Block}

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def small (k m : ℕ) := if k ≤ 2 then m else 1

/-- L is the regular credit shifted by one unit, so the bound also works when the credit is negative. -/
abbrev Checks (n k m v L P b : ℕ) : Prop :=
  unit*(regularCap n k + 4*((n-1).choose 2 + small k m)) + 4*L*n^2 ≤
      4*unit*(szabo n + (n-1-m).choose 2 + n^2) ∧
  unit*(92*((n-1).choose 2 + small k m) + bill n v) + 4*P*n^2 ≤
      unit*(92*szabo n + 12*(n-1-m).choose 2 + (n+1)^2) ∧
  b*n^2 + unit*(n+(n-1-m).choose 2) ≤ unit*(n-1).choose 2

def verify (N k m v L P b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (Checks (N+i) k m v L P b) && verify N k m v L P b i

theorem verify_sound (h : verify N k m v L P b j = true) (hn : N ≤ n) (hu : n < N+j) :
    Checks n k m v L P b := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [verify,Bool.and_eq_true] at h
    by_cases hr : n = N+j
    · subst n; exact of_decide_eq_true h.1
    exact ih h.2 (by omega)

/-- Both necessary conditions hold at once for a putative counterexample. -/
structure Needs (n D U L P g : ℕ) : Prop where
  regular : 4*L*n^2 + 4*(g*n^2) + D*unit < 4*unit*(U+n^2)
  joint : 4*P*n^2 + 12*(g*n^2) < 92*unit*U + D*unit

theorem short (w : Witness F n c B) (r : Second F c x Y) (_hk : Y.card ≤ B.card) :
    (crooked (through F c)).card ≤ n + (through (mainRows F Y.card) c).card := by
  let E := (crooked (through F c)).filter (fun S => S.card < Y.card)
  have sub : E ⊆ through F c := (filter_subset ..).trans (filter_subset ..)
  have sf := sub.trans (through_sub F c)
  have hx : Star E x := by
    intro S hS
    by_contra hv
    exact (mem_filter.mp hS).2.not_ge (r.lower S (mem_avoids.mpr ⟨sf hS,hv⟩))
  have hu : Star E c := fun _ hS => (mem_through.mp (sub hS)).2
  have he : E.card ≤ n := by
    by_cases hz : E.Nonempty
    · have := PairRay.fixed_pair (w.good.sub sf) (w.inside.sub sf) hu hx r.diff
        (fun _ hS => (mem_crooked.mp (mem_filter.mp hS).1).2) hz
      omega
    simp [not_nonempty_iff_eq_empty.mp hz]
  apply le_trans _ (Nat.add_le_add_right he _)
  apply count_union
  intro S hS
  by_cases hw : S.card < Y.card
  · exact .inl (mem_filter.mpr ⟨hS,hw⟩)
  have ⟨ht,hi⟩ := mem_crooked.mp hS
  have ⟨hF,hc⟩ := mem_through.mp ht
  exact .inr (mem_through.mpr ⟨mem_filter.mpr ⟨mem_crooked.mpr ⟨hF,hi⟩,by omega⟩,hc⟩)

theorem forced {g : ℕ} (w : Witness F n c B) (r : Second F c x Y)
    (hl : 300 ≤ n) (hu : n ≤ 368) (hv : 9 ≤ v) (hB : v ≤ B.card)
    (hm : B.card ≤ m) (hn : m ≤ n) (hy : 2 ≤ k) (hk : k ≤ Y.card)
    (hs : Y.card ≤ B.card) (hp : Checks n k m v L P b) (hbad : szabo n < F.card)
    (hx : g = 0 ∨ (through (mainRows F Y.card) c).card*unit + g*n^2 ≤ b*n^2) :
    Needs n (deficit n (ordinary F)) (gaps F c).card L P g := by
  have h₁ := w.divide
  have h₂ : (tiny F).card ≤ small k m := by
    unfold small
    split
    · exact (w.tiny_large (by omega)).trans hm
    exact r.hit_pair_tiny w hs (by omega)
  have h₃ := r.regular_cap w hy hk hs
  have h₄ := PairRay.rooted w.good w.inside w.point w.misses
  have h₅ := Nat.choose_le_choose 2 (show n-1-m ≤ n-1-B.card by omega)
  have h₆ := trimmed w hl hu hv hB (by omega)
  obtain ⟨a,l⟩ := w.data
  have h₇ := l.atlas.eq
  obtain ⟨ha,hb,hg⟩ := hp
  have hr : unit*(crooked (through F c)).card + unit*(n-1-m).choose 2 + g*n^2 ≤ unit*(n-1).choose 2 := by
    rcases hx with rfl|hx
    · unfold unit; omega
    have := short w r hs
    unfold unit at *
    omega
  unfold unit at ha hb hr
  constructor <;> unfold unit <;> omega

end Crag
end
end Conjectures.Erdos272

