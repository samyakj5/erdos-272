module

public import Conjectures.Erdos272.AcornBridge
public import Conjectures.Erdos272.LagoonSmall

/-!
A direct sufficient condition for the two smallest remaining witness
sizes in paper/tex/coverage.tex, using the witness split in paper/tex/outer.tex
and the first bound of Proposition four:182 in paper/tex/four.tex.
A single numerical inequality covers all heights up to a prescribed H.
No geometric alternatives or witness configurations are enumerated.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ReuseOuter
open Finset WorstPoint
open scoped Classical
noncomputable section

variable {n k H j L d : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

/-- At equality of the two witness sizes use the two-witness estimate.
At strict inequality use the rooted pair difference and the separate
bound on crooked avoiders of the first point. -/
def allowance (n k H : ℕ) : ℕ :=
  (k-1)^2*n + max (k*n) ((n-1).choose 2 - (n-1-H).choose 2)

theorem crooked_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (hn : 2*Y.card ≤ n) (hh : B.card ≤ H) :
    (crooked F).card ≤ allowance n Y.card H := by
  unfold allowance
  rcases eq_or_lt_of_le hk with he | hl
  · have bound := r.lagoon_count w hk (by omega) hn
    rw [← he,add_mul] at bound
    exact bound.trans (Nat.add_le_add_left (le_max_left ..) _)
  have splitRows : (crooked F).card ≤ (crooked (through F c)).card + (gaps F c).card := by
    apply count_union
    intro S hs
    obtain ⟨hS,bad⟩ := mem_crooked.mp hs
    by_cases hit : c ∈ S
    · exact .inl (mem_crooked.mpr ⟨mem_through.mpr ⟨hS,hit⟩,bad⟩)
    exact .inr (mem_crooked.mpr ⟨mem_avoids.mpr ⟨hS,hit⟩,bad⟩)
  have away := r.small_away w hl
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have mono := Nat.choose_le_choose 2 (show n-1-H ≤ n-1-B.card by omega)
  have paid : (crooked (through F c)).card ≤
      (n-1).choose 2 - (n-1-H).choose 2 := by omega
  rw [add_comm ((Y.card-1)^2*n)]
  exact splitRows.trans (Nat.add_le_add (paid.trans (le_max_right ..)) away)

/-- The regular allowance is expressed in quarter units. -/
abbrev Fits (n k H : ℕ) : Prop :=
  regularCap n k + 4*(1 + allowance n k H) ≤ 4*szabo n

theorem of_fits (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card ≤ B.card) (h3 : 3 ≤ Y.card) (hn : 2*Y.card ≤ n)
    (hh : B.card ≤ H) (fit : Fits n Y.card H) : F.card ≤ szabo n := by
  have tinyRows := r.hit_pair_tiny w hk h3
  have regularRows := r.regular_cap w (show 2 ≤ Y.card by omega) le_rfl hk
  have crookedRows := crooked_bound w r hk hn hh
  have allRows := split_regular F
  unfold Fits at fit
  omega

def pairCount (t : ℕ) : ℕ := t*(t-1)/2

/-- Use the closed form of the binomial coefficient for kernel evaluation. -/
def check (n k H : ℕ) : Bool :=
  decide (regularCap n k + 4*(1 + ((k-1)^2*n +
      max (k*n) (pairCount (n-1) - pairCount (n-1-H)))) ≤
    4*(pairCount n + 1 + (n-1)/4))

theorem check_sound (h : check n k H = true) : Fits n k H := by
  unfold check at h
  simp only [Fits,allowance,szabo,base,Nat.choose_two_right]
  exact of_decide_eq_true h

/-- Only one height per board needs checking, even for ties. -/
def checks (k d L : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => let t := L+i
           check t k (t/10-d) && checks k d L i

theorem fits_of_checks (hc : checks k d L j = true) (lo : L ≤ n) (hi : n < L+j) :
    Fits n k (n/10-d) := by
  induction j with
  | zero => omega
  | succ i ih =>
    simp only [checks,Bool.and_eq_true] at hc
    by_cases he : n = L+i
    · subst n
      exact check_sound hc.1
    exact ih hc.2 (by omega)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
theorem checks_four : checks 4 14 182 118 = true := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
theorem checks_five : checks 5 20 250 50 = true := by decide +kernel

theorem four (w : Witness F n c B) (r : Second F c u Y)
    (lo : 182 ≤ n) (hi : n ≤ 299) (hk : Y.card ≤ B.card)
    (hy : Y.card = 4) (hh : B.card ≤ n/10-14) : F.card ≤ szabo n := by
  apply of_fits w r hk (by omega) (by omega) hh
  rw [hy]
  exact fits_of_checks checks_four lo (by omega)

theorem five (w : Witness F n c B) (r : Second F c u Y)
    (lo : 250 ≤ n) (hi : n ≤ 299) (hk : Y.card ≤ B.card)
    (hy : Y.card = 5) (hh : B.card ≤ n/10-20) : F.card ≤ szabo n := by
  apply of_fits w r hk (by omega) (by omega) hh
  rw [hy]
  exact fits_of_checks checks_five lo (by omega)

end
end Conjectures.Erdos272.Middle.ReuseOuter
