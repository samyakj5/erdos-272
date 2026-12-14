module

public import Lean272.MiddleGoal
public import Lean272.TwoPairs
public import Lean272.WitnessLemma
public import Lean272.PivotInside
public import Lean272.FourIndex
public import Lean272.UpperIndex
public import Lean272.ThresholdIndex
public import Lean272.Portico
public import Lean272.LocalFive
public import Lean272.LocalSix

/-!
Assembly for the disjoint coverage table on boards 22 through 299.
The only inputs are the preliminary pair estimate and the bounds for the
indicated providers on oriented families. No numerical verification is assumed
in establishing the assignment of an actual family to its provider.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.MiddlePartition
open Finset WorstPoint WitnessSplit

variable {n j a i : ℕ} {F : Family} {c u : ℤ} {B Y : Block}

/-- The indices a and i are the zero-based first point and pivot. Use one
reflection only. At size three order the points, for the local five and six
ledgers shorten the left arm, and elsewhere put the first point on the left. -/
def Oriented (n k a i : ℕ) : Prop :=
  if k = 3 then a ≤ i
  else if n ≤ 59 ∧ 5 ≤ k ∧ k ≤ 6 then 2*i < n
  else 2*a < n

theorem orientation {k : ℕ} (ha : a < n) (hi : i < n) :
    Oriented n k a i ∨ Oriented n k (n-1-a) (n-1-i) := by
  unfold Oriented
  split_ifs <;> omega

/-- Preliminary proposition pairs-pre for the actual worst point. -/
def Preliminary (n : ℕ) : Prop :=
  ∀ {G : Family} {x : ℤ} {D : Block}, Witness G n x D →
    szabo n < G.card → (tiny G).card ≤ 1 ∧ D.card ≤ 1 + n / 2

/-- Data available after the preliminary estimate and orientation.
The second point u remains in the original one-based convention. -/
structure Frame (n : ℕ) (F : Family) (a i : ℕ) (u : ℤ) (B Y : Block) : Prop where
  lo : 22 ≤ n
  hi : n ≤ 299
  first : Witness F n ((a : ℤ) + 1) B
  second : Second F ((a : ℤ) + 1) u Y
  boardPoint : u ∈ board n
  center : a < n
  index : i < n
  pivot : Pivot F ((i : ℤ) + 1)
  orient : Oriented n Y.card a i
  uniquePair : (tiny F).card ≤ 1
  kLower : 3 ≤ Y.card
  ordered : Y.card ≤ B.card
  hUpper : B.card ≤ 1 + n / 2

/-- Reflection transports the second board point as well as both avoiders.
We reduce to the oriented branch before imposing any alternative on F. -/
theorem orient_bound (lo : 22 ≤ n) (hi : n ≤ 299) (pre : Preliminary n)
    (w : Witness F n c B) (r : Second F c u Y) (hu : u ∈ board n)
    (check : ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block},
      Frame n G b p v D Z → G.card ≤ szabo n) : F.card ≤ szabo n := by
  have run {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block}
      (hw : Witness G n ((b : ℤ) + 1) D) (hr : Second G ((b : ℤ) + 1) v Z)
      (hv : v ∈ board n) (hb : b < n) (hp : p < n) (hP : Pivot G ((p : ℤ) + 1))
      (ho : Oriented n Z.card b p) : G.card ≤ szabo n := by
    by_contra! bad
    obtain ⟨unique, cap⟩ := pre hw bad
    exact bad.not_ge (check ⟨lo, hi, hw, hr, hv, hb, hp, hP, ho, unique,
      TwoPairs.three_le_second hw hr unique, second_le hw hr, cap⟩)
  obtain ⟨p, hp, hP⟩ := PivotInside.exists_index w.good w.inside w.many
  obtain ⟨cl, ch⟩ := mem_board.mp w.point
  let b := (c - 1).toNat
  have hb : b < n := by unfold b; omega
  rcases orientation (k := Y.card) hb hp with orient | orient
  · have he : (b : ℤ) + 1 = c := by unfold b; omega
    exact run (G := F) (b := b) (p := p) (v := u) (D := B) (Z := Y)
      (by rwa [he]) (by rwa [he]) hu hb hp hP orient
  have he : ((n - 1 - b : ℕ) : ℤ) + 1 = mirror n c := by
    unfold b mirror
    omega
  rw [← reflect_card n F]
  exact run (G := reflect n F) (b := n - 1 - b) (p := n - 1 - p) (v := mirror n u)
    (D := reflected n B) (Z := reflected n Y)
    (by rw [he]; exact PivotInside.reflect_witness w)
    (by rw [he]; exact PivotInside.reflect_second r n)
    (mirror_board.mpr hu) (by omega) (by omega)
    (PivotInside.reflect_index w.good w.many hp hP) (by rwa [reflected_card])

/-- The first alternative includes every intermediate intersection.
In particular it does not require the intersection to admit a proper split. -/
def Alternative (F : Family) (Y : Block) (j : ℕ) : Prop :=
  (j = 1 ∧ First F Y.card) ∨
  (j = 2 ∧ Single F Y.card ∧ ∃ T ∈ level F Y.card, Y ≠ T ∧ (Y ∩ T).card = 1) ∨
  (j = 3 ∧ Clustered F Y.card)

theorem choose_alternative (w : Witness F n c B) (r : Second F c u Y) :
    ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ Alternative F Y j := by
  rcases alternatives w r with h | h | h
  · exact ⟨1, by decide, by decide, .inl ⟨rfl, h⟩⟩
  · exact ⟨2, by decide, by decide, .inr (.inl ⟨rfl, h⟩)⟩
  exact ⟨3, by decide, by decide, .inr (.inr ⟨rfl, h⟩)⟩

/-- The actual level bounds available to every provider in cases two and three. -/
def Incidence (n : ℕ) (F : Family) (B Y : Block) (j : ℕ) : Prop :=
  (2 ≤ j → (level F Y.card).card ≤ n) ∧
  (j = 2 →
    (B.card = Y.card → (level F Y.card).card ≤ Y.card * (Y.card - 1) + 1) ∧
    (Y.card < B.card → (level F Y.card).card ≤ min B.card ((n - 1) / (Y.card - 1))))

theorem incidence (w : Witness F n c B) (r : Second F c u Y)
    (hk : 4 ≤ Y.card) (alt : Alternative F Y j) : Incidence n F B Y j := by
  rcases alt with ⟨e, _⟩ | ⟨_, single, _⟩ | ⟨e, cluster⟩
  · constructor
    · intro h
      omega
    · intro h
      omega
  · obtain ⟨rank, equal, strict⟩ := WitnessLemma.single_bounds w r hk single
    exact ⟨fun _ => rank, fun _ => ⟨equal, strict⟩⟩
  refine ⟨fun _ => WitnessLemma.level_bound w.inside hk cluster.2.1, ?_⟩
  intro h
  omega

/-- Translate the same observed alternative to the four-index convention. -/
theorem four_pattern (hk : Y.card = 4) (alt : Alternative F Y j) :
    FourIndex.Pattern F j := by
  unfold Alternative at alt
  rw [hk] at alt
  have noTwo (ext : NoSplit F 4) : ¬ FourIndex.Overlap F 2 := by
    rintro ⟨S, hs, T, ht, h4, t4, ne, eq⟩
    have := ext S (mem_level.mpr ⟨hs, h4⟩) T (mem_level.mpr ⟨ht, t4⟩) ne
    omega
  rcases alt with ⟨e, short | mid⟩ | ⟨e, ⟨floor, single⟩, _⟩ | ⟨e, floor, ext, top⟩
  · exact .inl ⟨e, .inl short⟩
  · obtain ⟨S, hs, T, ht, ne, lo, hi⟩ := mid
    obtain ⟨hs, h4⟩ := mem_level.mp hs
    obtain ⟨ht, t4⟩ := mem_level.mp ht
    exact .inl ⟨e, .inr ⟨S, hs, T, ht, h4, t4, ne, by omega⟩⟩
  · have ext : NoSplit F 4 := fun S hs T ht ne => .inl (single S hs T ht ne)
    refine .inr ⟨floor, noTwo ext, .inl ⟨e, ?_⟩⟩
    rintro ⟨S, hs, T, ht, h4, t4, ne, eq⟩
    have := single S (mem_level.mpr ⟨hs, h4⟩) T (mem_level.mpr ⟨ht, t4⟩) ne
    omega
  obtain ⟨S, hs, T, ht, ne, eq⟩ := top
  obtain ⟨hs, h4⟩ := mem_level.mp hs
  obtain ⟨ht, t4⟩ := mem_level.mp ht
  exact .inr ⟨floor, noTwo ext, .inr ⟨e, S, hs, T, ht, h4, t4, ne, eq⟩⟩

/-- Requirements only for 22–59, k = 5 or 6 and h at most ten.
Portico has first claim. The subsequent local ledgers receive neither
Portico entries nor the height-six entries handled by the weighted test.
The Boolean in the six ledger records a proper split or a smaller member,
which need not coincide with the first witness alternative. -/
structure LocalTests (n : ℕ) (F : Family) (c u : ℤ) (B Y : Block) : Prop where
  portico : Portico.allCut n ≤ B.card → Portico.ALL n (Portico.allCut n) →
    Portico.Hyp n F c (Portico.allCut n) → F.card ≤ szabo n
  tinyBoard : n ≤ 24 → Y.card = 5 → B.card = 5 → F.card ≤ szabo n
  weighted : 25 ≤ n → n ≤ 30 → B.card = 6 → F.card ≤ szabo n
  five : B.card < Portico.allCut n → (31 ≤ n ∨ B.card = 5) →
    LocalFive.CommonPair F c u → LocalFive.Through F c B.card →
    ∀ p, LocalFive.Assigned n Y.card B.card F p → F.card ≤ szabo n
  six : B.card < Portico.allCut n → 31 ≤ n → LocalSix.CommonPair F c u →
    ∀ b : Bool, (b = true ↔ LocalSix.Smaller F ∨ LocalSix.ProperSplit F) →
    ∀ p, LocalSix.Assigned n Y.card B.card b p → F.card ≤ szabo n

theorem local_bound (w : Witness F n c B) (r : Second F c u Y)
    (nl : 22 ≤ n) (nu : n ≤ 59) (kl : 5 ≤ Y.card) (ku : Y.card ≤ 6)
    (hh : B.card ≤ 10) (tests : LocalTests n F c u B Y) : F.card ≤ szabo n := by
  have kh := second_le w r
  by_cases high : Portico.allCut n ≤ B.card
  · exact tests.portico high (Portico.all_row nl nu)
      ((Portico.hypotheses_iff w r kl).mpr high)
  have low := lt_of_not_ge high
  have row := Portico.all_row nl nu
  unfold Portico.ALL at row
  by_cases small : n ≤ 24
  · exact tests.tinyBoard small (by omega) (by omega)
  by_cases reed : n ≤ 30 ∧ B.card = 6
  · exact tests.weighted (by omega) reed.1 reed.2
  by_cases five : Y.card = 5
  · obtain ⟨p, hp⟩ := LocalFive.coverage (by omega) nu w r five hh
    exact tests.five low (by omega) (LocalFive.common_pair w r five)
      (LocalFive.through w le_rfl) p hp
  have six : Y.card = 6 := by omega
  have chooseFlag : ∃ b : Bool, b = true ↔ LocalSix.Smaller F ∨ LocalSix.ProperSplit F := by
    by_cases flag : LocalSix.Smaller F ∨ LocalSix.ProperSplit F
    · exact ⟨true, iff_of_true rfl flag⟩
    exact ⟨false, iff_of_false Bool.false_ne_true flag⟩
  obtain ⟨b, hb⟩ := chooseFlag
  obtain ⟨p, hp, _⟩ := LocalSix.partition nl nu six kh hh b
  exact tests.six low (by omega) (LocalSix.common_pair w r six kh) b hb p hp

/-- Remaining tests at four or more, for the same observed value of j.
At 150–181 the overlapping k = 4 calculation is assigned only to UpperIndex.
The extra first-alternative case (61,6,10) is separated from the 219 others. -/
structure MainTests (n : ℕ) (F : Family) (c u : ℤ) (B Y : Block) (j : ℕ) : Prop where
  upper : UpperIndex.Domain n Y.card B.card →
    ∀ key, UpperIndex.Assigned n Y.card B.card j key → F.card ≤ szabo n
  four : n ≤ 149 → Y.card = 4 → FourIndex.Domain n B.card j → FourIndex.Pattern F j →
    ∀ route, route ≠ FourIndex.Route.pairs → FourIndex.Region n B.card j route →
      F.card ≤ szabo n
  threshold : ∀ route, ThresholdIndex.Assigned n Y.card B.card route → F.card ≤ szabo n
  high56 : n ≤ 149 → 5 ≤ Y.card → Y.card ≤ 6 → 11 ≤ B.card →
    ∀ route, ThresholdIndex.Panel n Y.card B.card route → F.card ≤ szabo n
  local56 : n ≤ 59 → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ 10 → LocalTests n F c u B Y
  first60 : 60 ≤ n → n ≤ 79 → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ 10 →
    j = 1 → ¬ (n = 61 ∧ Y.card = 6 ∧ B.card = 10) → F.card ≤ szabo n
  tenSix : n = 61 → Y.card = 6 → B.card = 10 → j = 1 → F.card ≤ szabo n
  terminal60 : 60 ≤ n → n ≤ 79 → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ 10 →
    (j = 2 ∨ j = 3) → F.card ≤ szabo n
  low80 : 80 ≤ n → n ≤ 149 → 5 ≤ Y.card → Y.card ≤ 6 → B.card ≤ 10 → F.card ≤ szabo n

theorem main_bound (d : Frame n F a i u B Y) (hk : 4 ≤ Y.card)
    (jl : 1 ≤ j) (ju : j ≤ 3) (alt : Alternative F Y j)
    (tests : MainTests n F ((a : ℤ) + 1) u B Y j) : F.card ≤ szabo n := by
  have kh := d.ordered
  have hh := d.hUpper
  by_cases big : 150 ≤ n
  · have dom : UpperIndex.Domain n Y.card B.card := ⟨big, d.hi, hk, kh, hh⟩
    obtain ⟨key, hkey, _⟩ := UpperIndex.unique_assignment dom jl ju
    exact tests.upper dom key hkey
  have small : n ≤ 149 := by omega
  by_cases four : Y.card = 4
  · have dom : FourIndex.Domain n B.card j :=
      ⟨d.lo, d.hi, by omega, MiddleGoal.height_lt d.first, jl, ju⟩
    obtain ⟨route, hr, _⟩ := FourIndex.partition n B.card j
    have ne : route ≠ FourIndex.Route.pairs := by
      intro he
      rw [he] at hr
      have : n / 2 + 1 < B.card := hr.2
      omega
    exact tests.four small four dom (four_pattern four alt) route ne hr
  by_cases large : 7 ≤ Y.card
  · have dom : ThresholdIndex.Domain n Y.card B.card := ⟨d.lo, small, large, kh, hh⟩
    obtain ⟨route, hr, _⟩ := ThresholdIndex.classify dom
    exact tests.threshold route hr
  have kl : 5 ≤ Y.card := by omega
  have ku : Y.card ≤ 6 := by omega
  by_cases high : 11 ≤ B.card
  · have run := tests.high56 small kl ku high
    by_cases early : n ≤ 68
    · exact run .castle11 ⟨high, early⟩
    by_cases mid : n = 69
    · exact run .castle69 ⟨high, mid⟩
    exact run .highV2 ⟨high, by omega⟩
  have short : B.card ≤ 10 := by omega
  by_cases low : n ≤ 59
  · exact local_bound d.first d.second d.lo low kl ku short (tests.local56 low kl ku short)
  by_cases last : 80 ≤ n
  · exact tests.low80 last small kl ku short
  by_cases firstCase : j = 1
  · by_cases special : n = 61 ∧ Y.card = 6 ∧ B.card = 10
    · exact tests.tenSix special.1 special.2.1 special.2.2 firstCase
    exact tests.first60 (by omega) (by omega) kl ku short firstCase special
  exact tests.terminal60 (by omega) (by omega) kl ku short (by omega)

/-- No three-way witness split is required in the size-three calculation. -/
structure Tests (n : ℕ) (F : Family) (a i : ℕ) (u : ℤ) (B Y : Block) : Prop where
  equal : Y.card = 3 → B.card = 3 → F.card ≤ szabo n
  small : Y.card = 3 → 4 ≤ B.card → n ≤ 51 → a ≤ i → F.card ≤ szabo n
  harbour : Y.card = 3 → 4 ≤ B.card → B.card ≤ 20 → 52 ≤ n → n ≤ 91 →
    a ≤ i → F.card ≤ szabo n
  long : Y.card = 3 → 4 ≤ B.card →
    ((52 ≤ n ∧ n ≤ 91 ∧ 21 ≤ B.card) ∨ 92 ≤ n) → F.card ≤ szabo n
  main : 4 ≤ Y.card → ∀ j, 1 ≤ j → j ≤ 3 → Alternative F Y j →
    Incidence n F B Y j → MainTests n F ((a : ℤ) + 1) u B Y j

theorem frame_bound (d : Frame n F a i u B Y) (tests : Tests n F a i u B Y) :
    F.card ≤ szabo n := by
  have k3 := d.kLower
  have kh := d.ordered
  by_cases four : 4 ≤ Y.card
  · obtain ⟨j, jl, ju, alt⟩ := choose_alternative d.first d.second
    exact main_bound d four jl ju alt
      (tests.main four j jl ju alt (incidence d.first d.second four alt))
  have eq : Y.card = 3 := by omega
  by_cases same : B.card = 3
  · exact tests.equal eq same
  have h4 : 4 ≤ B.card := by omega
  have hleft : a ≤ i := by simpa [Oriented, eq] using d.orient
  by_cases small : n ≤ 51
  · exact tests.small eq h4 small hleft
  by_cases harbour : n ≤ 91 ∧ B.card ≤ 20
  · exact tests.harbour eq h4 harbour.2 (by omega) harbour.1 hleft
  exact tests.long eq h4 (by omega)

/-- Family bound for any witness pair with the second point on the board. -/
theorem bound (lo : 22 ≤ n) (hi : n ≤ 299) (pre : Preliminary n)
    (checks : ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block},
      Frame n G b p v D Z → Tests n G b p v D Z)
    (w : Witness F n c B) (r : Second F c u Y) (hu : u ∈ board n) :
    F.card ≤ szabo n := by
  apply orient_bound lo hi pre w r hu
  intro G b p v D Z frame
  exact frame_bound frame (checks frame)

/-- Conditional indexed middle-range theorem. Both the pair reduction
and the provider bounds are explicit obligations on actual families. -/
theorem indexed (lo : 22 ≤ n) (hi : n ≤ 299) (pre : Preliminary n)
    (checks : ∀ {G : Family} {b p : ℕ} {v : ℤ} {D Z : Block},
      Frame n G b p v D Z → Tests n G b p v D Z) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) := by
  apply MiddleGoal.indexed_of_slices (by omega)
  intro G x v D Z w r hv _ _ _
  exact bound lo hi pre checks w r hv

end Conjectures.Erdos272.Middle.MiddlePartition
