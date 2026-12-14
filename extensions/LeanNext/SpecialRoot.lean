module

public import LeanNext.OrbitRoot
public import LeanNext.TripleCore

/-!
Proposition 4.1 (prop:twentyone), §§4.2–4.3 of twentyone.tex.
At short orbit 166 the first 122 representatives already exclude sizes below
three. On the one-based board the fixed triple X is {1,11,18}. Its hull
bounds all pivot tests. The two branches use different residual families.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SpecialRoot
open Finset
open OrbitRoot (special Hit)
open CertificateLeaf (edge)

variable {F G R : Family} {pre : List Block} {c p l r : ℤ}

theorem special_card : special.card = 3 := by decide

/-- The fixed triple is itself crooked. A different admissible member
cannot contain all three of its positions. -/
theorem special_crooked : ¬ AP special := by
  rintro ⟨d, hd⟩
  have ha : (1 : ℤ) ∈ special := by decide
  have hb : (11 : ℤ) ∈ special := by decide
  have hc : (18 : ℤ) ∈ special := by decide
  have step : (d : ℤ) ∣ (2 : ℤ) - 1 := by
    rw [show (2 : ℤ) - 1 = 3 * (18 - 11) - 2 * (11 - 1) by norm_num]
    exact dvd_sub (dvd_mul_of_dvd_right (hd.divides hb hc) 3)
      (dvd_mul_of_dvd_right (hd.divides ha hb) 2)
  exact (show (2 : ℤ) ∉ special by decide)
    (hd.fills ha hb (by decide) (by decide) step)

theorem pivot (hit : Hit 21 pre special F) (floor : ∀ Y ∈ F, 3 ≤ Y.card) :
    ∃ p ∈ Icc (1 : ℤ) 18, Pivot F p := by
  have ne (Y : Block) (hy : Y ∈ F) : Y.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (floor Y hy))
  obtain ⟨S, hs, hp⟩ := hit.good.pivot ⟨special, hit.root⟩ ne
  have lower := (mem_board.mp (hit.inside hs (lo_mem (ne S hs)))).1
  have high : hi special ≤ 18 := by
    have ht : hi special ∈ ({1,11,18} : Block) := hi_mem (ne _ hit.root)
    rw [mem_insert, mem_insert, mem_singleton] at ht
    omega
  exact ⟨lo S, mem_Icc.mpr ⟨lower, (hp hit.root).2.trans high⟩, hp⟩

def Common (F : Family) (c : ℤ) : Prop :=
  ∀ Y ∈ F, Y.card = 3 → c ∈ Y

/-- Earlier orbits stay excluded on the common-point branch. Only triples
are constrained to pass through c. Larger masks need only satisfy the root
and pivot restrictions. -/
def window (pre : List Block) (c l r : ℤ) : Family :=
  (OrbitRoot.branch 21 pre special).filter fun Y =>
    3 ≤ Y.card ∧ (Y.card = 3 → c ∈ Y) ∧ lo Y ≤ r ∧ l ≤ hi Y

theorem in_window (hit : Hit 21 pre special F) (floor : ∀ Y ∈ F, 3 ≤ Y.card)
    (common : Common F c) (hp : Pivot F p) (hl : l ≤ p) (hr : p ≤ r) :
    F.erase special ⊆ window pre c l r := by
  intro Y hy
  have h := (mem_erase.mp hy).2
  exact mem_filter.mpr ⟨hit.remaining.1 hy, floor Y h, common Y h,
    (hp h).1.trans hr, hl.trans (hp h).2⟩

/-- A checked interval may serve several pivots. For each of the three
possible common points the intervals must cover the whole hull. -/
def CommonChecks (pre : List Block) : Prop :=
  ∀ c ∈ special, ∀ p ∈ Icc (1 : ℤ) 18,
    ∃ (l r : ℤ) (t : CertificateLeaf.Node), l ≤ p ∧ p ≤ r ∧
      CertificateLeaf.check t (window pre c l r) 215 = true

theorem common_bound (hit : Hit 21 pre special F) (floor : ∀ Y ∈ F, 3 ≤ Y.card)
    (common : Common F c) (checks : CommonChecks pre) : F.card ≤ 216 := by
  obtain ⟨p, hp, pivotF⟩ := pivot hit floor
  obtain ⟨l, r, t, hl, hr, ok⟩ := checks c (common special hit.root special_card) p hp
  have h := CertificateLeaf.on_candidates t ok (in_window hit floor common pivotF hl hr)
    hit.remaining.2
  rw [card_erase_of_mem hit.root] at h
  omega

/-- A minimal triple obstruction together with X, which may already be
one of its triples. The prescribed masks alone must admit the chosen pivot. -/
structure Configuration (G : Family) (p : ℤ) : Prop where
  triples : ∀ Y ∈ G, Y.card = 3
  empty : TripleCore.NoCommon G
  minimal : TripleCore.Critical G
  lower : 3 ≤ G.card
  upper : G.card ≤ 4
  form : ∃ a b c x y z, TripleCore.Frame G a b c x y z ∧
    TripleCore.TripleCase G a b c x y z
  inside : Inside 21 (insert special G)
  good : Good (insert special G)
  span : p ∈ Icc (1 : ℤ) 18
  pivot : Pivot (insert special G) p

/-- The empty-intersection branch admits even masks from earlier orbits.
All prescribed triples retain their actual intersection constraints. -/
def eligible (Q : Family) (p : ℤ) : Family :=
  (OrbitRoot.large 21 3).filter fun Y =>
    lo Y ≤ p ∧ p ≤ hi Y ∧ ∀ Z ∈ Q, Z = Y ∨ edge Z Y

theorem eligible_of_sub (hi : Inside 21 F) (hg : Good F) (hp : Pivot F p)
    (floor : ∀ Y ∈ F, 3 ≤ Y.card) (sub : G ⊆ F) : F ⊆ eligible G p := by
  intro Y hy
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hi hy), floor Y hy⟩,
    (hp hy).1, (hp hy).2, ?_⟩
  intro Z hz
  by_cases he : Z = Y
  · exact .inl he
  right
  rw [CertificateLeaf.edge_eq]
  exact hg (sub hz) hy he

/-- Given the progression members R, only unprescribed crooked members
can still contribute. Any compatibility with earlier orbits is ignored. -/
noncomputable def remaining (G : Family) (p : ℤ) (R : Family) : Family :=
  crooked (eligible (insert special G ∪ R) p) \ crooked (insert special G)

/-- The grid estimates need only treat families with at least 95 progression
members. A price is required only for additional crooked members compatible
with these progressions and all prescribed triples. -/
def GridChecks : Prop :=
  ∀ (G : Family) (p : ℤ), Configuration G p →
    ∀ R ⊆ regular (eligible (insert special G) p),
      Good R → regular (insert special G) ⊆ R → 95 ≤ R.card →
      ∃ b : ℕ, R.card + (crooked (insert special G)).card + b ≤ 216 ∧
        CliqueBranch.Upper edge (remaining G p R) b

/-- Choose the obstruction from the family itself. This works even when X
is not one of the minimal obstruction's triples. The cap 122 here comes
from the seven-group bound, independently of the orbit prefix length. -/
theorem split (hit : Hit 21 pre special F) (floor : ∀ Y ∈ F, 3 ≤ Y.card) :
    (∃ c ∈ special, Common F c) ∨
    ∃ G ⊆ F, ∃ p : ℤ, Configuration G p ∧ Pivot F p ∧ (crooked F).card ≤ 122 := by
  by_cases h : ∃ c, Common F c
  · obtain ⟨c, hc⟩ := h
    exact .inl ⟨c, hc special hit.root special_card, hc⟩
  have miss (t : ℤ) : ∃ S ∈ F, S.card = 3 ∧ t ∉ S := by
    by_contra! bad
    exact h ⟨t, bad⟩
  obtain ⟨G, gs, size, empty, crit, low, high, a, b, c, x, y, z, frame, shape⟩ :=
    TripleCore.witness hit.good miss
  obtain ⟨p, span, hp⟩ := pivot hit floor
  have sub := insert_subset hit.root gs
  have cfg : Configuration G p :=
    ⟨size, empty, crit, low, high, ⟨a, b, c, x, y, z, frame, shape⟩,
      fun _ hm => hit.inside (sub hm), hit.good.sub sub, span, fun _ hm => hp (sub hm)⟩
  exact .inr ⟨G, gs, p, cfg, hp,
    TripleCore.triple_price hit.good hit.inside (by decide) gs frame shape⟩

theorem empty_bound (hit : Hit 21 pre special F) (floor : ∀ Y ∈ F, 3 ≤ Y.card)
    (gs : G ⊆ F) (cfg : Configuration G p) (hp : Pivot F p)
    (cap : (crooked F).card ≤ 122) (checks : GridChecks) : F.card ≤ 216 := by
  have small : tiny F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    obtain ⟨h, le⟩ := mem_tiny.mp hy
    have := floor Y h
    omega
  have total := split_regular F
  rw [small, card_empty, Nat.zero_add] at total
  by_cases low : (regular F).card ≤ 94
  · omega
  have forced : insert special G ⊆ F := insert_subset hit.root gs
  have sub := eligible_of_sub hit.inside hit.good hp floor forced
  have allow : regular F ⊆ regular (eligible (insert special G) p) := by
    intro Y hy
    obtain ⟨h, ap, size⟩ := mem_regular.mp hy
    exact mem_regular.mpr ⟨sub h, ap, size⟩
  have must : regular (insert special G) ⊆ regular F := by
    intro Y hy
    obtain ⟨h, ap, size⟩ := mem_regular.mp hy
    exact mem_regular.mpr ⟨forced h, ap, size⟩
  obtain ⟨b, budget, bound⟩ := checks G p cfg (regular F) allow
    (hit.good.sub (regular_sub F)) must (by omega)
  have all := eligible_of_sub hit.inside hit.good hp floor
    (union_subset forced (regular_sub F))
  have extra : crooked F \ crooked (insert special G) ⊆ remaining G p (regular F) := by
    intro Y hy
    obtain ⟨hy, absent⟩ := mem_sdiff.mp hy
    obtain ⟨h, no⟩ := mem_crooked.mp hy
    exact mem_sdiff.mpr ⟨mem_crooked.mpr ⟨all h, no⟩, absent⟩
  have inside : crooked F \ crooked (insert special G) ⊆ F :=
    fun _ hy => (mem_crooked.mp (mem_sdiff.mp hy).1).1
  have required : crooked (insert special G) ⊆ crooked F := by
    intro Y hy
    obtain ⟨h, no⟩ := mem_crooked.mp hy
    exact mem_crooked.mpr ⟨forced h, no⟩
  rw [CertificateLeaf.edge_eq] at bound
  have price := bound extra (hit.good.sub inside)
  rw [card_sdiff_of_subset required] at price
  omega

/-- Combine both exceptional-root calculations after deriving the minimum
size from the first 122 representatives. -/
theorem exceptional {xs post : List Block}
    (early : OrbitRoot.Covers 21 3 (xs.take 122))
    (eq : xs = pre ++ special :: post) (idx : pre.length = 166)
    (hit : Hit 21 pre special F) (common : CommonChecks pre)
    (grid : GridChecks) : F.card ≤ 216 := by
  have floor := hit.minimum eq early (by omega)
  rcases split hit floor with ⟨c, _, hc⟩ | ⟨G, gs, p, cfg, hp, cap⟩
  · exact common_bound hit floor hc common
  exact empty_bound hit floor gs cfg hp cap grid

/-- Full root assembly retaining the actual prefix at index 166. The
ordinary rooted and final checks, common-point covers, list coverage and
remaining grid comparisons are explicit inputs, not replay claims. -/
theorem twentyOne (xs : List Block)
    (early : OrbitRoot.Covers 21 3 (xs.take 122)) (allSmall : OrbitRoot.Covers 21 5 xs)
    (ordinary : ∀ (ys : List Block) (Z : Block) (zs : List Block),
      xs = ys ++ Z :: zs → ys.length ≠ 166 → Z ∈ OrbitRoot.rest 21 ys →
      ∃ t, CertificateLeaf.check t (OrbitRoot.branch 21 ys Z) 215 = true)
    (tail : CertificateLeaf.Node)
    (ht : CertificateLeaf.check tail (OrbitRoot.large 21 5) 216 = true)
    (fixed : ∀ (ys : List Block) (Z : Block) (zs : List Block),
      xs = ys ++ Z :: zs → ys.length = 166 → Z = special ∧ CommonChecks ys)
    (grid : GridChecks) (hi : Inside 21 F) (hg : Good F) : F.card ≤ 216 := by
  refine OrbitRoot.split_bound xs hi hg ?_ ?_
  · intro K sub clique
    exact CertificateLeaf.sound tail ht (sub.trans allSmall.remaining) clique
  intro ys Z zs K eq hit
  by_cases idx : ys.length = 166
  · obtain ⟨e, checks⟩ := fixed ys Z zs eq idx
    subst Z
    exact exceptional early eq idx hit checks grid
  obtain ⟨t, ok⟩ := ordinary ys Z zs eq idx (hit.earlier hit.root)
  exact hit.bound (CertificateLeaf.sound t ok)

end Conjectures.Erdos272.Middle.SpecialRoot
