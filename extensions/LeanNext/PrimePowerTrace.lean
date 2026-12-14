module

public import Conjectures.Erdos272.PairRay

/-! Prime-power case of paper/tex/pairs.tex, Lemma 5.7 (lem:pairs-width),
used in paper/tex/four.tex, §7.9, lines 1683–1695, and the last assertion
of paper/guide/tex/four.tex, Lemma four:cells.

Use the least available step through the anchors, even when no interval
is prescribed. All points outside that step's maximal run are charged.
This gives disjoint charges for a prime-power gap on any available set. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.PrimePowerTrace
open Finset
open scoped Classical BigOperators
noncomputable section

variable {n g d e : ℕ} {F G O : Family} {S T A : Block} {x y z : ℤ}

/-- The exponent zero includes the gap one. -/
def PrimeGap (g : ℕ) : Prop := ∃ p r : ℕ, Nat.Prime p ∧ g = p ^ r

theorem gap_one : PrimeGap 1 := ⟨2, 0, Nat.prime_two, (pow_zero _).symm⟩

theorem comparable (gap : PrimeGap g) (hd : d ∣ g) (he : e ∣ g) :
    d ∣ e ∨ e ∣ d := by
  obtain ⟨p, r, hp, rfl⟩ := gap
  have hn : p ^ r ≠ 0 := pow_ne_zero _ hp.ne_zero
  have ha := Nat.mem_divisors.mpr ⟨hd, hn⟩
  have hb := Nat.mem_divisors.mpr ⟨he, hn⟩
  rw [Nat.divisors_prime_pow hp] at ha hb
  obtain ⟨i, _, hi⟩ := mem_map.mp ha
  obtain ⟨j, _, hj⟩ := mem_map.mp hb
  change p ^ i = d at hi
  change p ^ j = e at hj
  rw [← hi, ← hj]
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨p ^ (j - i), by rw [← pow_add, Nat.add_sub_of_le hij]⟩
  · exact Or.inr ⟨p ^ (i - j), by rw [← pow_add, Nat.add_sub_of_le hji]⟩

/-- If T has a ray of step dividing the least step d of S, it contains
the d-ray on the anchor segment. A progression intersection consequently
has step dividing d, and minimality in S forces equality. -/
theorem intersection_step (hxy : x < y) (hs : leastJoin S x y d)
    (ht : joins T x y e) (hdiv : e ∣ d) (hi : AP (S ∩ T)) :
    Line (S ∩ T) d := by
  have ray := PairRay.subray ht hdiv hs.1.dvd (PairRay.join_pos hs.1)
  obtain ⟨P, hp, _, xp, yp⟩ := hs.1
  obtain ⟨Q, hq, _, xq, yq⟩ := ht
  obtain ⟨r, hr⟩ := hi
  have hle : d ≤ r := hs.2 r ⟨S ∩ T, inter_subset_left, hr,
    mem_inter.mpr ⟨hp xp, hq xq⟩, mem_inter.mpr ⟨hp yp, hq yq⟩⟩
  have hge := Nat.le_of_dvd (PairRay.join_pos hs.1) (PairRay.common_dvd hxy hs.1 ray hr)
  rw [le_antisymm hle hge]
  exact hr

/-- For any nonempty selected collection of intervals through the pair,
the whole trace on their union is a single progression of the least step. -/
theorem union_trace (hf : Good F) (hs : S ∈ F) (hxy : x < y)
    (hd : leastJoin S x y d) (ho : O ⊆ F)
    (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) (hne : O.Nonempty) :
    Line (S ∩ O.biUnion id) d := by
  obtain ⟨P, hp, _, xp, _⟩ := hd.1
  obtain ⟨J, hj⟩ := hne
  have hx : x ∈ S ∩ O.biUnion id := mem_inter.mpr ⟨hp xp,
    mem_biUnion.mpr ⟨J, hj, (intervals J hj).2.1⟩⟩
  apply line_of_centre (PairRay.join_pos hd.1) hx
  intro z hz _
  obtain ⟨zs, zu⟩ := mem_inter.mp hz
  obtain ⟨Q, hq, zq⟩ := mem_biUnion.mp zu
  obtain ⟨hl, xq, yq⟩ := intervals Q hq
  have ai : AP (S ∩ Q) := by
    by_cases he : S = Q
    · simpa [he] using hl.ap
    exact hf hs (ho hq) he
  have ht : joins Q x y 1 := ⟨Q, Subset.rfl, hl, xq, yq⟩
  have line := intersection_step hxy hd ht (one_dvd _) ai
  refine ⟨S ∩ Q, ?_, line, mem_inter.mpr ⟨hp xp, xq⟩, mem_inter.mpr ⟨zs, zq⟩⟩
  intro w hw
  obtain ⟨ws, wq⟩ := mem_inter.mp hw
  exact mem_inter.mpr ⟨ws, mem_biUnion.mpr ⟨Q, hq, wq⟩⟩

/-- All terms outside the extension through the two anchors. -/
def exterior (S : Block) (x y : ℤ) : Block :=
  S.filter fun z => ∃ d, leastJoin S x y d ∧ ¬ joins S x z d

theorem has_exterior (xs : x ∈ S) (ys : y ∈ S) (hc : ¬ AP S) :
    (exterior S x y).Nonempty := by
  obtain ⟨d, hd⟩ := leastJoin.exists_of_mem xs ys
  obtain ⟨z, hz, hbad⟩ := hd.private_point hc
  exact ⟨z, mem_filter.mpr ⟨hz, d, hd, hbad⟩⟩

/-- Distinct rows cannot select the same exterior term. This uses no
interval hypothesis, and hence also works when the ordinary union is empty. -/
theorem exterior_unique (hf : Good F) (hs : S ∈ F) (ht : T ∈ F)
    (hxy : x < y) (gap : PrimeGap (y - x).natAbs)
    (hS : z ∈ exterior S x y) (hT : z ∈ exterior T x y) : S = T := by
  obtain ⟨zs, d, hd, ns⟩ := mem_filter.mp hS
  obtain ⟨zt, e, he, nt⟩ := mem_filter.mp hT
  obtain ⟨P, hp, _, xp, _⟩ := hd.1
  obtain ⟨Q, hq, _, xq, _⟩ := he.1
  by_contra ne
  rcases comparable gap hd.1.dvd he.1.dvd with h | h
  · have l := intersection_step hxy he hd.1 h (hf ht hs (Ne.symm ne))
    exact nt ⟨T ∩ S, inter_subset_left, l, mem_inter.mpr ⟨hq xq, hp xp⟩,
      mem_inter.mpr ⟨zt, zs⟩⟩
  · have l := intersection_step hxy hd he.1 h (hf hs ht ne)
    exact ns ⟨S ∩ T, inter_subset_left, l, mem_inter.mpr ⟨hp xp, hq xq⟩,
      mem_inter.mpr ⟨zs, zt⟩⟩

/-- Neither an anchor nor a term of the covered union can pay. -/
theorem exterior_avoids (hf : Good F) (hs : S ∈ F) (hxy : x < y)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q)
    (hz : z ∈ exterior S x y) : z ∉ insert x (insert y (O.biUnion id)) := by
  obtain ⟨zs, d, hd, hbad⟩ := mem_filter.mp hz
  obtain ⟨P, hp, hl, xp, _⟩ := hd.1
  intro h
  apply hbad
  rcases mem_insert.mp h with h | h
  · subst z
    exact ⟨P, hp, hl, xp, xp⟩
  rcases mem_insert.mp h with h | h
  · subst z
    exact hd.1
  obtain ⟨Q, hq, _⟩ := mem_biUnion.mp h
  have hu := union_trace hf hs hxy hd ho intervals ⟨Q, hq⟩
  exact ⟨_, inter_subset_left, hu,
    mem_inter.mpr ⟨hp xp, mem_biUnion.mpr ⟨Q, hq, (intervals Q hq).2.1⟩⟩,
    mem_inter.mpr ⟨zs, h⟩⟩

/-- Prior exclusions may be encoded by any available set A. The charged
family need not be crooked for the simultaneous bound on exterior terms. -/
theorem sum_exterior (hf : Good F) (hg : G ⊆ F) (ha : ∀ S ∈ G, S ⊆ A)
    (hxy : x < y) (gap : PrimeGap (y - x).natAbs)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    ∑ S ∈ G, (exterior S x y).card ≤ (A \ insert x (insert y (O.biUnion id))).card := by
  apply count_disjoint (fun S => exterior S x y)
  · intro S hs z hz
    exact mem_sdiff.mpr ⟨ha S hs (mem_filter.mp hz).1,
      exterior_avoids hf (hg hs) hxy ho intervals hz⟩
  intro S hs T ht z hz hz'
  exact exterior_unique hf (hg hs) (hg ht) hxy gap hz hz'

theorem pair_bound_on (hf : Good F) (hg : G ⊆ crooked F) (ha : ∀ S ∈ G, S ⊆ A)
    (hx : Star G x) (hy : Star G y) (hxy : x < y) (gap : PrimeGap (y - x).natAbs)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    G.card ≤ (A \ insert x (insert y (O.biUnion id))).card := by
  have sub : G ⊆ F := fun _ hs => (mem_crooked.mp (hg hs)).1
  refine le_trans ?_ (sum_exterior hf sub ha hxy gap ho intervals)
  have pos (S : Block) (hs : S ∈ G) : 1 ≤ (exterior S x y).card :=
    card_pos.mpr (has_exterior (hx hs) (hy hs) (mem_crooked.mp (hg hs)).2)
  simpa using sum_le_sum pos

/-- The reader's prime-power gap estimate for an arbitrary chosen class
of crooked members and an arbitrary selected ordinary subfamily. -/
theorem pair_bound (hf : Good F) (hb : Inside n F) (hg : G ⊆ crooked F)
    (hx : Star G x) (hy : Star G y) (hxy : x < y) (gap : PrimeGap (y - x).natAbs)
    (ho : O ⊆ F) (intervals : ∀ Q ∈ O, Line Q 1 ∧ x ∈ Q ∧ y ∈ Q) :
    G.card ≤ n - (O.biUnion id).card := by
  have sub : O.biUnion id ⊆ board n := by
    intro z hz
    obtain ⟨Q, hq, zq⟩ := mem_biUnion.mp hz
    exact hb (ho hq) zq
  have ha (S : Block) (hs : S ∈ G) : S ⊆ board n := hb (mem_crooked.mp (hg hs)).1
  have price := pair_bound_on hf hg ha hx hy hxy gap ho intervals
  have incl : board n \ insert x (insert y (O.biUnion id)) ⊆ board n \ O.biUnion id := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨hz, fun h => hn (mem_insert.mpr (.inr (mem_insert.mpr (.inr h))))⟩
  have ans := price.trans (card_le_card incl)
  rw [card_sdiff_of_subset sub, card_board] at ans
  exact ans

end
end Conjectures.Erdos272.Middle.PrimePowerTrace
