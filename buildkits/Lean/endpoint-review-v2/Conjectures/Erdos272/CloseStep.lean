module

public import Conjectures.Erdos272.Trim

/-! At a fixed step, count almost-progressions by a shortest reference member and its residues. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {R : Block}

section
variable {α β : Type} [DecidableEq α] {A : Finset α} {B : Finset β}

theorem weighted_cover (f : β → Finset α) {m : ℕ}
    (h : ∀ a ∈ A, ∃ b ∈ B, a ∈ f b) (hb : ∀ b ∈ B, (f b).card*k ≤ m) :
    A.card*k ≤ B.card*m := by
  apply (Nat.mul_le_mul_right k (count_cover f h)).trans
  rw [sum_mul]
  simpa using sum_le_sum hb
end

def layer (F : Family) (t d : ℕ) := (close F t).filter (fun S => step (core S) = d)
def keptGrid (S : Block) (t d : ℕ) := trim (core S) d (t^34)

@[simp] theorem mem_layer : S ∈ layer F t d ↔ S ∈ close F t ∧ step (core S) = d := mem_filter
theorem layer_sub (F : Family) (t d : ℕ) : layer F t d ⊆ F :=
  (filter_subset ..).trans (close_sub ..)

structure NearGrid (S : Block) (t d : ℕ) : Prop where
  longest : Longest S (core S)
  line : Line (core S) d
  count : (fringe S).card < t^34
  extra : (fringe S).Nonempty
  high : t^40 < S.card

theorem layer_grid (hs : S ∈ layer F t d) : NearGrid S t d := by
  obtain ⟨hs',he⟩ := mem_layer.mp hs
  subst d
  obtain ⟨ha,hlt⟩ := mem_close.mp hs'
  obtain ⟨hu,hk⟩ := mem_heavy.mp ha
  have h := card_pos.mp (Nat.zero_lt_of_lt hk)
  have hm := core_longest h
  exact ⟨hm,hm.ap.line,hlt,fringe_ne h (mem_crooked.mp hu).2,hk⟩

theorem NearGrid.half (h : NearGrid S t d) (hn : Size n t) :
    S.card ≤ 2*(keptGrid S t d).card ∧ t^39 ≤ (keptGrid S t d).card ∧
    t^39 + 1 ≤ (core S).card := by
  have ht := trim_size h.line (t^34)
  have h1 := hn.gap (by decide : 34 < 40) (by decide : 8 ≤ 10^40)
  have h2 := hn.gap (by decide : 39 < 40) (by decide : 2 ≤ 10^40)
  have hc := core_card S
  have := h.count
  have := h.high
  unfold keptGrid
  omega

theorem NearGrid.step (h : NearGrid S t d) (hn : Size n t) (hb : S ⊆ board n) :
    d ∈ Icc 1 n ∧ t^39 ≤ n/d := by
  have he := (h.half hn).2.2
  have hp : 0 < t^39 := pow_pos hn.pos _
  have hd := h.line
  have sub := (core_sub S).trans hb
  have hl : 2 ≤ (core S).card := by omega
  refine ⟨mem_Icc.mpr ⟨hd.pos,(hd.step_lt sub hl).le⟩,?_⟩
  exact (Nat.le_div_iff_mul_le hd.pos).mpr
    ((Nat.mul_le_mul_right _ (show t^39 ≤ (core S).card - 1 by omega)).trans
      (hd.bounds sub).2.2.le)

theorem layer_pack (hf : Good F) (sub : G ⊆ layer F t d)
    (hz : ∀ S ∈ G, z ∈ fringe S) (hb : ∀ S ∈ G, keptGrid S t d ⊆ U)
    (hk : ∀ S ∈ G, k ≤ 2*(keptGrid S t d).card) :
    G.card*k ≤ 2*U.card := by
  have hl : ∑ S ∈ G, (keptGrid S t d).card ≤ U.card := by
    apply count_disjoint _ hb
    intro S hs T ht x hx hx'
    have h1 := layer_grid (sub hs)
    have h2 := layer_grid (sub ht)
    exact trim_disjoint hf (layer_sub _ _ _ (sub hs)) (layer_sub _ _ _ (sub ht))
      h1.longest h1.line h2.line h1.count (hz S hs) (mem_sdiff.mp (hz T ht)).1
      h2.longest.sub hx hx'
  apply le_trans _ (Nat.mul_le_mul_left 2 hl)
  rw [mul_sum]
  simpa using sum_le_sum hk

theorem layer_near (hf : Good F) (hb : Inside n F) (hn : Size n t) (hr : R ∈ layer F t d)
    (hmin : ∀ S ∈ layer F t d, R.card ≤ S.card) (sub : G ⊆ layer F t d)
    (hh : ∀ S ∈ G, ∃ z ∈ R, z ∈ fringe S) : G.card ≤ 2*n := by
  have hpos := (layer_grid hr).high
  apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt hpos)
  rw [mul_comm (2*n)]
  apply weighted_cover (fun z => G.filter (fun S => z ∈ fringe S))
  · intro S hs
    obtain ⟨z,hz,h⟩ := hh S hs
    exact ⟨z,hz,mem_filter.mpr ⟨hs,h⟩⟩
  intro z _
  rw [← card_board n]
  apply layer_pack hf ((filter_subset ..).trans sub) (fun _ he => (mem_filter.mp he).2)
  · intro S hs x hx
    exact hb (layer_sub _ _ _ (sub (mem_filter.mp hs).1))
      (core_sub _ (mem_trim.mp hx).1)
  intro S hs
  have ha := sub (mem_filter.mp hs).1
  exact (hmin S ha).trans ((layer_grid ha).half hn).1

def allowed (n d : ℕ) (R : Block) :=
  (insert (lo (core R)) (fringe R)).biUnion (residue n d)

theorem allowed_count (hr : NearGrid R t d) (n : ℕ) :
    (allowed n d R).card ≤ t^34*(n/d+1) := by
  apply (card_biUnion_le_card_mul _ _ _ (fun _ _ => residue_count n hr.line.pos _)).trans
  apply Nat.mul_le_mul_right
  exact (card_insert_le ..).trans hr.count

theorem allowed_of_meet (hs : NearGrid S t d) (hr : NearGrid R t d)
    (hb : S ⊆ board n) (hx : x ∈ R) (hx' : x ∈ core S) :
    keptGrid S t d ⊆ allowed n d R := by
  intro y hy
  have hy' := (mem_trim.mp hy).1
  have hym := hb (core_sub S hy')
  by_cases hm : x ∈ core R
  · refine mem_biUnion.mpr ⟨_,mem_insert_self ..,mem_filter.mpr ⟨hym,?_⟩⟩
    simpa using dvd_add (hs.line.divides hx' hy') (hr.line.divides (lo_mem hr.line.ne) hm)
  exact mem_biUnion.mpr ⟨x,mem_insert_of_mem (mem_sdiff.mpr ⟨hx,hm⟩),
    mem_filter.mpr ⟨hym,hs.line.divides hx' hy'⟩⟩

end
end Conjectures.Erdos272
