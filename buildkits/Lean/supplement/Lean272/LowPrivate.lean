module

public import Conjectures.Erdos272.Spine

/-! The private-position estimate for a broken pair, low80.tex, lg:low-private. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LowPrivate
open Finset
open scoped Classical BigOperators
noncomputable section

variable {n c₀ L t v a g : ℕ} {G : Family} {S C V : Block} {x l r y : ℤ}

/-- After deleting C, all repeated positions are in V. Each row loses
at most one position in C. We use the actual size of V only in this proof. -/
theorem bound_of_cover (hi : Inside n G) (hc : C ⊆ board n)
    (hl : c₀ ≤ C.card) (hV : V ⊆ board n \ C) (hu : V.card ≤ v)
    (hs : ∀ X ∈ G, L ≤ X.card ∧ (X ∩ C).card ≤ 1)
    (shared : ∀ X ∈ G, ∀ Y ∈ G, X ≠ Y → (X ∩ Y) \ C ⊆ V)
    (q : Block → ℕ) (hq : ∀ X ∈ G, q X ≤ t) :
    (n - c₀ < L - 1 → ∑ X ∈ G, q X = 0) ∧
    (v < L - 1 → ∑ X ∈ G, q X ≤ t * ((n - c₀ - v) / (L - 1 - v))) := by
  have large (X : Block) (hX : X ∈ G) : L - 1 ≤ (X \ C).card := by
    obtain ⟨h₁,h₂⟩ := hs X hX
    have := card_sdiff_add_card_inter X C
    omega
  have hboard : (board n \ C).card ≤ n - c₀ := by
    rw [card_sdiff_of_subset hc, card_board]
    omega
  constructor
  · intro hsmall
    have he : G = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨X,hX⟩
      have hx : X \ C ⊆ board n \ C := sdiff_subset_sdiff (hi hX) Subset.rfl
      exact hsmall.not_ge ((large X hX).trans ((card_le_card hx).trans hboard))
    rw [he, sum_empty]
  intro hv
  by_cases hn : G.Nonempty
  · let A := fun X : Block => (X \ C) \ V
    have hd : Set.PairwiseDisjoint (G : Set Block) A := by
      intro X hX Y hY hne
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
      obtain ⟨hx,hc'⟩ := mem_sdiff.mp hz₁
      have hy := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
      exact hz₂ (shared X hX Y hY hne (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,hy⟩,hc'⟩))
    have hsub : G.biUnion A ⊆ (board n \ C) \ V := by
      intro z hz
      obtain ⟨X,hX,hz'⟩ := mem_biUnion.mp hz
      exact sdiff_subset_sdiff (sdiff_subset_sdiff (hi hX) Subset.rfl) Subset.rfl hz'
    have pack : G.card * (L - 1 - V.card) ≤ (board n \ C).card - V.card := by
      calc
        _ = ∑ _X ∈ G, (L - 1 - V.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ X ∈ G, (A X).card := by
          apply sum_le_sum
          intro X hX
          have h := card_le_card_sdiff_add_card (s := X \ C) (t := V)
          have h' := large X hX
          unfold A
          omega
        _ = (G.biUnion A).card := (card_biUnion hd).symm
        _ ≤ ((board n \ C) \ V).card := card_le_card hsub
        _ = _ := card_sdiff_of_subset hV
    have size : G.card ≤ (n - c₀ - v) / (L - 1 - v) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < L - 1 - v)).mpr
      have gap : v - V.card ≤ G.card * (v - V.card) :=
        Nat.le_mul_of_pos_left _ (card_pos.mpr hn)
      have room := card_le_card hV
      rw [show L - 1 - V.card = (L - 1 - v) + (v - V.card) by omega,
        Nat.mul_add] at pack
      omega
    calc
      _ ≤ ∑ _X ∈ G, t := sum_le_sum hq
      _ = t * G.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ size
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    exact Nat.zero_le _

/-- The interval [l,r] is the overlap strictly between the two anchors. -/
structure Window (n c₀ : ℕ) (x l r y : ℤ) : Prop where
  left : 1 ≤ x
  xl : x < l
  lr : l ≤ r
  ry : r < y
  right : y ≤ n
  lower : c₀ ≤ (Icc l r).card

/-- The two restrictions are progressions but their union is broken. -/
structure Broken (x l r y : ℤ) (S : Block) : Prop where
  hx : x ∈ S
  hy : y ∈ S
  first : AP (S ∩ Icc x r)
  last : AP (S ∩ Icc l y)
  broken : ¬ AP (S ∩ Icc x y)

theorem Broken.different {d e : ℕ} (h : Broken x l r y S) (win : Window n c₀ x l r y)
    (hl : Line (S ∩ Icc x r) d) (hr : Line (S ∩ Icc l y) e)
    {z : ℤ} (hz : z ∈ S ∩ Icc x r) (hz' : z ∈ S ∩ Icc l y) : d ≠ e := by
  intro he
  subst e
  apply h.broken
  have hu : (S ∩ Icc x r) ∪ (S ∩ Icc l y) = S ∩ Icc x y := by
    have hzr := (mem_Icc.mp (mem_inter.mp hz).2).2
    have hlz := (mem_Icc.mp (mem_inter.mp hz').2).1
    ext w
    simp only [mem_union, mem_inter, mem_Icc]
    constructor
    · rintro (⟨hw,h₁,h₂⟩|⟨hw,h₁,h₂⟩)
      · exact ⟨hw,h₁,h₂.trans win.ry.le⟩
      · exact ⟨hw,win.xl.le.trans h₁,h₂⟩
    · rintro ⟨hw,h₁,h₂⟩
      by_cases hwz : w ≤ z
      · exact Or.inl ⟨hw,h₁,hwz.trans hzr⟩
      · exact Or.inr ⟨hw,hlz.trans (lt_of_not_ge hwz).le,h₂⟩
  rw [← hu]
  exact (hl.join hr hz hz').ap

theorem one_overlap (w : Window n c₀ x l r y) (h : Broken x l r y S) :
    (S ∩ Icc l r).card ≤ 1 := by
  by_contra! hn
  have htwo : 2 ≤ (S ∩ Icc l r).card := by omega
  let U := S ∩ Icc l r
  have hU : U.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) htwo)
  have hu := lo_mem hU
  have hv := hi_mem hU
  have huv : lo U < hi U := card_ge_two.mp htwo
  have hxl := w.xl
  have hry := w.ry
  have sub₁ : U ⊆ S ∩ Icc x r := by
    intro z hz
    obtain ⟨hz,hzr⟩ := mem_inter.mp hz
    obtain ⟨hzl,hzu⟩ := mem_Icc.mp hzr
    exact mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩
  have sub₂ : U ⊆ S ∩ Icc l y := by
    intro z hz
    obtain ⟨hz,hzr⟩ := mem_inter.mp hz
    obtain ⟨hzl,hzu⟩ := mem_Icc.mp hzr
    exact mem_inter.mpr ⟨hz,mem_Icc.mpr (by omega)⟩
  obtain ⟨d,hd⟩ := h.first
  obtain ⟨e,he⟩ := h.last
  have hlu := (mem_Icc.mp (mem_inter.mp hu).2).1
  have hur := (mem_Icc.mp (mem_inter.mp hv).2).2
  have mid {z : ℤ} (hz : z ∈ S) (h₁ : lo U ≤ z) (h₂ : z ≤ hi U) : z ∈ U :=
    mem_inter.mpr ⟨hz,mem_Icc.mpr ⟨hlu.trans h₁,h₂.trans hur⟩⟩
  have hdp := hd.pos
  have hep := he.pos
  have hdu := hd.sep (sub₁ hu) (sub₁ hv) huv
  have heu := he.sep (sub₂ hu) (sub₂ hv) huv
  have hd' := mid (mem_inter.mp (hd.next (sub₁ hu) (sub₁ hv) huv)).1 (by omega) (by omega)
  have he' := mid (mem_inter.mp (he.next (sub₂ hu) (sub₂ hv) huv)).1 (by omega) (by omega)
  have h₁ := hd.sep (sub₁ hu) (sub₁ he') (by omega)
  have h₂ := he.sep (sub₂ hu) (sub₂ hd') (by omega)
  exact h.different w hd he (sub₁ hu) (sub₂ hu) (by omega)

/-- Every residue of a step no greater than c₀ meets the overlap. -/
theorem grid_hit (w : Window n c₀ x l r y) (ha : 0 < a) (ha' : a ≤ c₀) :
    ∃ z ∈ Icc l r, (a : ℤ) ∣ z - x := by
  have h := w.lower
  rw [Int.card_Icc] at h
  have he := Int.emod_add_mul_ediv (r-x) (a:ℤ)
  have h₁ := Int.emod_nonneg (r-x) (by omega : (a:ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (r-x) (by omega : (0:ℤ) < a)
  exact ⟨r - (r-x) % (a:ℤ),mem_Icc.mpr (by omega), (r-x) / (a:ℤ), by omega⟩

theorem proper_half {d : ℕ} (ha : 0 < a) (hd : d ∣ a) (hne : d ≠ a) :
    2*d ≤ a := by
  obtain ⟨k,hk⟩ := hd
  have hk' : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk
      omega
    · simp at hk
      omega
  have := Nat.mul_le_mul_left d hk'
  omega

/-- A common subprogression crossing the anchors has a sufficiently
large step. Otherwise the two restrictions would have the same step. -/
theorem eligible {P : Block} (w : Window n c₀ x l r y) (h : Broken x l r y S)
    (hp : Line P a) (hs : P ⊆ S) (hx : x ∈ P) (hy : y ∈ P) :
    2 * (c₀ + 1) ≤ 3 * a := by
  by_cases ha : a ≤ c₀
  · obtain ⟨z,hz,hdiv⟩ := grid_hit w hp.pos ha
    obtain ⟨hzl,hzr⟩ := mem_Icc.mp hz
    have hxl := w.xl
    have hry := w.ry
    have hzP := hp.fills hx hy (by omega) (by omega) hdiv
    have hzS := hs hzP
    have hz₁ : z ∈ S ∩ Icc x r := mem_inter.mpr ⟨hzS,mem_Icc.mpr (by omega)⟩
    have hz₂ : z ∈ S ∩ Icc l y := mem_inter.mpr ⟨hzS,mem_Icc.mpr (by omega)⟩
    obtain ⟨d,hd⟩ := h.first
    obtain ⟨e,he⟩ := h.last
    have hx₁ : x ∈ S ∩ Icc x r := mem_inter.mpr ⟨hs hx,mem_Icc.mpr (by omega)⟩
    have hy₂ : y ∈ S ∩ Icc l y := mem_inter.mpr ⟨hs hy,mem_Icc.mpr (by omega)⟩
    have ha₁ := hp.sep hx hzP (by omega)
    have ha₂ := hp.sep hzP hy (by omega)
    have hap := hp.pos
    have h₁ : z - (a:ℤ) ∈ S ∩ Icc x r :=
      mem_inter.mpr ⟨hs (hp.prev hx hzP (by omega)),mem_Icc.mpr (by omega)⟩
    have h₂ : z + (a:ℤ) ∈ S ∩ Icc l y :=
      mem_inter.mpr ⟨hs (hp.next hzP hy (by omega)),mem_Icc.mpr (by omega)⟩
    have hda : d ∣ a := Int.natCast_dvd_natCast.mp (by
      rw [show (a:ℤ) = z - (z - (a:ℤ)) by omega]
      exact hd.divides h₁ hz₁)
    have hea : e ∣ a := Int.natCast_dvd_natCast.mp (by
      simpa using he.divides hz₂ h₂)
    have hde := h.different w hd he hz₁ hz₂
    have hsum : 2 * (d+e) ≤ 3*a := by
      have h₃ := Nat.le_of_dvd hap hda
      have h₄ := Nat.le_of_dvd hap hea
      by_cases hh : d = a
      · have := proper_half hap hea (by omega)
        omega
      · have := proper_half hap hda hh
        omega
    have hzC : z ∈ S ∩ Icc l r := mem_inter.mpr ⟨hzS,hz⟩
    have unique := card_le_one.mp (one_overlap w h)
    have hleft : z - (d:ℤ) < l := by
      have hdp := hd.pos
      by_contra! hn
      have hh : z - (d:ℤ) ∈ S ∩ Icc l r :=
        mem_inter.mpr ⟨(mem_inter.mp (hd.prev hx₁ hz₁ (by omega))).1,mem_Icc.mpr (by omega)⟩
      have := unique _ hh _ hzC
      omega
    have hright : r < z + (e:ℤ) := by
      have hep := he.pos
      by_contra! hn
      have hh : z + (e:ℤ) ∈ S ∩ Icc l r :=
        mem_inter.mpr ⟨(mem_inter.mp (he.next hz₂ hy₂ (by omega))).1,mem_Icc.mpr (by omega)⟩
      have := unique _ hzC _ hh
      omega
    have hcard := w.lower
    rw [Int.card_Icc] at hcard
    omega
  · omega


/-- Grid points outside the overlap, excluding the two anchors. -/
def extra (n a : ℕ) (x l r y : ℤ) : Block :=
  residue n a x \ (({x,y} : Block) ∪ Icc l r)

def allowance (n g c₀ a : ℕ) : ℕ :=
  g / a - 1 - (if a ≤ c₀ then 1 else 0) + (n - 1 - g) / a

def steps (g c₀ : ℕ) : Finset ℕ :=
  g.divisors.filter fun a => 2 * (c₀ + 1) ≤ 3 * a

def capacity (n g c₀ : ℕ) : ℕ :=
  2 + ∑ a ∈ steps g c₀, allowance n g c₀ a

theorem Window.inside (w : Window n c₀ x l r y) : Icc l r ⊆ board n := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
  exact mem_board.mpr ⟨w.left.trans (w.xl.le.trans h₁),h₂.trans (w.ry.le.trans w.right)⟩

theorem grid_size (ha : 0 < a) (hx : x ∈ board n) (hd : a ∣ g) :
    (residue n a x).card ≤ 1 + g / a + (n - 1 - g) / a := by
  let R := residue n a x
  have line : Line R a := by
    refine ⟨ha,⟨x,mem_filter.mpr ⟨hx,by simp⟩⟩,?_,?_⟩
    · intro u v hu hv
      simpa using dvd_sub (mem_filter.mp hv).2 (mem_filter.mp hu).2
    intro u v z hu hv huz hzv hd'
    obtain ⟨hu',hu''⟩ := mem_filter.mp hu
    have h₁ := (mem_board.mp hu').1
    have h₂ := (mem_board.mp (mem_filter.mp hv).1).2
    exact mem_filter.mpr ⟨mem_board.mpr ⟨h₁.trans huz,hzv.trans h₂⟩,
      by simpa using dvd_add hd' hu''⟩
  have width := (line.bounds (filter_subset ..)).2.2
  have h : R.card - 1 - g / a ≤ (n - 1 - g) / a := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.sub_mul, Nat.div_mul_cancel hd]
    omega
  change R.card ≤ _
  omega

theorem extra_le (w : Window n c₀ x l r y) (ha : 0 < a)
    (hd : a ∣ (y-x).natAbs) :
    (extra n a x l r y).card ≤ allowance n (y-x).natAbs c₀ a := by
  have hxy := w.xl.trans_le (w.lr.trans w.ry.le)
  have hx : x ∈ board n := mem_board.mpr ⟨w.left,hxy.le.trans w.right⟩
  have hy : y ∈ board n := mem_board.mpr ⟨w.left.trans hxy.le,w.right⟩
  let R := residue n a x
  let D : Block := {x,y} ∪ Icc l r
  have hxr : x ∈ R := mem_filter.mpr ⟨hx,by simp⟩
  have hyr : y ∈ R := mem_filter.mpr ⟨hy,Int.natCast_dvd.mpr hd⟩
  have hpair : ({x,y} : Block) ⊆ R ∩ D := by
    intro z hz
    refine mem_inter.mpr ⟨?_,mem_union_left _ hz⟩
    rcases mem_insert.mp hz with h|h
    · exact h.symm ▸ hxr
    · exact (mem_singleton.mp h).symm ▸ hyr
  have lower : 2 + (if a ≤ c₀ then 1 else 0) ≤ (R ∩ D).card := by
    split
    next h =>
      obtain ⟨z,hz,hdiv⟩ := grid_hit w ha h
      have hzr : z ∈ R ∩ D := mem_inter.mpr
        ⟨mem_filter.mpr ⟨w.inside hz,hdiv⟩,mem_union_right _ hz⟩
      obtain ⟨hz₁,hz₂⟩ := mem_Icc.mp hz
      have hz₃ := w.xl.trans_le hz₁
      have hz₄ := hz₂.trans_lt w.ry
      have sub : insert z ({x,y} : Block) ⊆ R ∩ D := insert_subset hzr hpair
      have hcard := card_le_card sub
      rw [card_insert_of_notMem (by simp [hz₃.ne.symm,hz₄.ne]),card_pair hxy.ne] at hcard
      exact hcard
    next =>
      have hcard := card_le_card hpair
      rw [card_pair hxy.ne] at hcard
      exact hcard
  have hs : R.card ≤ 1 + (y-x).natAbs / a + (n-1-(y-x).natAbs) / a := grid_size ha hx hd
  have hcnt := card_sdiff_add_card_inter R D
  change (R \ D).card ≤ _
  unfold allowance
  omega

/-- Low80, lg:low-private. The clipped contribution q of any member
breaking x,y is at most t. All grid and privacy estimates are derived
from admissibility and the progression restrictions on the two sides. -/
theorem low_private (w : Window n c₀ x l r y) (hi : Inside n G) (hf : Good G)
    (hs : ∀ X ∈ G, L ≤ X.card ∧ Broken x l r y X)
    (q : Block → ℕ) (hq : ∀ X ∈ G, q X ≤ t) :
    let b := capacity n (y-x).natAbs c₀
    (n - c₀ < L - 1 → ∑ X ∈ G, q X = 0) ∧
    (b < L - 1 → ∑ X ∈ G, q X ≤ t * ((n - c₀ - b) / (L - 1 - b))) := by
  let B := steps (y-x).natAbs c₀
  let U := B.biUnion (fun d => extra n d x l r y)
  let V := (board n \ Icc l r) ∩ (({x,y} : Block) ∪ U)
  have xy : x < y := w.xl.trans_le (w.lr.trans w.ry.le)
  have cost : U.card ≤ ∑ d ∈ B, allowance n (y-x).natAbs c₀ d := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro d hd
    have hm := (mem_filter.mp hd).1
    exact extra_le w (Nat.pos_of_mem_divisors hm) (Nat.dvd_of_mem_divisors hm)
  have hV : V.card ≤ capacity n (y-x).natAbs c₀ := by
    have hsub : V ⊆ ({x,y} : Block) ∪ U := inter_subset_right
    have h := (card_le_card hsub).trans (card_union_le ..)
    rw [card_pair xy.ne] at h
    exact h.trans (Nat.add_le_add_left cost 2)
  refine bound_of_cover hi w.inside w.lower (V := V) inter_subset_left hV
    (fun X hX => ⟨(hs X hX).1,one_overlap w (hs X hX).2⟩) ?_ q hq
  intro X hX Y hY hne z hz
  obtain ⟨hzXY,hzC⟩ := mem_sdiff.mp hz
  have hzX := (mem_inter.mp hzXY).1
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hi hX hzX,hzC⟩,?_⟩
  by_cases hzA : z ∈ ({x,y} : Block)
  · exact mem_union_left _ hzA
  obtain ⟨a,ha⟩ := hf hX hY hne
  have hx : x ∈ X ∩ Y := mem_inter.mpr ⟨(hs X hX).2.hx,(hs Y hY).2.hx⟩
  have hy : y ∈ X ∩ Y := mem_inter.mpr ⟨(hs X hX).2.hy,(hs Y hY).2.hy⟩
  have hd : a ∣ (y-x).natAbs := Int.natCast_dvd.mp (ha.divides hx hy)
  have haB : a ∈ B := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,eligible w (hs X hX).2 ha inter_subset_left hx hy⟩
  have hzR : z ∈ residue n a x := mem_filter.mpr ⟨hi hX hzX,ha.divides hx hzXY⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨a,haB,
    mem_sdiff.mpr ⟨hzR,fun h => (mem_union.mp h).elim hzA hzC⟩⟩)


/-- A covering member of the original family supplies the corresponding
trace of another member, even when the cover extends past the interval. -/
theorem covered_trace {F : Family} {A : Block} {u v : ℤ} (hf : Good F)
    (hS : S ∈ F) (hA : A ∈ F) (hne : S ≠ A) (hsub : Icc u v ⊆ A)
    (he : (S ∩ Icc u v).Nonempty) : AP (S ∩ Icc u v) := by
  have hle : u ≤ v := by
    obtain ⟨z,hz⟩ := he
    obtain ⟨hu,hv⟩ := mem_Icc.mp (mem_inter.mp hz).2
    exact hu.trans hv
  have hcut : (S ∩ A) ∩ Icc u v = S ∩ Icc u v := by
    rw [inter_assoc, inter_eq_right.mpr hsub]
  have hn : ((S ∩ A) ∩ Icc u v).Nonempty := by rw [hcut]; exact he
  have hp := ((hf hS hA hne).line.inter (ap_Icc hle) hn).ap
  rw [hcut] at hp
  exact hp

/-- Interface to the two extreme ordinary members. Only their covered
intervals and failure to reach the opposite anchors are needed. -/
theorem broken_of_covers {F : Family} {A B : Block} (w : Window n c₀ x l r y)
    (hf : Good F) (hS : S ∈ F) (hA : A ∈ F) (hB : B ∈ F)
    (hl : Icc x r ⊆ A) (hr : Icc l y ⊆ B) (ha : y ∉ A) (hb : x ∉ B)
    (hx : x ∈ S) (hy : y ∈ S) (hbad : ¬ AP (S ∩ Icc x y)) : Broken x l r y S := by
  refine ⟨hx,hy,?_,?_,hbad⟩
  · exact covered_trace hf hS hA (fun he => ha (he ▸ hy)) hl
      ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨le_rfl,w.xl.le.trans w.lr⟩⟩⟩
  · exact covered_trace hf hS hB (fun he => hb (he ▸ hx)) hr
      ⟨y,mem_inter.mpr ⟨hy,mem_Icc.mpr ⟨w.lr.trans w.ry.le,le_rfl⟩⟩⟩


end
end Conjectures.Erdos272.Middle.LowPrivate
