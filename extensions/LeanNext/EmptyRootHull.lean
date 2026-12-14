module

public import LeanNext.TripleCore

/-! The integer grid calculation in twentyone.tex, Proposition prop:twentyone.
This proves the forced-hull prices and their first-hit sum in empty.go, cap.
For the fixed-progression estimate (pairs.tex, lem:pairs-fixed) we give a
short-board proof. The only possible duplicate payments involve incomparable
divisors of a step at most ten. The step-two claimant can be moved inside.
The project board starts at one, so mask bit i has coordinate i+1. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.EmptyRootHull
open Finset TripleCore
open scoped Classical BigOperators
noncomputable section

variable {n m d e r : ℕ} {H S T P D U : Block} {F G R : Family} {a b v z t : ℤ}

/-! A least step is taken only among divisors of the step of H. This
restriction is essential when H has more than two terms. -/

structure Ticket (H S : Block) (m d : ℕ) (z : ℤ) : Prop where
  ray : joins S (lo H) (hi H) d
  dv : d ∣ m
  least : ∀ r, joins S (lo H) (hi H) r → r ∣ m → d ≤ r
  mem : z ∈ S
  omitted : ¬ joins S (lo H) z d

theorem ticket_exists (h : Line H m) (hs : H ⊆ S) (hc : ¬ AP S) :
    ∃ d z, Ticket H S m d z := by
  have ex : ∃ d, joins S (lo H) (hi H) d ∧ d ∣ m :=
    ⟨m, ⟨H, hs, h, lo_mem h.ne, hi_mem h.ne⟩, dvd_refl _⟩
  obtain ⟨j, dv⟩ := Nat.find_spec ex
  obtain ⟨z, hz, ho⟩ : ∃ z ∈ S, ¬ joins S (lo H) z (Nat.find ex) := by
    by_contra! all
    exact hc (line_of_centre (PairRay.join_pos j) (hs (lo_mem h.ne))
      (fun w hw _ => all w hw)).ap
  exact ⟨_, z, j, dv, fun _ hj hd => Nat.find_min' ex ⟨hj, hd⟩, hz, ho⟩

theorem Ticket.not_inner (u : Ticket H S m d z)
    (hl : lo H ≤ z) (hr : z ≤ hi H) (hd : (d : ℤ) ∣ z - lo H) : False := by
  obtain ⟨Q, hq, line, xq, yq⟩ := u.ray
  exact u.omitted ⟨Q, hq, line, xq, line.fills xq yq hl hr hd⟩

theorem Ticket.out (u : Ticket H S m d z) (h : Line H m) : z ∉ H := by
  intro hz
  exact u.not_inner (lo_le hz) (le_hi hz)
    (dvd_trans (Int.natCast_dvd_natCast.mpr u.dv) (h.divides (lo_mem h.ne) hz))

theorem Ticket.strict (u : Ticket H S m d z) (h : Line H m) (hc : 3 ≤ H.card)
    (hp : Line P r) (hs : H ⊆ P) (ht : P ⊆ S) (hz : z ∈ P) : d < r := by
  have hx := hs (lo_mem h.ne)
  have le := u.least r ⟨P, ht, hp, hx, hs (hi_mem h.ne)⟩
    (hp.dvd_of_subset h hs (by omega))
  refine lt_of_le_of_ne le ?_
  rintro rfl
  exact u.omitted ⟨P, ht, hp, hx, hz⟩

private theorem half (dv : d ∣ m) (lt : d < m) : 2 * d ≤ m := by
  have := Nat.le_of_dvd (show 0 < m - d by omega) (Nat.dvd_sub dv (dvd_refl d))
  omega

private theorem small_steps (pm : 0 < m) (hm : m ≤ 10) (hd : d ∣ m) (he : e ∣ m)
    (hr : r ∣ m) (pd : 0 < d) (pe : 0 < e) (ld : d < r) (le : e < r)
    (nd : ¬ d ∣ e) (ne : ¬ e ∣ d) :
    r = m ∧ 6 ≤ m ∧ (d = 2 ∨ e = 2) := by
  have rm := Nat.le_of_dvd pm hr
  have dl : 2 ≤ d := by
    by_contra! h
    exact nd (by rw [show d = 1 by omega]; exact one_dvd _)
  have el : 2 ≤ e := by
    by_contra! h
    exact ne (by rw [show e = 1 by omega]; exact one_dvd _)
  have du : d ≤ 5 := by have := half hd (by omega); omega
  have eu : e ≤ 5 := by have := half he (by omega); omega
  have key : 6 ≤ m ∧ (d = 2 ∨ e = 2) ∧ (m ≤ 2*d ∨ m ≤ 2*e) := by
    interval_cases d <;> interval_cases e <;> omega
  refine ⟨?_, key.1, key.2.1⟩
  by_contra hn
  have := half hr (by omega)
  omega

private theorem collision (h : Line H m) (hc : 3 ≤ H.card) (hm : m ≤ 10)
    (hs : H ⊆ S) (ht : H ⊆ T) (ap : AP (S ∩ T))
    (u : Ticket H S m d z) (w : Ticket H T m e z) :
    d ≠ e ∧ 6 ≤ m ∧ (m : ℤ) ∣ z - lo H ∧ (d = 2 ∨ e = 2) := by
  obtain ⟨r, line⟩ := ap
  have sub : H ⊆ S ∩ T := subset_inter hs ht
  have hz := mem_inter.mpr ⟨u.mem, w.mem⟩
  have ld := u.strict h hc line sub inter_subset_left hz
  have le := w.strict h hc line sub inter_subset_right hz
  have xy := card_ge_two.mp (show 2 ≤ H.card by omega)
  have pd := PairRay.join_pos u.ray
  have pe := PairRay.join_pos w.ray
  have nd : ¬ d ∣ e := by
    intro dv
    have co := PairRay.subray u.ray dv w.ray.dvd pe
    exact le.not_ge (Nat.le_of_dvd pe (PairRay.common_dvd xy co w.ray line))
  have ne : ¬ e ∣ d := by
    intro dv
    have co := PairRay.subray w.ray dv u.ray.dvd pd
    exact ld.not_ge (Nat.le_of_dvd pd (PairRay.common_dvd xy u.ray co line))
  obtain ⟨rfl, big, two⟩ := small_steps h.pos hm u.dv w.dv
    (line.dvd_of_subset h sub (by omega)) pd pe ld le nd ne
  exact ⟨fun eq => nd (dvd_of_eq eq), big, line.divides (sub (lo_mem h.ne)) hz, two⟩

private theorem wide (h : Line H m) (hc : 3 ≤ H.card) :
    2 * (m : ℤ) ≤ hi H - lo H := by
  rw [h.width]
  exact mul_le_mul_of_nonneg_right (by omega) (by omega)

private theorem distant (h : Line H m) (hz : z ∉ H) (dv : (m : ℤ) ∣ z - lo H) :
    z + m ≤ lo H ∨ hi H + m ≤ z := by
  by_cases hl : z < lo H
  · have ds : (m : ℤ) ∣ lo H - z := by simpa using dvd_neg.mpr dv
    have := Int.le_of_dvd (by omega : 0 < lo H - z) ds
    omega
  have hr : hi H < z := by
    by_contra! hr
    exact hz ((h.mem_iff (lo_mem h.ne)).mpr ⟨by omega, hr, dv⟩)
  have ds : (m : ℤ) ∣ z - hi H := by
    simpa using dvd_sub dv (h.divides (lo_mem h.ne) (hi_mem h.ne))
  have := Int.le_of_dvd (by omega : 0 < z - hi H) ds
  omega

/-- A progression of at least three terms with step at least six can
have only one additional term of its residue on this board. -/
private theorem one_extra (h : Line H m) (hc : 3 ≤ H.card) (big : 6 ≤ m)
    (hn : n ≤ 21) (boardH : H ⊆ board n) (bz : z ∈ board n) (bt : t ∈ board n)
    (hz : z ∉ H) (ht : t ∉ H) (dz : (m : ℤ) ∣ z - lo H) (dt : (m : ℤ) ∣ t - lo H) :
    z = t := by
  have b := h.bounds boardH
  have width := wide h hc
  have left := distant h hz dz
  have right := distant h ht dt
  rw [mem_board] at bz bt
  rcases lt_trichotomy z t with l | l | l
  · have ds : (m : ℤ) ∣ t - z := by simpa using dvd_sub dt dz
    have := Int.le_of_dvd (by omega : 0 < t - z) ds
    omega
  · exact l
  have ds : (m : ℤ) ∣ z - t := by simpa using dvd_sub dz dt
  have := Int.le_of_dvd (by omega : 0 < z - t) ds
  omega

private theorem shifted_mem (h : Line H m) (hc : 3 ≤ H.card) (big : 6 ≤ m)
    (u : Ticket H S m 2 z) : lo H + 2 ∈ S ∧ lo H + 2 ∉ H := by
  obtain ⟨Q, hq, line, xq, yq⟩ := u.ray
  have xy := card_ge_two.mp (show 2 ≤ H.card by omega)
  refine ⟨hq (by simpa using line.next xq yq xy), ?_⟩
  intro inside
  have := h.sep (lo_mem h.ne) inside (by omega)
  omega

private theorem shifted_free (h : Line H m) (hc : 3 ≤ H.card) (big : 6 ≤ m)
    (hs : H ⊆ S) (ht : H ⊆ T) (ap : AP (S ∩ T))
    (u : Ticket H S m 2 z) (w : Ticket H T m e (lo H + 2)) : False := by
  obtain ⟨r, line⟩ := ap
  have sub : H ⊆ S ∩ T := subset_inter hs ht
  have hz := mem_inter.mpr ⟨(shifted_mem h hc big u).1, w.mem⟩
  have lt := w.strict h hc line sub inter_subset_right hz
  have le := line.sep (sub (lo_mem h.ne)) hz (by omega)
  have pe := PairRay.join_pos w.ray
  have width := wide h hc
  exact w.not_inner (by omega) (by omega) (by rw [show e = 1 by omega]; simp)

def Shift (H : Block) (m d : ℕ) (z : ℤ) : Prop :=
  6 ≤ m ∧ (m : ℤ) ∣ z - lo H ∧ d = 2

def Pays (H : Block) (m : ℕ) (S : Block) (v : ℤ) : Prop :=
  (∃ z, Ticket H S m 2 z ∧ Shift H m 2 z ∧ v = lo H + 2) ∨
  (∃ d, Ticket H S m d v ∧ ¬ Shift H m d v)

/-- Fixed-progression bound with arbitrary holes on any board up to 21. -/
theorem fixed_hull (hf : Good G) (hb : Inside n G) (hn : n ≤ 21)
    (h : Line H m) (hc : 3 ≤ H.card) (hs : ∀ S ∈ G, H ⊆ S)
    (off : ∀ S ∈ G, ∀ v ∈ S, v ∉ D) (bad : ∀ S ∈ G, ¬ AP S) :
    G.card ≤ (board n \ (H ∪ D)).card := by
  have avail (S : Block) (hS : S ∈ G) (v : ℤ) (hv : v ∈ S) (out : v ∉ H) :
      v ∈ board n \ (H ∪ D) :=
    mem_sdiff.mpr ⟨hb hS hv, fun a => (mem_union.mp a).elim out (off S hS v hv)⟩
  apply count_cert (Pays H m)
  · intro S hS
    obtain ⟨d, z, u⟩ := ticket_exists h (hs S hS) (bad S hS)
    by_cases sh : Shift H m d z
    · obtain ⟨big, dv, rfl⟩ := sh
      obtain ⟨inS, out⟩ := shifted_mem h hc big u
      exact ⟨_, avail S hS _ inS out, Or.inl ⟨z, u, ⟨big, dv, rfl⟩, rfl⟩⟩
    exact ⟨z, avail S hS z u.mem (u.out h), Or.inr ⟨d, u, sh⟩⟩
  intro S hS T hT v _ u w
  by_contra ne
  have Hs := hs S hS
  have Ht := hs T hT
  have boardH := Hs.trans (hb hS)
  have hm : m ≤ 10 := by
    have b := h.bounds boardH
    have width := wide h hc
    omega
  rcases u with ⟨z, u, sh, rfl⟩ | ⟨d, u, ns⟩
  · rcases w with ⟨t, w, sw, _⟩ | ⟨e, w, _⟩
    · have eq := one_extra h hc sh.1 hn boardH (hb hS u.mem) (hb hT w.mem)
        (u.out h) (w.out h) sh.2.1 sw.2.1
      subst t
      exact (collision h hc hm Hs Ht (hf hS hT ne) u w).1 rfl
    exact shifted_free h hc sh.1 Hs Ht (hf hS hT ne) u w
  rcases w with ⟨t, w, sw, rfl⟩ | ⟨e, w, nt⟩
  · exact shifted_free h hc sw.1 Ht Hs (hf hT hS (Ne.symm ne)) w u
  obtain ⟨_, big, dv, two⟩ := collision h hc hm Hs Ht (hf hS hT ne) u w
  exact two.elim (fun hd => ns ⟨big, dv, hd⟩) (fun he => nt ⟨big, dv, he⟩)

/-! The progression generated by the two anchors and a new hit. -/

def gap (a b v : ℤ) : ℕ := Nat.gcd (b-a).natAbs (v-a).natAbs

def hull (a b v : ℤ) : Block :=
  (Icc (min a (min b v)) (max a (max b v))).filter fun w => (gap a b v : ℤ) ∣ w-a

theorem hull_contains (a b v : ℤ) : ({a,b,v} : Block) ⊆ hull a b v := by
  intro w hw
  rw [mem_insert, mem_insert, mem_singleton] at hw
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩
  rcases hw with rfl | rfl | rfl
  · simp
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)

theorem hull_line (hab : a ≠ b) (v : ℤ) : Line (hull a b v) (gap a b v) := by
  have pos : 0 < gap a b v :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (show 0 < (b-a).natAbs by omega)
  refine ⟨pos, ⟨a, hull_contains a b v (by simp)⟩, ?_, ?_⟩
  · intro x y hx hy
    simpa using dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2
  intro x y w hx hy xl yr dv
  have bx := mem_Icc.mp (mem_filter.mp hx).1
  have by' := mem_Icc.mp (mem_filter.mp hy).1
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by
    simpa using dvd_add dv (mem_filter.mp hx).2⟩

theorem hull_least (hp : AP P) (ha : a ∈ P) (hb : b ∈ P) (hv : v ∈ P) :
    hull a b v ⊆ P := by
  have dv : step P ∣ gap a b v := Nat.dvd_gcd
    (Int.natCast_dvd.mp (hp.line.divides ha hb)) (Int.natCast_dvd.mp (hp.line.divides ha hv))
  intro w hw
  obtain ⟨bounds, dw⟩ := mem_filter.mp hw
  rw [mem_Icc] at bounds
  have ba := And.intro (lo_le ha) (le_hi ha)
  have bb := And.intro (lo_le hb) (le_hi hb)
  have bv := And.intro (lo_le hv) (le_hi hv)
  exact (hp.line.mem_iff ha).mpr ⟨by omega, by omega,
    dvd_trans (Int.natCast_dvd_natCast.mpr dv) dw⟩

/-- The test uses every required row, including those appended later. -/
def fee (n : ℕ) (R : Family) (H D : Block) : ℕ :=
  if (∀ x ∈ D, x ∉ H) ∧ (∀ Q ∈ R, Q ⊆ H → AP Q) then
    max 1 (n - (H ∪ D).card)
  else 1

/-- More than one row forces the hull in every row. Both obstructions
in the verifier are then impossible, even for a required row itself. -/
theorem hit_price (hf : Good F) (hb : Inside n F) (hn : n ≤ 21)
    (hr : R ⊆ F) (hd : D ⊆ board n) (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) :
    Cost F (fun S => Pinned a b D S ∧ v ∈ S) (fee n R (hull a b v) D) := by
  intro G gs all
  by_cases lone : G.card ≤ 1
  · exact lone.trans (by unfold fee; split <;> omega)
  have sub : G ⊆ F := fun _ h => (mem_crooked.mp (gs h)).1
  have other (Q : Block) : ∃ T ∈ G, Q ≠ T := by
    by_contra! same
    exact lone (card_le_one.mpr fun S hs T ht => (same S hs).symm.trans (same T ht))
  have force (S : Block) (hs : S ∈ G) : hull a b v ⊆ S := by
    obtain ⟨T, ht, ne⟩ := other S
    obtain ⟨⟨as', bs, _⟩, vs⟩ := all S hs
    obtain ⟨⟨at', bt, _⟩, vt⟩ := all T ht
    exact (hull_least (hf (sub hs) (sub ht) ne) (mem_inter.mpr ⟨as', at'⟩)
      (mem_inter.mpr ⟨bs, bt⟩) (mem_inter.mpr ⟨vs, vt⟩)).trans inter_subset_left
  obtain ⟨S, hs, _⟩ := other ∅
  have clear : ∀ x ∈ D, x ∉ hull a b v :=
    fun x hx hv => (all S hs).1.2.2 x hx (force S hs hv)
  have pass : ∀ Q ∈ R, Q ⊆ hull a b v → AP Q := by
    intro Q hq hsub
    obtain ⟨T, ht, ne⟩ := other Q
    have ap := hf (hr hq) (sub ht) ne
    rw [inter_eq_left.mpr (hsub.trans (force T ht))] at ap
    exact ap
  have size : 3 ≤ (hull a b v).card := by
    have sz : ({a,b,v} : Block).card = 3 := by simp [hab, hav, hbv]
    exact sz ▸ card_le_card (hull_contains a b v)
  have bound := fixed_hull (D := D) (hf.sub sub) (hb.sub sub) hn (hull_line hab v)
    size force (fun T ht x hx dx => (all T ht).1.2.2 x dx hx)
    (fun _ ht => (mem_crooked.mp (gs ht)).2)
  have inside := union_subset ((force S hs).trans (hb (sub hs))) hd
  rw [card_sdiff_of_subset inside, card_board] at bound
  rw [fee, ite_eq_left ⟨clear, pass⟩]
  exact bound.trans (le_max_right _ _)

/-- Earlier eligible hits in the low-bit order are now forbidden. -/
def prior (U D : Block) (v : ℤ) : Block := D ∪ ((U \ D).filter fun x => x < v)

def splitFee (n : ℕ) (R : Family) (a b : ℤ) (D U : Block) : ℕ :=
  ∑ v ∈ U \ D, fee n R (hull a b v) (prior U D v)

theorem split_price (hf : Good F) (hb : Inside n F) (hn : n ≤ 21)
    (hr : R ⊆ F) (hd : D ⊆ board n) (hab : a ≠ b)
    (hu : U ∈ R) (ha : a ∉ U) (hm : b ∉ U) :
    Cost F (Pinned a b D) (splitFee n R a b D U) := by
  intro G gs all
  let part := fun v => G.filter fun S => Pinned a b (prior U D v) S ∧ v ∈ S
  have cover : G.card ≤ ∑ v ∈ U \ D, (part v).card := by
    apply count_cover part
    intro S hs
    obtain ⟨sa, sb, off⟩ := all S hs
    have ne : U ≠ S := fun eq => ha (eq.symm ▸ sa)
    have meet := (hf (hr hu) (mem_crooked.mp (gs hs)).1 ne).ne
    obtain ⟨v, hv, least⟩ := exists_min_image (U ∩ S) id meet
    obtain ⟨vu, vs⟩ := mem_inter.mp hv
    refine ⟨v, mem_sdiff.mpr ⟨vu, fun dv => off v dv vs⟩,
      mem_filter.mpr ⟨hs, ⟨sa, sb, ?_⟩, vs⟩⟩
    intro x hx xs
    rcases mem_union.mp hx with dx | prev
    · exact off x dx xs
    obtain ⟨xd, lt⟩ := mem_filter.mp prev
    exact lt.not_ge (least x (mem_inter.mpr ⟨(mem_sdiff.mp xd).1, xs⟩))
  refine cover.trans (sum_le_sum ?_)
  intro v hv
  have vu := (mem_sdiff.mp hv).1
  have hp : prior U D v ⊆ board n := by
    intro x hx
    rcases mem_union.mp hx with dx | prev
    · exact hd dx
    exact hb (hr hu) (mem_sdiff.mp (mem_filter.mp prev).1).1
  exact hit_price hf hb hn hr hp hab (fun eq => ha (eq.symm ▸ vu))
    (fun eq => hm (eq.symm ▸ vu)) (part v) ((filter_subset ..).trans gs)
    (fun _ hs => (mem_filter.mp hs).2)

def alternatives (n : ℕ) (R : Family) (a b : ℤ) (D : Block) : Finset ℕ :=
  insert (n - (D.card + 2))
    ((R.filter fun U => a ∉ U ∧ b ∉ U).image (splitFee n R a b D))

def cap (n : ℕ) (R : Family) (a b : ℤ) (D : Block) : ℕ :=
  (alternatives n R a b D).min' ⟨_, mem_insert_self ..⟩

/-- The minimum of the pair price and every admissible first-hit price.
No assumption on how the anchors or the required rows were obtained. -/
theorem cap_price (hf : Good F) (hb : Inside n F) (hn : n ≤ 21)
    (hr : R ⊆ F) (hd : D ⊆ board n) (hab : a ≠ b) :
    Cost F (Pinned a b D) (cap n R a b D) := by
  have best : cap n R a b D ∈ alternatives n R a b D := min'_mem ..
  rcases mem_insert.mp best with base | split
  · rw [base]
    exact pinned_price hf hb hab hd _ rfl
  obtain ⟨U, hu, eq⟩ := mem_image.mp split
  obtain ⟨ur, ha, hm⟩ := mem_filter.mp hu
  rw [← eq]
  exact split_price hf hb hn hr hd hab ur ha hm

end
end Conjectures.Erdos272.Middle.EmptyRootHull
