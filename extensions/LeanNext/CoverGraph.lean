module

public import Lean272.TwoPairs

/-! The graph in pairs.tex, Lemma lem:pairs-graph, and the cover count
in paper/guide/tex/partition.tex, equation partition:covers. The only numerical
input is a local estimate on crooked avoiders through a prescribed pair
with at most two additional vertices excluded. The threshold M is left
variable so that both choices of the local estimate can be used. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.CoverGraph
open Finset WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {V B Y S : Block} {U F : Family} {M n : ℕ}
variable {E : ℤ → ℤ → Prop} {a b d e x y z c u : ℤ}

/-- Simple undirected graph on V with no vertex common to all edges. -/
structure Graph (V : Block) (E : ℤ → ℤ → Prop) : Prop where
  flip : ∀ {a b}, E a b → E b a
  ne : ∀ {a b}, E a b → a ≠ b
  left : ∀ {a b}, E a b → a ∈ V
  avoid : ∀ x, ∃ a b, E a b ∧ x ≠ a ∧ x ≠ b

def Cover (E : ℤ → ℤ → Prop) (S : Block) : Prop :=
  ∀ ⦃a b⦄, E a b → a ∈ S ∨ b ∈ S

def Covers (E : ℤ → ℤ → Prop) (U : Family) : Prop :=
  ∀ S ∈ U, Cover E S

def Matching (E : ℤ → ℤ → Prop) : Prop :=
  ∀ ⦃x y z⦄, E x y → E x z → y = z

def Separate (E : ℤ → ℤ → Prop) : Prop :=
  ∃ a b d e, E a b ∧ E d e ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e

def Triangle (E : ℤ → ℤ → Prop) : Prop :=
  ∃ a b d, E a b ∧ E a d ∧ E b d ∧
    ∀ ⦃x y⦄, E x y → x ∈ ({a,b,d} : Block)

/-- In the absence of disjoint edges an edge missing a must go through b. -/
theorem Graph.neighbor (g : Graph V E) (h : ¬ Separate E) (ab : E a b) :
    ∃ d, E b d ∧ a ≠ d := by
  obtain ⟨d,e,de,ad,ae⟩ := g.avoid a
  by_cases bd : b = d
  · subst d
    exact ⟨e,de,ae⟩
  by_cases be : b = e
  · subst e
    exact ⟨d,g.flip de,ad⟩
  exact (h ⟨a,b,d,e,ab,de,ad,ae,bd,be⟩).elim

/-- The triangle conclusion also rules out all further edges.
The remaining vertices of V may be isolated. -/
theorem Graph.classify (g : Graph V E) : Separate E ∨ Triangle E := by
  by_cases h : Separate E
  · exact Or.inl h
  obtain ⟨a,b,ab,_,_⟩ := g.avoid 0
  obtain ⟨d,bd,ad'⟩ := g.neighbor h ab
  obtain ⟨e,ae,be'⟩ := g.neighbor h (g.flip ab)
  have de : d = e := by
    by_contra ne
    exact h ⟨b,d,a,e,bd,ae,(g.ne ab).symm,be',ad'.symm,ne⟩
  subst e
  refine Or.inr ⟨a,b,d,ab,ae,bd,?_⟩
  intro x y xy
  by_contra hx
  have xa : x ≠ a := fun eq => hx (by simp [eq])
  have xb : x ≠ b := fun eq => hx (by simp [eq])
  have xd : x ≠ d := fun eq => hx (by simp [eq])
  by_cases ya : y = a
  · subst y
    exact h ⟨x,a,b,d,xy,bd,xb,xd,g.ne ab,g.ne ae⟩
  by_cases yb : y = b
  · subst y
    exact h ⟨x,b,a,d,xy,ae,xa,xd,(g.ne ab).symm,g.ne bd⟩
  exact h ⟨x,y,a,b,xy,ab,xa,xb,ya,yb⟩

/-- The rows in a fixed pair class after excluding Z. -/
def rows (U : Family) (a b : ℤ) (Z : Block) : Family :=
  U.filter (fun S => a ∈ S ∧ b ∈ S ∧ ∀ t ∈ Z, t ∉ S)

/-- Local input of Lemmas lem:pairs-clipped and lem:pairs-size. -/
def Price (V : Block) (U : Family) (M : ℕ) : Prop :=
  ∀ a b : ℤ, a ≠ b → ∀ Z : Block, Z ⊆ V → Z.card ≤ 2 →
    a ∉ Z → b ∉ Z → (rows U a b Z).card ≤ M - Z.card

theorem Price.base (p : Price V U M) (ab : a ≠ b) :
    (rows U a b ∅).card ≤ M := by
  simpa using p a b ab ∅ (empty_subset _) (by simp) (by simp) (by simp)

theorem Price.one (p : Price V U M) (ab : a ≠ b) (xv : x ∈ V)
    (ax : a ≠ x) (bx : b ≠ x) : (rows U a b {x}).card ≤ M - 1 := by
  simpa using p a b ab {x} (singleton_subset_iff.mpr xv)
    (by simp) (by simp [ax]) (by simp [bx])

theorem Price.two (p : Price V U M) (ab : a ≠ b) (xv : x ∈ V) (yv : y ∈ V)
    (xy : x ≠ y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    (rows U a b {x,y}).card ≤ M - 2 := by
  simpa [xy] using p a b ab {x,y} (insert_subset xv (singleton_subset_iff.mpr yv))
    (by simp [xy]) (by simp [ax,ay]) (by simp [bx,by'])

/-- First hits on the two edges. The four classes exclude zero, one,
one and two vertices respectively. -/
theorem Graph.separated_bound (g : Graph V E) (cv : Covers E U)
    (p : Price V U M) (hm : 2 ≤ M) (h : Separate E) : U.card ≤ 4*M - 4 := by
  obtain ⟨a,b,d,e,ab,de,ad,ae,bd,be⟩ := h
  let A := rows U a d ∅
  let D := rows U a e {d}
  let H := rows U b d {a}
  let K := rows U b e {a,d}
  have ha : A.card ≤ M := p.base ad
  have hd : D.card ≤ M - 1 := p.one ae (g.left de) ad (g.ne de).symm
  have hh : H.card ≤ M - 1 := p.one bd (g.left ab) (g.ne ab).symm ad.symm
  have hk : K.card ≤ M - 2 := p.two be (g.left ab) (g.left de) ad
    (g.ne ab).symm bd ae.symm (g.ne de).symm
  have sub : U ⊆ (A ∪ D) ∪ (H ∪ K) := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      apply mem_union.mpr
      by_cases sd : d ∈ S
      · exact Or.inl (by simp [A,rows,hs,sa,sd])
      have se := (cv S hs de).resolve_left sd
      exact Or.inr (by simp [D,rows,hs,sa,se,sd])
    right
    have sb := (cv S hs ab).resolve_left sa
    apply mem_union.mpr
    by_cases sd : d ∈ S
    · exact Or.inl (by simp [H,rows,hs,sb,sd,sa])
    have se := (cv S hs de).resolve_left sd
    exact Or.inr (by simp [K,rows,hs,sb,se,sa,sd])
  have h₁ := (card_le_card sub).trans (card_union_le (A ∪ D) (H ∪ K))
  have h₂ := card_union_le A D
  have h₃ := card_union_le H K
  omega

/-- Assign covers containing all three vertices to the first pair. -/
theorem Graph.triangle_bound (g : Graph V E) (cv : Covers E U)
    (p : Price V U M) (hm : 2 ≤ M) (h : Triangle E) : U.card ≤ 3*M - 2 := by
  obtain ⟨a,b,d,ab,ad,bd,_⟩ := h
  let A := rows U a b ∅
  let D := rows U a d {b}
  let H := rows U b d {a}
  have ha : A.card ≤ M := p.base (g.ne ab)
  have hd : D.card ≤ M - 1 := p.one (g.ne ad) (g.left bd) (g.ne ab) (g.ne bd).symm
  have hh : H.card ≤ M - 1 := p.one (g.ne bd) (g.left ab) (g.ne ab).symm (g.ne ad).symm
  have sub : U ⊆ (A ∪ D) ∪ H := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      apply mem_union.mpr
      by_cases sb : b ∈ S
      · exact Or.inl (by simp [A,rows,hs,sa,sb])
      have sd := (cv S hs bd).resolve_left sb
      exact Or.inr (by simp [D,rows,hs,sa,sd,sb])
    have sb := (cv S hs ab).resolve_left sa
    have sd := (cv S hs ad).resolve_left sa
    exact Or.inr (by simp [H,rows,hs,sb,sd,sa])
  have h₁ := (card_le_card sub).trans (card_union_le (A ∪ D) H)
  have h₂ := card_union_le A D
  omega

theorem Graph.total (g : Graph V E) (cv : Covers E U)
    (p : Price V U M) (hm : 2 ≤ M) : U.card ≤ 4*M - 4 := by
  rcases g.classify with h | h
  · exact g.separated_bound cv p hm h
  have := g.triangle_bound cv p hm h
  omega

/-- An edge avoiding x gives a two-class bound on the covers through x. -/
theorem Graph.through (g : Graph V E) (cv : Covers E U) (p : Price V U M)
    (hm : 1 ≤ M) (x : ℤ) : (U.filter (fun S => x ∈ S)).card ≤ 2*M - 1 := by
  obtain ⟨a,b,ab,xa,xb⟩ := g.avoid x
  have h₁ := p.base xa
  have h₂ := p.one xb (g.left ab) xa (g.ne ab).symm
  have sub : U.filter (fun S => x ∈ S) ⊆ rows U x a ∅ ∪ rows U x b {a} := by
    intro S hs
    obtain ⟨hu,hx⟩ := mem_filter.mp hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · exact Or.inl (by simp [rows,hu,hx,sa])
    have sb := (cv S hu ab).resolve_left sa
    exact Or.inr (by simp [rows,hu,hx,sb,sa])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Missing a vertex of degree at least two forces its two neighbours
and also saves the missed vertex. This gives the sharper 3M−2 cutoff. -/
theorem Graph.matching (g : Graph V E) (cv : Covers E U) (p : Price V U M)
    (hm : 1 ≤ M) (large : 3*M - 2 < U.card) : Matching E := by
  intro x y z xy xz
  by_contra yz
  have h₁ := g.through cv p hm x
  have h₂ := p.one yz (g.left xy) (g.ne xy).symm (g.ne xz).symm
  have sub : U ⊆ U.filter (fun S => x ∈ S) ∪ rows U y z {x} := by
    intro S hs
    apply mem_union.mpr
    by_cases sx : x ∈ S
    · exact Or.inl (mem_filter.mpr ⟨hs,sx⟩)
    have sy := (cv S hs xy).resolve_left sx
    have sz := (cv S hs xz).resolve_left sx
    exact Or.inr (by simp [rows,hs,sy,sz,sx])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Above 2M two distinct vertices have at most one common neighbour.
Otherwise a cover takes both vertices on at least one diagonal. -/
theorem Graph.common_unique (_g : Graph V E) (cv : Covers E U)
    (p : Price V U M) (large : 2*M < U.card)
    (ab : a ≠ b) (ad : E a d) (bd : E b d) (ae : E a e) (be : E b e) :
    d = e := by
  by_contra de
  have h₁ := p.base ab
  have h₂ := p.base de
  have sub : U ⊆ rows U a b ∅ ∪ rows U d e ∅ := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · by_cases sb : b ∈ S
      · exact Or.inl (by simp [rows,hs,sa,sb])
      have sd := (cv S hs bd).resolve_left sb
      have se := (cv S hs be).resolve_left sb
      exact Or.inr (by simp [rows,hs,sd,se])
    have sd := (cv S hs ad).resolve_left sa
    have se := (cv S hs ae).resolve_left sa
    exact Or.inr (by simp [rows,hs,sd,se])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- The actual unordered edge set, with no double counting of orientations. -/
def edges (V : Block) (E : ℤ → ℤ → Prop) : Family :=
  (powersetCard 2 V).filter (fun S => ∃ a b, E a b ∧ S = {a,b})

theorem Graph.edge_mem (g : Graph V E) (ab : E a b) :
    ({a,b} : Block) ∈ edges V E := by
  have h := g.ne ab
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (g.left ab)
    (singleton_subset_iff.mpr (g.left (g.flip ab))),by simp [h]⟩,a,b,ab,rfl⟩

theorem Graph.matching_card (g : Graph V E) (ma : Matching E) (hv : Cover E B) :
    (edges V E).card ≤ B.card := by
  have mates : ∀ x : ℤ, ∃ y : ℤ, ∀ z, E x z → z = y := by
    intro x
    by_cases h : ∃ y, E x y
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ hz => ma hz hy⟩
    exact ⟨x,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose f hf using mates
  have sub : edges V E ⊆ B.image (fun x => ({x,f x} : Block)) := by
    intro S hs
    obtain ⟨a,b,ab,rfl⟩ := (mem_filter.mp hs).2
    rcases hv ab with ha | hb
    · exact mem_image.mpr ⟨a,ha,by rw [← hf a b ab]⟩
    refine mem_image.mpr ⟨b,hb,?_⟩
    rw [← hf b a (g.flip ab)]
    ext t
    simp only [mem_insert,mem_singleton,or_comm]
  exact (card_le_card sub).trans card_image_le

/-- An edge is a triple off the centre, or one of the star edges
supplied by a pair through the centre. The subset test allows either. -/
def adj (F : Family) (n : ℕ) (c x y : ℤ) : Prop :=
  x ∈ (board n).erase c ∧ y ∈ (board n).erase c ∧ x ≠ y ∧
    ∃ T ∈ F, c ∈ T ∧ T.erase c ⊆ ({x,y} : Block)

def avoidRows (F : Family) (c : ℤ) : Family := avoids (crooked F) c

def triples (F : Family) : Family := (crooked F).filter fun T => T.card = 3

theorem avoider_cover (w : Witness F n c B) (hs : S ∈ avoids F c) :
    Cover (adj F n c) S := by
  intro a b hab
  obtain ⟨_,_,_,T,ht,_,sub⟩ := hab
  obtain ⟨hf,hc⟩ := mem_avoids.mp hs
  obtain ⟨x,hx,hxt⟩ := w.good.hits hf ht (w.good.ne w.many hf)
  have ne : x ≠ c := fun he => hc (he ▸ hx)
  have hx' := sub (mem_erase.mpr ⟨ne,hxt⟩)
  rw [mem_insert,mem_singleton] at hx'
  rcases hx' with rfl | rfl
  · exact Or.inl hx
  · exact Or.inr hx

theorem crooked_covers (w : Witness F n c B) :
    Covers (adj F n c) (avoidRows F c) := by
  intro S hs
  obtain ⟨hf,hc⟩ := mem_avoids.mp hs
  exact avoider_cover w (mem_avoids.mpr ⟨(mem_crooked.mp hf).1,hc⟩)

theorem through_c (w : Witness F n c B) (high : 3 < B.card)
    (hs : S ∈ F) (small : S.card ≤ 3) : c ∈ S := by
  by_contra hn
  exact high.not_ge ((w.lower S (mem_avoids.mpr ⟨hs,hn⟩)).trans small)

/-- Every vertex is missed by an edge. A pair through c supplies a
whole star, so its free endpoint can be chosen outside the two forbidden
vertices. The avoiding row B itself supplies enough spare vertices. -/
theorem graph (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) :
    Graph ((board n).erase c) (adj F n c) := by
  refine ⟨?_,fun h => h.2.2.1,fun h => h.1,?_⟩
  · intro a b hab
    obtain ⟨ha,hb,ne,T,ht,hc,sub⟩ := hab
    refine ⟨hb,ha,ne.symm,T,ht,hc,?_⟩
    intro x hx
    have := sub hx
    simpa only [mem_insert,mem_singleton,or_comm] using this
  intro x
  have miss : ∃ T ∈ F, T.card ≤ 3 ∧ x ∉ T.erase c := by
    by_cases hx : x = c
    · subst x
      exact ⟨Y,(mem_avoids.mp r.misses).1,hk.le,notMem_erase _ _⟩
    obtain ⟨T,ht,hn,hk'⟩ := r.rest x hx
    exact ⟨T,ht,hk'.trans hk.le,fun h => hn (mem_erase.mp h).2⟩
  obtain ⟨T,ht,sz,miss⟩ := miss
  have hc := through_c w high ht sz
  have hsub : T.erase c ⊆ (board n).erase c := by
    intro z hz
    obtain ⟨ne,ht'⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨ne,w.inside ht ht'⟩
  have hcard := card_erase_of_mem hc
  have lo := TwoPairs.row_two_le w ht
  by_cases eq : (T.erase c).card = 2
  · obtain ⟨a,b,ab,hpair⟩ := card_eq_two.mp eq
    rw [hpair] at hsub miss
    have xa : x ≠ a := fun h => miss (by simp [h])
    have xb : x ≠ b := fun h => miss (by simp [h])
    exact ⟨a,b,⟨hsub (by simp),hsub (by simp),ab,T,ht,hc,by simp [hpair]⟩,xa,xb⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (T.erase c).card = 1 by omega)
  rw [ha] at hsub miss
  have xa : x ≠ a := fun h => miss (mem_singleton.mpr h)
  have spare : ∃ b ∈ B, x ≠ b ∧ a ≠ b := by
    by_contra! h
    have sub : B ⊆ ({x,a} : Block) := by
      intro b hb
      by_cases xb : x = b
      · exact mem_insert.mpr (.inl xb.symm)
      exact mem_insert.mpr (.inr (mem_singleton.mpr (h b hb xb).symm))
    have hle := card_le_card sub
    have he : ({x,a} : Block).card = 2 := by simp [xa]
    omega
  obtain ⟨b,hb,xb,ab⟩ := spare
  obtain ⟨hf,hn⟩ := mem_avoids.mp w.misses
  have hb' : b ∈ (board n).erase c :=
    mem_erase.mpr ⟨fun eq => hn (eq ▸ hb),w.inside hf hb⟩
  refine ⟨a,b,⟨hsub (mem_singleton_self _),hb',ab,T,ht,hc,?_⟩,xa,xb⟩
  rw [ha]
  exact singleton_subset_iff.mpr (mem_insert_self ..)

/-- Every crooked triple comes from an edge, with the same centre.
This counts even the edges added by pairs only once. -/
theorem triples_le_edges (w : Witness F n c B) (high : 3 < B.card)
    (g : Graph ((board n).erase c) (adj F n c)) :
    (triples F).card ≤ (edges ((board n).erase c) (adj F n c)).card := by
  have sub : triples F ⊆ (edges ((board n).erase c) (adj F n c)).image
      (fun P => insert c P) := by
    intro T ht
    obtain ⟨hs,h3⟩ := mem_filter.mp ht
    have hf := (mem_crooked.mp hs).1
    have hc := through_c w high hf h3.le
    refine mem_image.mpr ⟨T.erase c,?_,insert_erase hc⟩
    have hcard : (T.erase c).card = 2 := by rw [card_erase_of_mem hc,h3]
    obtain ⟨a,b,ab,hpair⟩ := card_eq_two.mp hcard
    have hs' : ({a,b} : Block) ⊆ (board n).erase c := by
      rw [← hpair]
      intro z hz
      obtain ⟨ne,ht'⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨ne,w.inside hf ht'⟩
    rw [hpair]
    exact g.edge_mem (a := a) (b := b) ⟨hs' (by simp),hs' (by simp),ab,T,hf,hc,by simp [hpair]⟩
  exact (card_le_card sub).trans card_image_le

/-- The pair case is stronger than excluding a four-cycle. Every
avoider contains the other endpoint of the pair. -/
theorem pair_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 1 ≤ M)
    (hx : ({c,x} : Block) ∈ F) : (avoidRows F c).card ≤ 2*M - 1 := by
  have h := (graph w r hk high).through (crooked_covers w) p hm x
  refine (card_le_card ?_).trans h
  intro S hs
  obtain ⟨ht,hc⟩ := mem_avoids.mp hs
  have hf := (mem_crooked.mp ht).1
  obtain ⟨z,hz,hz'⟩ := w.good.hits hf hx (w.good.ne w.many hf)
  rw [mem_insert,mem_singleton] at hz'
  rcases hz' with rfl | rfl
  · exact (hc hz).elim
  exact mem_filter.mpr ⟨hs,hz⟩

/-- Count and matching consequences at any valid local price. -/
theorem bounds (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card)
    (p : Price ((board n).erase c) (avoidRows F c) M) (hm : 2 ≤ M) :
    (avoidRows F c).card ≤ 4*M - 4 ∧
      (3*M - 2 < (avoidRows F c).card →
        Matching (adj F n c) ∧ (triples F).card ≤ B.card) := by
  have g := graph w r hk high
  have cv := crooked_covers w
  refine ⟨g.total cv p hm,fun large => ?_⟩
  have ma := g.matching cv p (by omega) large
  exact ⟨ma,(triples_le_edges w high g).trans (g.matching_card ma (avoider_cover w w.misses))⟩

/-- The piecewise price in equation eq:pairs-M. -/
def price (n h : ℕ) : ℕ := n - h + if h ≤ (if n ≤ 60 then 6 else 28) then 1 else 0

/-- The two displayed conclusions in the reader's partition:covers. -/
theorem partition_covers (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card) (cap : B.card ≤ 1 + n/2)
    (p : Price ((board n).erase c) (avoidRows F c) (price n B.card)) :
    (avoidRows F c).card ≤ 4 * price n B.card - 4 ∧
      (3 * price n B.card < (avoidRows F c).card → (triples F).card ≤ B.card) := by
  have hm : 2 ≤ price n B.card := by
    unfold price
    omega
  obtain ⟨hu,ht⟩ := bounds w r hk high p hm
  exact ⟨hu,fun large => (ht (by omega)).2⟩

/-- Neighbourhood restricted to the finite vertex set. -/
def neighbors (V : Block) (E : ℤ → ℤ → Prop) (x : ℤ) : Block :=
  V.filter (fun y => E x y)

theorem Graph.swap (g : Graph V E) (f : ℤ → ℕ) :
    (∑ x ∈ V, ∑ y ∈ neighbors V E x, f y) =
      ∑ y ∈ V, (neighbors V E y).card * f y := by
  unfold neighbors
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have flip (x : ℤ) : (if E x y then f y else 0) = (if E y x then f y else 0) := by
    by_cases h : E x y
    · rw [ite_eq_left h,ite_eq_left (g.flip h)]
    rw [ite_eq_right h,ite_eq_right (fun h' => h (g.flip h'))]
  simp_rw [flip]
  rw [← sum_filter,sum_const,smul_eq_mul]

/-- Each edge has two endpoints. The incident edges at a point are
in bijection with the neighbours of that point. -/
theorem Graph.handshake (g : Graph V E) :
    (∑ x ∈ V, (neighbors V E x).card) = 2 * (edges V E).card := by
  have local_count (x : ℤ) : (neighbors V E x).card =
      ∑ S ∈ edges V E, if x ∈ S then 1 else 0 := by
    let f := fun y : ℤ => ({x,y} : Block)
    have inj : Set.InjOn f (↑(neighbors V E x) : Set ℤ) := by
      intro y hy z _ he
      have ne : y ≠ x := (g.ne (mem_filter.mp hy).2).symm
      have yz : y ∈ f z := he ▸ (show y ∈ f y by simp [f])
      simpa [f,ne] using yz
    have eq : (edges V E).filter (fun S => x ∈ S) = (neighbors V E x).image f := by
      ext S
      constructor
      · intro hs
        obtain ⟨ht,hx⟩ := mem_filter.mp hs
        obtain ⟨a,b,ab,rfl⟩ := (mem_filter.mp ht).2
        rw [mem_insert,mem_singleton] at hx
        rcases hx with h | h
        · subst a
          exact mem_image.mpr ⟨b,mem_filter.mpr ⟨g.left (g.flip ab),ab⟩,rfl⟩
        subst b
        refine mem_image.mpr ⟨a,mem_filter.mpr ⟨g.left ab,g.flip ab⟩,?_⟩
        ext z
        simp only [f,mem_insert,mem_singleton,or_comm]
      intro hs
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨g.edge_mem (mem_filter.mp hy).2,mem_insert_self ..⟩
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,eq,card_image_iff.mpr inj]
  have both (S : Block) (hs : S ∈ edges V E) :
      (∑ x ∈ V, if x ∈ S then 1 else 0) = 2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hs).1
    have eq : V.filter (fun x => x ∈ S) = S := by
      ext x
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,sz]
  simp_rw [local_count]
  rw [sum_comm,sum_congr rfl both,sum_const,smul_eq_mul,mul_comm]

/-- The second neighbours reached by different first steps are
disjoint after the starting point has been removed. -/
theorem Graph.wedges (g : Graph V E) (cv : Covers E U)
    (p : Price V U M) (large : 2*M < U.card) :
    (∑ x ∈ V, (neighbors V E x).card * (neighbors V E x).card) ≤
      V.card * (V.card - 1) + ∑ x ∈ V, (neighbors V E x).card := by
  let D := neighbors V E
  have at_x (x : ℤ) (hx : x ∈ V) :
      (∑ y ∈ D x, (D y).card) ≤ (V.card - 1) + (D x).card := by
    let tails := fun y => (D y).erase x
    have hd : Set.PairwiseDisjoint (↑(D x) : Set ℤ) tails := by
      intro y hy z hz yz
      apply disjoint_left.mpr
      intro t hty htz
      obtain ⟨tx,ty⟩ := mem_erase.mp hty
      have tz := (mem_erase.mp htz).2
      exact yz (g.common_unique cv p large tx.symm (mem_filter.mp hy).2
        (g.flip (mem_filter.mp ty).2) (mem_filter.mp hz).2 (g.flip (mem_filter.mp tz).2))
    have sub : (D x).biUnion tails ⊆ V.erase x := by
      intro t ht
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp ht
      obtain ⟨ne,ty⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨ne,(mem_filter.mp ty).1⟩
    have eq (y : ℤ) (hy : y ∈ D x) : (D y).card = (tails y).card + 1 := by
      have hxy : x ∈ D y := mem_filter.mpr ⟨hx,g.flip (mem_filter.mp hy).2⟩
      exact (card_erase_add_one hxy).symm
    rw [sum_congr rfl eq,sum_add_distrib,← card_biUnion hd,sum_const,smul_eq_mul,mul_one]
    have h := card_le_card sub
    rw [card_erase_of_mem hx] at h
    exact Nat.add_le_add_right h _
  have h := sum_le_sum at_x
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  rw [← g.swap (fun y => (neighbors V E y).card)]
  exact h

/-- Integer Cauchy, obtained by summing 2ab ≤ a²+b² over ordered pairs. -/
theorem mean_square (V : Block) (d : ℤ → ℕ) :
    (∑ x ∈ V, d x) * (∑ x ∈ V, d x) ≤ V.card * ∑ x ∈ V, d x * d x := by
  have pair (s t : ℕ) : s*t + t*s ≤ s*s + t*t := by
    rcases le_total s t with hs | ht
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hs
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  let total := ∑ x ∈ V, d x
  let sq := ∑ x ∈ V, d x * d x
  have row (x : ℤ) (_ : x ∈ V) : d x * total + total * d x ≤
      V.card * (d x * d x) + sq := by
    have h := sum_le_sum (s := V) fun y _ => pair (d x) (d y)
    rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      sum_const,smul_eq_mul] at h
    exact h
  have h := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    ← Finset.mul_sum,sum_const,smul_eq_mul] at h
  change total * total + total * total ≤ V.card * sq + V.card * sq at h
  change total * total ≤ V.card * sq
  omega

/-- A smaller edge count still satisfies the quadratic test. -/
theorem decrease {s t N A : ℕ} (hs : s*s ≤ N*(A+s)) (ht : t ≤ s) :
    t*t ≤ N*(A+t) := by
  rcases le_total t N with h | h
  · exact Nat.mul_le_mul h (Nat.le_add_left _ _)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,← Nat.add_assoc A t d,Nat.mul_add N (A+t) d] at hs
  have := Nat.mul_le_mul_right d h
  omega

/-- The C4-free edge bound in an integer form. Its positive root
is N(1+√(4N−3))/4, where N is the size of the vertex set. -/
theorem Graph.quadratic (g : Graph V E) (cv : Covers E U) (p : Price V U M)
    (large : 2*M < U.card) {t : ℕ} (ht : t ≤ (edges V E).card) :
    (2*t)*(2*t) ≤ V.card * (V.card * (V.card - 1) + 2*t) := by
  have h := (mean_square V (fun x => (neighbors V E x).card)).trans
    (Nat.mul_le_mul_left _ (g.wedges cv p large))
  rw [g.handshake] at h
  exact decrease h (Nat.mul_le_mul_left 2 ht)

theorem triple_quadratic (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 3 < B.card)
    (p : Price ((board n).erase c) (avoidRows F c) M)
    (large : 2*M < (avoidRows F c).card) :
    (2*(triples F).card)*(2*(triples F).card) ≤
      (n-1) * ((n-1) * (n-1-1) + 2*(triples F).card) := by
  have g := graph w r hk high
  have h := g.quadratic (crooked_covers w) p large (triples_le_edges w high g)
  rw [card_erase_of_mem w.point,card_board] at h
  exact h

end
end Conjectures.Erdos272.Middle.CoverGraph
