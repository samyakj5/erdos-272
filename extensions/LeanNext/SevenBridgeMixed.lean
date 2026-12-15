module

public import LeanNext.SevenBridgeColumns

/-!
Incompatible one-label rows across the two steps d and 2d.
Use residues modulo d for both steps. The equal-residue argument
uses the divisibility of the larger step by the smaller one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridgeMixed
open Finset CloseRows ShortBound Holes
open SevenBridge (res Several)
open scoped Classical
noncomputable section

variable {n k d : ℕ} {A G : Family} {V S T : Block} {p x y z : ℤ}

def Mixed (G : Family) (d : ℕ) (x : ℤ) : Prop :=
  ∃ S ∈ atStep G 1 d, x ∈ fringe S ∧
    ∃ T ∈ atStep G 1 (2*d), x ∈ fringe T ∧ res d S ≠ res d T

private def rows (G : Family) (d : ℕ) :=
  atStep G 1 d ∪ atStep G 1 (2*d)

private structure Chain (d : ℕ) (G : Family) : Prop where
  good : Good G
  ne : ∀ ⦃S⦄, S ∈ G → S.Nonempty
  count : ∀ ⦃S⦄, S ∈ G → (fringe S).card ≤ 1
  steps : ∀ ⦃S⦄, S ∈ G → step (core S) = d ∨ step (core S) = 2*d

private theorem make (l : Data n k A G p) (hk : 6 ≤ k) (hd : 0 < d) :
    Chain d (rows G d) := by
  have h1 := l.make (by omega : 3*1+2 ≤ k) hd
  have h2 := l.make (by omega : 3*1+2 ≤ k) (by omega : 0 < 2*d)
  have sub : rows G d ⊆ G := union_subset
    ((filter_subset ..).trans (filter_subset ..))
    ((filter_subset ..).trans (filter_subset ..))
  refine ⟨l.good.sub (sub.trans subset_union_left),?_,?_,?_⟩
  · intro S hs
    exact (mem_union.mp hs).elim (fun h => h1.ne h) (fun h => h2.ne h)
  · intro S hs
    exact (mem_union.mp hs).elim (fun h => h1.count h) (fun h => h2.count h)
  intro S hs
  rcases mem_union.mp hs with h | h
  · exact .inl (mem_filter.mp h).2
  exact .inr (mem_filter.mp h).2

private theorem many (hx : Mixed G d x) : Several (rows G d) d x := by
  obtain ⟨S,hs,sx,T,ht,tx,ne⟩ := hx
  intro r
  by_cases eq : res d S = r
  · exact ⟨T,mem_filter.mpr ⟨mem_union_right _ ht,tx⟩,fun h => ne (eq.trans h.symm)⟩
  exact ⟨S,mem_filter.mpr ⟨mem_union_left _ hs,sx⟩,eq⟩

private theorem multiple {i j : ℕ} (ai : i = d ∨ i = 2*d) (aj : j = d ∨ j = 2*d)
    (le : i ≤ j) : (i : ℤ) ∣ (j : ℤ) := by
  by_cases eq : i = j
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩

private theorem line (h : Chain d G) (hs : S ∈ G) : Line (core S) (step (core S)) :=
  (core_longest (h.ne hs)).ap.line

private theorem res_eq (h : Chain d G) (hs : S ∈ G) (hx : x ∈ core S) :
    res d S = x % (d : ℤ) := by
  have st := h.steps hs
  have dv := multiple (show d = d ∨ d = 2*d from .inl rfl) st (by omega)
  have lp := line h hs
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (dv.trans (lp.divides hx (lo_mem lp.ne))))

private theorem common (h : Chain d G) (hne : x ≠ y)
    (hs : S ∈ fans G x) (ht : T ∈ fans G y)
    (hsy : y ∉ core S) (htx : x ∉ core T) : res d S = res d T := by
  obtain ⟨sg,sx⟩ := mem_filter.mp hs
  obtain ⟨tg,ty⟩ := mem_filter.mp ht
  have sf : (fringe S).card ≤ 1 := h.count sg
  have tf : (fringe T).card ≤ 1 := h.count tg
  obtain ⟨z,zs,zt⟩ := h.good.hits sg tg (h.ne sg)
  have zc : z ∈ core S := by
    by_contra no
    have eq := card_le_one.mp sf z (mem_sdiff.mpr ⟨zs,no⟩) x sx
    have zx : x ∈ T := eq ▸ zt
    exact hne (card_le_one.mp tf x (mem_sdiff.mpr ⟨zx,htx⟩) y ty)
  have zd : z ∈ core T := by
    by_contra no
    have eq := card_le_one.mp tf z (mem_sdiff.mpr ⟨zt,no⟩) y ty
    exact hsy (eq ▸ zc)
  exact (res_eq h sg zc).trans (res_eq h tg zd).symm

private theorem colors (h : Chain d G) (hne : x ≠ y)
    (hx : Several G d x) (hy : Several G d y) :
    ∃ r : ℤ, r ≠ x % (d : ℤ) ∧ r ≠ y % (d : ℤ) ∧
      ∀ S ∈ fans G x, res d S = r ∨ y ∈ core S := by
  obtain ⟨T,ht,htx⟩ := hy (x % (d : ℤ))
  have avoid : x ∉ core T := fun hm => htx (res_eq h (mem_filter.mp ht).1 hm)
  have rule (S : Block) (hs : S ∈ fans G x) : res d S = res d T ∨ y ∈ core S :=
    or_iff_not_imp_right.mpr (fun no => common h hne hs ht no avoid)
  obtain ⟨S,hs,hne'⟩ := hx (res d T)
  have mark := (rule S hs).resolve_left hne'
  have eq := res_eq h (mem_filter.mp hs).1 mark
  exact ⟨_,htx,fun e => hne' (eq.trans e.symm),rule⟩

private theorem marked (h : Chain d G) (hne : x ≠ y)
    (hx : Several G d x) (hy : Several G d y) :
    ∃ S ∈ fans G x, res d S = y % (d : ℤ) := by
  obtain ⟨r,_,_,hr⟩ := colors h hne hx hy
  obtain ⟨S,hs,hs'⟩ := hx r
  exact ⟨S,hs,res_eq h (mem_filter.mp hs).1 ((hr S hs).resolve_left hs')⟩

private theorem equal_class (h : Chain d G) (hne : x ≠ y)
    (hx : Several G d x) (hy : Several G d y)
    (eq : x % (d : ℤ) = y % (d : ℤ)) (hz : Several G d z) :
    z % (d : ℤ) = x % (d : ℤ) := by
  by_contra no
  have xz : x ≠ z := fun e => no (e ▸ rfl)
  obtain ⟨r,_,_,hr⟩ := colors h hne hx hy
  obtain ⟨S,hs,es⟩ := marked h xz hx hz
  have zr : z % (d : ℤ) = r := by
    rcases hr S hs with yes | yes
    · exact es.symm.trans yes
    exact False.elim (no (es.symm.trans ((res_eq h (mem_filter.mp hs).1 yes).trans eq.symm)))
  obtain ⟨t,tx,tz,ht⟩ := colors h xz hx hz
  obtain ⟨T,ht',ne⟩ := hx (z % (d : ℤ))
  have tt : res d T = t := (ht T ht').resolve_right fun hz' =>
    ne (res_eq h (mem_filter.mp ht').1 hz')
  rcases hr T ht' with e | e
  · exact tz (tt.symm.trans (e.trans zr.symm))
  exact tx (tt.symm.trans ((res_eq h (mem_filter.mp ht').1 e).trans eq.symm))

/-- If all marked labels agree modulo d, a witness of the same
core residue as the label must contain every other label in its core. -/
private theorem contains_others (h : Chain d G) (hv : ∀ t ∈ V, Several G d t)
    (same : ∀ t ∈ V, t % (d : ℤ) = x % (d : ℤ))
    (hz : z ∈ V) (ha : y ∈ V) (ne : z ≠ y) :
    ∃ S ∈ G, z ∈ fringe S ∧ ∀ t ∈ V, z ≠ t → t ∈ core S := by
  obtain ⟨S,hs,es⟩ := marked h ne (hv z hz) (hv y ha)
  have matchZ := es.trans ((same y ha).trans (same z hz).symm)
  refine ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2,?_⟩
  intro t ht zt
  obtain ⟨r,ne',_,rule⟩ := colors h zt (hv z hz) (hv t ht)
  exact (rule S hs).resolve_left (fun eq => ne' (eq.symm.trans matchZ))

/-- Among two strictly interior labels, use the row with the
smaller step. The other row forces divisibility of its label's
distance from the first endpoint. Filling traps the label. -/
private theorem at_most_one (h : Chain d G) (hv : ∀ t ∈ V, Several G d t)
    (same : ∀ t ∈ V, t % (d : ℤ) = x % (d : ℤ))
    {a b : ℤ} (ha : a ∈ V) (hb : b ∈ V) :
    (V.filter fun t => a < t ∧ t < b).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz,az,zb⟩ := mem_filter.mp hz
  obtain ⟨hw,aw,wb⟩ := mem_filter.mp hw
  by_contra ne
  obtain ⟨S,sg,sz,insideS⟩ := contains_others h hv same hz ha az.ne'
  obtain ⟨T,tg,tw,insideT⟩ := contains_others h hv same hw ha aw.ne'
  have ls := line h sg
  have lt := line h tg
  have sa := insideS a ha az.ne'
  have ta := insideT a ha aw.ne'
  rcases le_total (step (core S)) (step (core T)) with le | le
  · have dv := multiple (h.steps sg) (h.steps tg) le
    have diff := dv.trans (lt.divides ta (insideT z hz (Ne.symm ne)))
    exact (mem_sdiff.mp sz).2 (ls.fills sa (insideS b hb zb.ne) az.le zb.le diff)
  have dv := multiple (h.steps tg) (h.steps sg) le
  have diff := dv.trans (ls.divides sa (insideS w hw ne))
  exact (mem_sdiff.mp tw).2 (lt.fills ta (insideT b hb wb.ne) aw.le wb.le diff)

private theorem several_card (h : Chain d G)
    (hv : ∀ x ∈ V, Several G d x) : V.card ≤ 3 := by
  let tag := fun x : ℤ => x % (d : ℤ)
  by_cases inj : Set.InjOn tag (V : Set ℤ)
  · by_cases sm : V.card ≤ 1
    · omega
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < V.card)
    obtain ⟨r,_,_,rule⟩ := colors h ne (hv x hx) (hv y hy)
    have sub : V.image tag ⊆ {tag x,tag y,r} := by
      intro v hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      simp only [mem_insert,mem_singleton]
      by_cases eq : x = z
      · exact .inl (congrArg tag eq.symm)
      obtain ⟨S,hs,hs'⟩ := marked h eq (hv x hx) (hv z hz)
      rcases rule S hs with e | e
      · exact .inr (.inr (hs'.symm.trans e))
      exact .inr (.inl (hs'.symm.trans (res_eq h (mem_filter.mp hs).1 e)))
    have sz := card_le_card sub
    rw [card_image_of_injOn inj] at sz
    have := card_insert_le (tag x) ({tag y,r} : Finset ℤ)
    have := card_insert_le (tag y) ({r} : Finset ℤ)
    have := card_singleton r
    omega
  unfold Set.InjOn at inj
  push Not at inj
  obtain ⟨x,hx,y,hy,eq,ne⟩ := inj
  have same (z : ℤ) (hz : z ∈ V) := equal_class h ne (hv x hx) (hv y hy) eq (hv z hz)
  have pos : V.Nonempty := ⟨x,hx⟩
  obtain ⟨a,ha,l⟩ := exists_min_image V id pos
  obtain ⟨b,hb,r⟩ := exists_max_image V id pos
  let M := V.filter fun t => a < t ∧ t < b
  have small : M.card ≤ 1 := at_most_one h hv same ha hb
  have sub : V ⊆ insert a (insert b M) := by
    intro z hz
    rw [mem_insert,mem_insert]
    by_cases left : z = a
    · exact .inl left
    by_cases right : z = b
    · exact .inr (.inl right)
    have az : a < z := lt_of_le_of_ne (l z hz) (Ne.symm left)
    have zb : z < b := lt_of_le_of_ne (r z hz) right
    exact .inr (.inr (mem_filter.mpr ⟨hz,az,zb⟩))
  have sz := card_le_card sub
  have first := card_insert_le a (insert b M)
  have last := card_insert_le b M
  omega

theorem sharp (l : Data n k A G p) (hk : 6 ≤ k) (hd : 0 < d) (V : Block)
    (mixed : ∀ x ∈ V, Mixed G d x) : V.card ≤ 3 :=
  several_card (make l hk hd) (fun x hx => many (mixed x hx))

theorem bound (l : Data n k A G p) (hk : 6 ≤ k) (hd : 0 < d) (V : Block)
    (mixed : ∀ x ∈ V, Mixed G d x) : V.card ≤ 12 :=
  (sharp l hk hd V mixed).trans (by decide)

end
end Conjectures.Erdos272.Middle.SevenBridgeMixed
