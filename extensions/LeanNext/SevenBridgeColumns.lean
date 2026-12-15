module

public import LeanNext.SmallHeightFans
public import Conjectures.Erdos272.SpurExtent

/-!
One-label counts for Proposition lg:seven, Section lg:one of large.tex.
At most three labels use several core residues. Two such labels force
a common residue on their cores after deleting the opposite label hits.
This controls repeated occurrences without a case split on the number of
core residues in the family.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset CloseRows ShortBound Holes
open scoped Classical BigOperators
noncomputable section

variable {n k d : ℕ} {G : Family} {Z V S T : Block} {x y z : ℤ}

def res (d : ℕ) (S : Block) := lo (core S) % (d : ℤ)

def Several (G : Family) (d : ℕ) (x : ℤ) : Prop :=
  ∀ r : ℤ, ∃ S ∈ fans G x, res d S ≠ r

theorem res_eq (h : Batch n k 1 d Z G) (hs : S ∈ G) (hx : x ∈ core S) :
    res d S = x % (d : ℤ) :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (mem_column.mp (h.entry hs hx)).2)

private theorem common (h : Batch n k 1 d Z G) (hne : x ≠ y)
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

theorem colors (h : Batch n k 1 d Z G) (hne : x ≠ y)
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

private theorem marked (h : Batch n k 1 d Z G) (hne : x ≠ y)
    (hx : Several G d x) (hy : Several G d y) :
    ∃ S ∈ fans G x, res d S = y % (d : ℤ) := by
  obtain ⟨r,_,_,hr⟩ := colors h hne hx hy
  obtain ⟨S,hs,hs'⟩ := hx r
  exact ⟨S,hs,res_eq h (mem_filter.mp hs).1 ((hr S hs).resolve_left hs')⟩

private theorem equal_class (h : Batch n k 1 d Z G) (hne : x ≠ y)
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

private theorem no_middle (h : Batch n k 1 d Z G)
    (hx : Several G d x) (hy : Several G d y) (hz : Several G d z)
    (hxz : x < z) (hzy : z < y) (he : z % (d : ℤ) = x % (d : ℤ)) : False := by
  obtain ⟨S,hs,hs'⟩ := marked h hxz.ne' hz hx
  obtain ⟨r,ne,_,hr⟩ := colors h hxz.ne' hz hx
  obtain ⟨t,nt,_,ht⟩ := colors h hzy.ne hz hy
  have sx := (hr S hs).resolve_left (fun e => ne (e.symm.trans (hs'.trans he.symm)))
  have sy := (ht S hs).resolve_left (fun e => nt (e.symm.trans (hs'.trans he.symm)))
  have div : (d : ℤ) ∣ z-x := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  exact (mem_sdiff.mp (mem_filter.mp hs).2).2
    ((h.line (mem_filter.mp hs).1).fills sx sy hxz.le hzy.le div)

theorem several_card (h : Batch n k 1 d Z G)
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
  have sub : V ⊆ {a,b} := by
    intro z hz
    simp only [mem_insert,mem_singleton]
    by_contra! no
    have az : a < z := lt_of_le_of_ne (l z hz) no.1.symm
    have zb : z < b := lt_of_le_of_ne (r z hz) no.2
    exact no_middle h (hv a ha) (hv b hb) (hv z hz) az zb ((same z hz).trans (same a ha).symm)
  have := card_le_card sub
  have := card_insert_le a ({b} : Finset ℤ)
  have := card_singleton b
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
