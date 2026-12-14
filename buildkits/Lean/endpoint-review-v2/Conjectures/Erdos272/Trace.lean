module

public import Conjectures.Erdos272.Tau

/-! The least step connecting two points, and a uniform bound for crooked sets through them. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ}

def joins (S : Block) (x y : ℤ) (d : ℕ) : Prop :=
  ∃ P ⊆ S, Line P d ∧ x ∈ P ∧ y ∈ P

theorem joins.exists_of_mem (hx : x ∈ S) (hy : y ∈ S) :
    ∃ d, joins S x y d := by
  obtain ⟨P,hs,⟨d,h⟩,hp,hq,_⟩ := span_repeat hx hy
  exact ⟨d,P,hs,h,hp,hq⟩

theorem joins.dvd (h : joins S x y d) : d ∣ (y-x).natAbs := by
  obtain ⟨_,_,hp,hx,hy⟩ := h
  exact Int.natCast_dvd.mp (hp.divides hx hy)

theorem joins.forces (h : joins S x y d) (hx : x ∈ T) (hy : y ∈ T) (hn : x ≠ y)
    (hd : d ≤ e) (ht : Line T e)
    (hu : joins U x y d) (he : T = S ∩ U) : e = d := by
  obtain ⟨P,ps,hp,xp,yp⟩ := h
  obtain ⟨Q,qu,hq,xq,yq⟩ := hu
  have hdv : e ∣ d := by
    rcases lt_or_gt_of_ne hn with l|l
    · have ht' : x+(d:ℤ) ∈ T := he.symm ▸ mem_inter.mpr
        ⟨ps (hp.next xp yp l),qu (hq.next xq yq l)⟩
      exact Int.natCast_dvd_natCast.mp (by simpa using ht.divides hx ht')
    · have ht' : y+(d:ℤ) ∈ T := he.symm ▸ mem_inter.mpr
        ⟨ps (hp.next yp xp l),qu (hq.next yq xq l)⟩
      exact Int.natCast_dvd_natCast.mp (by simpa using ht.divides hy ht')
  exact le_antisymm (Nat.le_of_dvd hp.pos hdv) hd

def leastJoin (S : Block) (x y : ℤ) (d : ℕ) : Prop :=
  joins S x y d ∧ ∀ j, joins S x y j → d ≤ j

theorem leastJoin.exists_of_mem (hx : x ∈ S) (hy : y ∈ S) :
    ∃ d, leastJoin S x y d := by
  classical
  have h := joins.exists_of_mem hx hy
  exact ⟨Nat.find h,Nat.find_spec h,fun _ => Nat.find_min' h⟩

theorem leastJoin.unique_point (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (hn : x ≠ y)
    (hs' : leastJoin S x y d) (ht' : leastJoin T x y d)
    (hz : z ∈ S) (hz' : z ∈ T) (hbad : ¬ joins S x z d) : S = T := by
  by_contra ne
  obtain ⟨e,he⟩ := hf hs ht ne
  obtain ⟨P,ps,_,xp,yp⟩ := hs'.1
  obtain ⟨Q,qt,_,xq,yq⟩ := ht'.1
  have hx : x ∈ S ∩ T := mem_inter.mpr ⟨ps xp,qt xq⟩
  have hy : y ∈ S ∩ T := mem_inter.mpr ⟨ps yp,qt yq⟩
  have hd := hs'.2 e ⟨_,inter_subset_left,he,hx,hy⟩
  have heq := hs'.1.forces hx hy hn hd he ht'.1 rfl
  subst e
  exact hbad ⟨_,inter_subset_left,he,hx,mem_inter.mpr ⟨hz,hz'⟩⟩

theorem leastJoin.private_point (h : leastJoin S x y d) (hs : ¬ AP S) :
    ∃ z ∈ S, ¬ joins S x z d := by
  obtain ⟨P,ps,hp,xp,_⟩ := h.1
  by_contra! ha
  exact hs (line_of_centre hp.pos (ps xp) (fun z hz _ => ha z hz)).ap

theorem two_fixed (hf : Good F) (hb : Inside n F) (h : Size n t)
    (hx : x ∈ board n) (hy : y ∈ board n) (hn : x ≠ y)
    (hg : G ⊆ crooked F) (h1 : Star G x) (h2 : Star G y) :
    G.card ≤ n*t := by
  have hxy : 0 < (y-x).natAbs ∧ (y-x).natAbs ≤ n := by
    rw [mem_board] at hx hy; omega
  let A := board n ×ˢ (y-x).natAbs.divisors
  apply le_trans (b := A.card) _ (by
    dsimp [A]
    rw [card_product,card_board]
    exact Nat.mul_le_mul_left _ (h.tau _ hxy.2))
  apply count_cert (fun S p => leastJoin S x y p.2 ∧ p.1 ∈ S ∧ ¬ joins S x p.1 p.2)
  · intro S hs
    obtain ⟨hs',ha⟩ := mem_crooked.mp (hg hs)
    obtain ⟨d,hd⟩ := leastJoin.exists_of_mem (h1 hs) (h2 hs)
    obtain ⟨z,hz,hbad⟩ := hd.private_point ha
    exact ⟨(z,d),mem_product.mpr ⟨hb hs' hz,Nat.mem_divisors.mpr ⟨hd.1.dvd,hxy.1.ne'⟩⟩,
      hd,hz,hbad⟩
  · intro S hs T ht p _ hu hv
    exact leastJoin.unique_point hf (mem_crooked.mp (hg hs)).1 (mem_crooked.mp (hg ht)).1 hn
      hu.1 hv.1 hu.2.1 hv.2.1 hu.2.2

theorem Good.hits (hf : Good F) (hs : S ∈ F) (ht : T ∈ F) (h : S.Nonempty) :
    ∃ x ∈ S, x ∈ T := by
  by_cases he : S = T
  · subst T; exact h.imp fun _ hx => ⟨hx,hx⟩
  exact hf.meets hs ht he

def smalls (F : Family) (t : ℕ) := F.filter (fun S => S.card ≤ t^40)
def heavy (F : Family) (t : ℕ) := (crooked F).filter (fun S => t^40 < S.card)

@[simp] theorem mem_smalls : S ∈ smalls F t ↔ S ∈ F ∧ S.card ≤ t^40 := mem_filter
@[simp] theorem mem_heavy : S ∈ heavy F t ↔ S ∈ crooked F ∧ t^40 < S.card := mem_filter
theorem smalls_sub (F : Family) (t : ℕ) : smalls F t ⊆ F := filter_subset ..

theorem two_small_losses (hf : Good F) (hb : Inside n F) (h : Size n t) (hf2 : 2 ≤ F.card)
    (hs : S ∈ smalls F t) (hn : ¬ ∃ c ∈ board n, Star (smalls F t) c) :
    (crooked (smalls F t)).card ≤ n*t^81 := by
  let C := crooked (smalls F t)
  have sub : C ⊆ crooked F := fun _ hu =>
    mem_crooked.mpr ⟨smalls_sub F t (mem_crooked.mp hu).1,(mem_crooked.mp hu).2⟩
  have csub : C ⊆ F := fun _ hu => (mem_crooked.mp (sub hu)).1
  have one : ∀ x ∈ S, (through C x).card ≤ t^40*(n*t) := by
    intro x hx
    have hxb := hb (smalls_sub F t hs) hx
    obtain ⟨T,ht,htx⟩ : ∃ T ∈ smalls F t, x ∉ T := by
      by_contra! h'
      exact hn ⟨x,hxb,fun _ => h' _⟩
    apply le_trans _ (Nat.mul_le_mul_right (n*t) (mem_smalls.mp ht).2)
    apply count_cover_le (fun y => through (through C x) y)
    · intro U hu
      have hu' := csub (through_sub C x hu)
      obtain ⟨y,hy,hu''⟩ := hf.hits (smalls_sub F t ht) hu' (hf.ne hf2 (smalls_sub F t ht))
      exact ⟨y,hy,mem_through.mpr ⟨hu,hu''⟩⟩
    intro y hy
    have hcy := through_sub (through C x) y
    exact two_fixed hf hb h hxb (hb (smalls_sub F t ht) hy) (fun he => htx (he.symm ▸ hy))
      (hcy.trans ((through_sub C x).trans sub))
      ((star_through C x).sub hcy) (star_through ..)
  have all : C.card ≤ S.card*(t^40*(n*t)) := by
    apply count_cover_le (through C) _ _ one
    intro U hu
    obtain ⟨x,hx,hu'⟩ := hf.hits (smalls_sub F t hs) (csub hu) (hf.ne hf2 (smalls_sub F t hs))
    exact ⟨x,hx,mem_through.mpr ⟨hu,hu'⟩⟩
  exact (all.trans (Nat.mul_le_mul_right _ (mem_smalls.mp hs).2)).trans
    (le_of_eq (by ring))

theorem small_centre (hf : Good F) (hb : Inside n F) (h : Size n t) (hf2 : 2 ≤ F.card)
    (hm : n*t^81 < (crooked (smalls F t)).card) :
    ∃ c ∈ board n, Star (smalls F t) c := by
  obtain ⟨S,hs⟩ := card_pos.mp (Nat.zero_lt_of_lt hm)
  by_contra hn
  exact hm.not_ge (two_small_losses hf hb h hf2 (mem_crooked.mp hs).1 hn)

end
end Conjectures.Erdos272
