module

public import LeanNext.LargeLabel

/-!
Height sixteen, two labels. For a label off the grid, a spanning
progression forces one of three sums for the pair of core points.
Pairs of any given sum are disjoint. Only the sum of the two endpoints
of the core can give a perfect matching, so the three sums exclude at
most 7 + 6 + 6 pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSixteenOffGrid
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q T : Block} {y u v a b : ℤ} {d e : ℕ}

private def sums (u v : ℤ) : Block := {u+u,u+v,v+v}

private theorem forced (lp : Line P d) (off : ¬ (d:ℤ) ∣ y-lo P)
    (extra : X \ P = {u,v}) (lq : Line Q e) (sq : Q ⊆ X) (qy : y ∈ Q)
    (pa : a ∈ P) (pb : b ∈ P) (qa : a ∈ Q) (qb : b ∈ Q) (lt : a < b) :
    a+b ∈ sums u v := by
  have bad : ¬ (d : ℤ) ∣ (e : ℤ) := by
    intro dv
    apply off
    have k := dvd_add (dvd_trans dv (lq.divides qa qy)) (lp.divides (lo_mem lp.ne) pa)
    simpa using k
  have l : a+(e:ℤ) ∈ X \ P := by
    refine mem_sdiff.mpr ⟨sq (lq.next qa qb lt),?_⟩
    intro h
    exact bad (by simpa using lp.divides pa h)
  have r : b-(e:ℤ) ∈ X \ P := by
    refine mem_sdiff.mpr ⟨sq (lq.prev qa qb lt),?_⟩
    intro h
    exact bad (by simpa using lp.divides h pb)
  rw [extra,mem_insert,mem_singleton] at l r
  rw [sums,mem_insert,mem_insert,mem_singleton]
  omega

private theorem ends (h : T.card = 2) :
    lo T ∈ T ∧ hi T ∈ T ∧ lo T < hi T ∧ T = {lo T,hi T} := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have lt := card_ge_two.mp h.ge
  refine ⟨lo_mem ne,hi_mem ne,lt,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (lo_mem ne) (singleton_subset_iff.mpr (hi_mem ne))
  rw [card_pair lt.ne,h]

private def fiber (P : Block) (s : ℤ) : Family :=
  (powersetCard 2 P).filter fun T => lo T + hi T = s

/-- A sum and either endpoint recover the entire unordered pair. -/
private theorem used (P A : Block) (s : ℤ) (sub : ∀ T ∈ fiber P s, T ⊆ A) :
    (fiber P s).card * 2 ≤ A.card := by
  apply count_pack (fun T : Block => T)
  · exact sub
  · intro T ht U hu z hz hz'
    obtain ⟨hT,t⟩ := mem_filter.mp ht
    obtain ⟨hU,u'⟩ := mem_filter.mp hu
    obtain ⟨_,_,lt,et⟩ := ends (mem_powersetCard.mp hT).2
    obtain ⟨_,_,lu,eu⟩ := ends (mem_powersetCard.mp hU).2
    rw [et,mem_insert,mem_singleton] at hz
    rw [eu,mem_insert,mem_singleton] at hz'
    have l : lo T = lo U := by omega
    have r : hi T = hi U := by omega
    exact et.trans ((show ({lo T,hi T} : Block) = {lo U,hi U} by rw [l,r]).trans eu.symm)
  intro T ht
  exact (mem_powersetCard.mp (mem_filter.mp ht).1).2.ge

private theorem per_sum (size : P.card = 14) (s : ℤ) :
    (fiber P s).card ≤ 7 ∧ (s = lo P + hi P ∨ (fiber P s).card ≤ 6) := by
  have ne := card_pos.mp (by omega : 0 < P.card)
  have basic := used P P s (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).1)
  refine ⟨by omega,?_⟩
  rcases lt_trichotomy s (lo P + hi P) with low | eq | high
  · have sub : ∀ T ∈ fiber P s, T ⊆ P.erase (hi P) := by
      intro T ht z hz
      obtain ⟨hT,total⟩ := mem_filter.mp ht
      obtain ⟨inc,sz⟩ := mem_powersetCard.mp hT
      have left := lo_le (inc (ends sz).1)
      have right := le_hi hz
      exact mem_erase.mpr ⟨by omega,inc hz⟩
    have lim := used P _ s sub
    rw [card_erase_of_mem (hi_mem ne)] at lim
    exact .inr (by omega)
  · exact .inl eq
  have sub : ∀ T ∈ fiber P s, T ⊆ P.erase (lo P) := by
    intro T ht z hz
    obtain ⟨hT,total⟩ := mem_filter.mp ht
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp hT
    have left := lo_le hz
    have right := le_hi (inc (ends sz).2.1)
    exact mem_erase.mpr ⟨by omega,inc hz⟩
  have lim := used P _ s sub
  rw [card_erase_of_mem (lo_mem ne)] at lim
  exact .inr (by omega)

/-- At most one of the three distinct sums can match all fourteen terms. -/
private theorem losses (size : P.card = 14) (ne : u ≠ v) :
    ((powersetCard 2 P).filter fun T => lo T + hi T ∈ sums u v).card ≤ 19 := by
  have sub : ((powersetCard 2 P).filter fun T => lo T + hi T ∈ sums u v) ⊆
      fiber P (u+u) ∪ (fiber P (u+v) ∪ fiber P (v+v)) := by
    intro T ht
    obtain ⟨m,h⟩ := mem_filter.mp ht
    rw [sums,mem_insert,mem_insert,mem_singleton] at h
    rw [mem_union,mem_union]
    rcases h with h | h | h
    · exact .inl (mem_filter.mpr ⟨m,h⟩)
    · exact .inr (.inl (mem_filter.mpr ⟨m,h⟩))
    exact .inr (.inr (mem_filter.mpr ⟨m,h⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  have inner := card_union_le (fiber P (u+v)) (fiber P (v+v))
  have first := per_sum size (u+u)
  have middle := per_sum size (u+v)
  have last := per_sum size (v+v)
  omega

/-- The second label may be anywhere. The marked triples counted here
contain the given label and exactly two points of the core. -/
theorem lower (hp : Longest X P) (lp : Line P d)
    (two : X.card = P.card+2) (size : P.card = 14) (hy : y ∈ X)
    (out : y ∉ P) (off : ¬ (d:ℤ) ∣ y-lo P) :
    72 ≤ ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
  have count : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨u,v,ne,extra⟩ := card_eq_two.mp count
  let A := powersetCard 2 P
  let bad := fun T : Block => lo T + hi T ∈ sums u v
  let B := A.filter bad
  let C := A.filter fun T => ¬ bad T
  have lost : B.card ≤ 19 := losses size ne
  have parts (T : Block) (ht : T ∈ C) :
      T ⊆ P ∧ T.card = 2 ∧ lo T + hi T ∉ sums u v := by
    obtain ⟨h,b⟩ := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,b⟩
  have price : C.card ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
    apply card_le_card_of_injOn (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨sub,sz,good⟩ := parts T ht
      have yt : y ∉ T := fun h => out (sub h)
      have inc : insert y T ⊆ insert y P :=
        insert_subset (mem_insert_self _ _) (fun _ h => mem_insert_of_mem (sub h))
      refine mem_filter.mpr ⟨?_,mem_insert_self _ _,inc⟩
      refine mem_private.mpr ⟨insert_subset hy (sub.trans hp.sub),?_,?_⟩
      · rw [card_insert_of_notMem yt,sz]
      rintro ⟨Q,sq,⟨e,lq⟩,contain⟩
      obtain ⟨l,r,lt,_⟩ := ends sz
      exact good (forced lp off extra lq sq (contain (mem_insert_self _ _))
        (sub l) (sub r) (contain (mem_insert_of_mem l)) (contain (mem_insert_of_mem r)) lt)
    · intro T ht U hu eq
      have yt : y ∉ T := fun h => out ((parts T ht).1 h)
      have yu : y ∉ U := fun h => out ((parts U hu).1 h)
      change insert y T = insert y U at eq
      have h := congrArg (fun S : Block => S.erase y) eq
      simpa only [erase_insert yt,erase_insert yu] using h
  have split : B.card + C.card = A.card := card_filter_add_card_filter_not bad
  have allPairs : A.card = P.card.choose 2 := by rw [show A = powersetCard 2 P from rfl,
    card_powersetCard]
  rw [size,show (14 : ℕ).choose 2 = 91 by decide] at allPairs
  omega

end
end Conjectures.Erdos272.Middle.HeightSixteenOffGrid
