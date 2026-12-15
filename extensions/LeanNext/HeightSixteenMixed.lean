module

public import LeanNext.LargeLabel

/-! paper/tex/large.tex, Proposition lg:high and the mixed case in
paper/tex/large-tables.tex, lines 1065–1069. When exactly one label
is off the core grid, count all pairs of the remaining points,
including the other label. Only midpoint pairs can be spanned. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSixteenMixed
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q T : Block} {y a b z : ℤ} {d e : ℕ}

private theorem ends (h : T.card = 2) :
    lo T ∈ T ∧ hi T ∈ T ∧ lo T < hi T ∧ T = {lo T,hi T} := by
  have ne := card_pos.mp (show 0 < T.card by omega)
  have lt := card_ge_two.mp h.ge
  refine ⟨lo_mem ne,hi_mem ne,lt,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (lo_mem ne) (singleton_subset_iff.mpr (hi_mem ne))
  rw [card_pair lt.ne,h]

theorem midpoint_pairs (U : Block) (y : ℤ) :
    ((powersetCard 2 U).filter fun T => lo T + hi T = 2*y).card * 2 ≤ U.card := by
  apply count_pack id
  · exact fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).1
  · intro T ht S hs a ha hb
    change a ∈ T at ha
    change a ∈ S at hb
    obtain ⟨ht,mt⟩ := mem_filter.mp ht
    obtain ⟨hs,ms⟩ := mem_filter.mp hs
    obtain ⟨_,_,lt,et⟩ := ends (mem_powersetCard.mp ht).2
    obtain ⟨_,_,ls,es⟩ := ends (mem_powersetCard.mp hs).2
    rw [et,mem_insert,mem_singleton] at ha
    rw [es,mem_insert,mem_singleton] at hb
    have l : lo T = lo S := by omega
    have r : hi T = hi S := by omega
    exact et.trans ((show ({lo T,hi T} : Block) = {lo S,hi S} by rw [l,r]).trans es.symm)
  exact fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2.ge

/-- Since the step cannot be divisible by d, the inward neighbours
of both endpoints must be the unique point off the grid. -/
theorem forced (off : ¬ (d:ℤ) ∣ y-z)
    (onGrid : ∀ w ∈ X.erase y, (d:ℤ) ∣ w-z)
    (lq : Line Q e) (sq : Q ⊆ X) (qy : y ∈ Q)
    (ha : a ∈ X.erase y) (hb : b ∈ X.erase y) (qa : a ∈ Q) (qb : b ∈ Q)
    (lt : a < b) : a+b = 2*y := by
  have bad : ¬ (d:ℤ) ∣ (e:ℤ) := by
    intro dv
    apply off
    have h := dvd_add (dvd_trans dv (lq.divides qa qy)) (onGrid a ha)
    simpa using h
  have left : a+(e:ℤ) = y := by
    by_contra ne
    have h := onGrid _ (mem_erase.mpr ⟨ne,sq (lq.next qa qb lt)⟩)
    have dv := dvd_sub h (onGrid a ha)
    rw [show a+(e:ℤ)-z-(a-z) = (e:ℤ) by omega] at dv
    exact bad dv
  have right : b-(e:ℤ) = y := by
    by_contra ne
    have h := onGrid _ (mem_erase.mpr ⟨ne,sq (lq.prev qa qb lt)⟩)
    have dv := dvd_sub (onGrid b hb) h
    rw [show b-z-(b-(e:ℤ)-z) = (e:ℤ) by omega] at dv
    exact bad dv
  omega

theorem lower_grid (hy : y ∈ X) (off : ¬ (d:ℤ) ∣ y-z)
    (onGrid : ∀ w ∈ X.erase y, (d:ℤ) ∣ w-z) :
    (X.card-1).choose 2 - (X.card-1)/2 ≤
      ((privateSet X).filter fun T => y ∈ T).card := by
  let U := X.erase y
  let A := powersetCard 2 U
  let mid := fun T : Block => lo T + hi T = 2*y
  let B := A.filter mid
  let C := A.filter fun T => ¬ mid T
  have parts (T : Block) (ht : T ∈ C) : T ⊆ U ∧ T.card = 2 ∧ ¬ mid T := by
    obtain ⟨h,nm⟩ := mem_filter.mp ht
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,nm⟩
  have price : C.card ≤ ((privateSet X).filter fun T => y ∈ T).card := by
    apply card_le_card_of_injOn (fun T : Block => insert y T)
    · intro T ht
      obtain ⟨sub,sz,nm⟩ := parts T ht
      have yt : y ∉ T := fun h => notMem_erase _ _ (sub h)
      refine mem_filter.mpr ⟨?_,mem_insert_self _ _⟩
      refine mem_private.mpr ⟨insert_subset hy (sub.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem yt,sz]
      rintro ⟨Q,sq,⟨e,lq⟩,contain⟩
      obtain ⟨l,r,lt,_⟩ := ends sz
      exact nm (forced off onGrid lq sq (contain (mem_insert_self _ _))
        (sub l) (sub r) (contain (mem_insert_of_mem l)) (contain (mem_insert_of_mem r)) lt)
    intro T ht S hs eq
    have yt : y ∉ T := fun h => notMem_erase _ _ ((parts T ht).1 h)
    have ys : y ∉ S := fun h => notMem_erase _ _ ((parts S hs).1 h)
    change insert y T = insert y S at eq
    have h := congrArg (fun R : Block => R.erase y) eq
    simpa only [erase_insert yt,erase_insert ys] using h
  have count : B.card + C.card = A.card := card_filter_add_card_filter_not mid
  have lost : B.card * 2 ≤ U.card := midpoint_pairs U y
  have size : U.card = X.card-1 := card_erase_of_mem hy
  have allPairs : A.card = (X.card-1).choose 2 := by
    unfold A
    rw [card_powersetCard,size]
  omega

theorem lower (hp : Longest X P) (lp : Line P d) (two : X.card = P.card+2)
    (size : P.card = 14) (hy : y ∈ X) (out : y ∉ P) (off : ¬ (d:ℤ) ∣ y-lo P)
    (rest : ∀ w ∈ X, w ≠ y → (d:ℤ) ∣ w-lo P) :
    98 ≤ ((privateSet X).filter fun T => y ∈ T).card := by
  have sub : P ⊆ X.erase y := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => out (e ▸ hx),hp.sub hx⟩
  obtain ⟨b,extra⟩ := card_eq_one.mp (show ((X.erase y) \ P).card = 1 by
    rw [card_sdiff_of_subset sub,card_erase_of_mem hy]; omega)
  have hb : b ∈ (X.erase y) \ P := by rw [extra]; exact mem_singleton_self b
  have onB := rest b (mem_erase.mp (mem_sdiff.mp hb).1).2
    (mem_erase.mp (mem_sdiff.mp hb).1).1
  have onGrid : ∀ w ∈ X.erase y, (d:ℤ) ∣ w-lo P := by
    intro w hw
    by_cases hw' : w ∈ P
    · exact lp.divides (lo_mem lp.ne) hw'
    have h : w ∈ (X.erase y) \ P := mem_sdiff.mpr ⟨hw,hw'⟩
    rw [extra,mem_singleton] at h
    rwa [h]
  have count := lower_grid hy off onGrid
  rw [two,size] at count
  exact count

end
end Conjectures.Erdos272.Middle.HeightSixteenMixed
