module

public import LeanNext.LargeLabel

/-!
A uniform two-label estimate for Proposition lg:high in paper/tex/large.tex,
using the setting of paper/tex/large-tables.tex, lines 1047–1144. If a
spanning progression contains a label off the core grid, every core term
on it has only labels as its immediate neighbors. The sum of two core
terms is therefore one of the three possible sums of labels, allowing
repetition. This argument also covers a second label on the grid.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightOffGrid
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

/-- Each exceptional pair consumes two distinct endpoint-and-sum records.
Each such record determines its entire pair. -/
private theorem losses (P R : Block) :
    ((powersetCard 2 P).filter fun T => lo T + hi T ∈ R).card * 2 ≤ P.card * R.card := by
  let f := fun T : Block => T.image (fun x => (x,lo T + hi T))
  rw [← card_product]
  apply count_pack f
  · intro T ht p hp
    obtain ⟨hT,hs⟩ := mem_filter.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(mem_powersetCard.mp hT).1 hx,hs⟩
  · intro T ht U hu p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz,e⟩ := mem_image.mp hq
    change (z,lo U + hi U) = (x,lo T + hi T) at e
    have left := congrArg Prod.fst e
    have right := congrArg Prod.snd e
    change z = x at left
    change lo U + hi U = lo T + hi T at right
    obtain ⟨_,_,lt,et⟩ := ends (mem_powersetCard.mp (mem_filter.mp ht).1).2
    obtain ⟨_,_,lu,eu⟩ := ends (mem_powersetCard.mp (mem_filter.mp hu).1).2
    rw [et,mem_insert,mem_singleton] at hx
    rw [eu,mem_insert,mem_singleton] at hz
    have l : lo T = lo U := by omega
    have r : hi T = hi U := by omega
    exact et.trans ((show ({lo T,hi T} : Block) = {lo U,hi U} by rw [l,r]).trans eu.symm)
  · intro T ht
    have inj : Function.Injective (fun x : ℤ => (x,lo T + hi T)) :=
      fun _ _ eq => congrArg Prod.fst eq
    unfold f
    have localInj : Set.InjOn (fun x : ℤ => (x,lo T + hi T)) (↑T : Set ℤ) :=
      fun _ _ _ _ eq => inj eq
    rw [card_image_of_injOn localInj]
    exact (mem_powersetCard.mp (mem_filter.mp ht).1).2.ge

theorem lower_twice (hp : Longest X P) (lp : Line P d)
    (two : X.card = P.card+2) (hy : y ∈ X) (out : y ∉ P) (off : ¬ (d:ℤ) ∣ y-lo P) :
    2 * (P.card.choose 2) ≤
      2 * ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card + 3 * P.card := by
  have count : (X \ P).card = 2 := by rw [card_sdiff_of_subset hp.sub]; omega
  obtain ⟨u,v,_,extra⟩ := card_eq_two.mp count
  let A := powersetCard 2 P
  let bad := fun T : Block => lo T + hi T ∈ sums u v
  let B := A.filter bad
  let C := A.filter fun T => ¬ bad T
  have limit : (sums u v).card ≤ 3 := by
    have h := card_insert_le (u+u) ({u+v,v+v} : Block)
    have k := card_insert_le (u+v) ({v+v} : Block)
    rw [card_singleton] at k
    unfold sums
    omega
  have lost : B.card * 2 ≤ P.card * 3 :=
    (losses P (sums u v)).trans (Nat.mul_le_mul_left _ limit)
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
  omega

theorem lower_raw (hp : Longest X P) (lp : Line P d)
    (two : X.card = P.card+2) (hy : y ∈ X) (out : y ∉ P) (off : ¬ (d:ℤ) ∣ y-lo P)
    (size : 15 ≤ P.card) :
    P.card.choose 2 ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card + 3 * P.card := by
  have _h := size
  have h := lower_twice hp lp two hy out off
  omega

theorem lower (hp : Longest X P) (lp : Line P d)
    (two : X.card = P.card+2) (hy : y ∈ X) (out : y ∉ P) (off : ¬ (d:ℤ) ∣ y-lo P)
    (size : 15 ≤ P.card) :
    P.card*P.card ≤ 4*((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
  have h := lower_twice hp lp two hy out off
  have c := pairs_card P
  rw [card_pairs] at c
  have large := Nat.mul_le_mul_left P.card size
  omega

end
end Conjectures.Erdos272.Middle.HeightOffGrid
