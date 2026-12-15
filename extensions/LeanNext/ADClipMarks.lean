module

public import LeanNext.ADClipSparse

/-! At gaps twelve and twenty-four, a row with no midpoint lies on
the grid of order three. Such a row forces one of the two exterior
half-gap marks to be absent. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADClipMarks
open Finset WorstPoint CoverGraph PriceLink PairRay
open CoreDivisors (exterior occupied_lower)
open ADClipPrime (descend)
open ADClipEleven (ok missed)
open scoped Classical BigOperators
noncomputable section

variable {F G : Family} {B S : Block} {n k g r p : ℕ} {c x y : ℤ} {b : Bool}

def special : Finset ℕ := {12,24}

private theorem grid : ∀ g ∈ special, ∀ d ∈ g.divisors, ¬d ∣ g/2 → g/3 ∣ d := by decide +kernel

theorem lattice (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (hs : S ∈ G) (small : (y-x).natAbs ∈ special)
    (no : ¬joins S x y ((y-x).natAbs/2)) {z : ℤ} (hz : z ∈ S) :
    (((y-x).natAbs/3 : ℕ) : ℤ) ∣ z-x := by
  let g := (y-x).natAbs
  obtain ⟨T,ht,st,zt⟩ := sh S hs z hz
  obtain ⟨d,line⟩ := data.good hs ht st
  have hx := mem_inter.mpr (show x ∈ S ∧ x ∈ T from ⟨data.left hs,data.left ht⟩)
  have hy := mem_inter.mpr (show y ∈ S ∧ y ∈ T from ⟨data.right hs,data.right ht⟩)
  have hj : joins S x y d := ⟨S ∩ T,inter_subset_left,line,hx,hy⟩
  have hg : g ≠ 0 := by unfold g; omega
  have two : 2 ∣ g := by
    change g ∈ special at small
    simp [special] at small
    rcases small with e|e <;> rw [e] <;> decide
  have nd : ¬ d ∣ g/2 := fun dv => no (subray hj dv (Nat.div_dvd_of_dvd two)
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd two) (by omega)))
  have de := grid g small d (Nat.mem_divisors.mpr ⟨hj.dvd,hg⟩) nd
  exact dvd_trans (Int.natCast_dvd_natCast.mpr de) (line.divides hx (mem_inter.mpr ⟨hz,zt⟩))

theorem missing_mark (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (hs : S ∈ G) (small : (y-x).natAbs ∈ special)
    (six : 6 ∈ orders G x y) (four : 4 ∈ orders G x y)
    (cap : (occupied G).card ≤ k+6) (no : ¬ joins S x y ((y-x).natAbs/2)) :
    ∃ b, mark x y ((y-x).natAbs/2) b ∉ occupied G := by
  have h2 := descend lt six (v := 2) (by decide) (by decide)
  have h3 := descend lt six (v := 3) (by decide) (by decide)
  have sub : ({2,3,4,6} : Finset ℕ) ⊆ orders G x y :=
    insert_subset h2 (insert_subset h3 (insert_subset four (singleton_subset_iff.mpr six)))
  have low : 7 ≤ ∑ u ∈ orders G x y, u.totient := by
    have num : (∑ u ∈ ({2,3,4,6} : Finset ℕ), u.totient) = 7 := by decide +kernel
    rw [← num]
    exact sum_le_sum_of_subset sub
  have paid := occupied_lower data lt (show G.Nonempty from ⟨S,hs⟩)
  have lat := fun {z : ℤ} (hz : z ∈ S) => lattice data lt sh hs small no hz
  simp [special] at small
  let g := (y-x).natAbs
  let l := x - ((g/2 : ℕ) : ℤ)
  let r := y + ((g/2 : ℕ) : ℤ)
  let u := x + ((g/3 : ℕ) : ℤ)
  let v := y - ((g/3 : ℕ) : ℤ)
  have gl : l < x := by unfold l g; omega
  have gr : y < r := by unfold r g; omega
  by_contra! all
  have hleft : l ∈ exterior G x y := mem_filter.mpr ⟨all false,.inl gl⟩
  have hright : r ∈ (exterior G x y).erase l :=
    mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨all true,.inr gr⟩⟩
  let E := ((exterior G x y).erase l).erase r
  have sz : E.card + 5 ≤ k := by
    have right := card_pos.mpr (show ((exterior G x y).erase l).Nonempty from ⟨r,hright⟩)
    rw [card_erase_of_mem hleft] at right
    unfold E
    rw [card_erase_of_mem hright,card_erase_of_mem hleft]
    omega
  have incl : S ⊆ insert x (insert y (insert u (insert v E))) := by
    intro z hz
    have div := lat hz
    simp only [mem_insert]
    by_cases out : z < x ∨ y < z
    · refine Or.inr (Or.inr (Or.inr (Or.inr (mem_erase.mpr
        ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨row_sub hs hz,out⟩⟩⟩))))
      · unfold r g
        rcases small with a|a <;> rw [a] at div ⊢ <;> norm_num at div ⊢ <;> omega
      · unfold l g
        rcases small with a|a <;> rw [a] at div ⊢ <;> norm_num at div ⊢ <;> omega
    unfold u v g
    rcases small with a|a <;> rw [a] at div ⊢ <;> norm_num at div ⊢ <;> omega
  have := card_le_card incl
  have := card_insert_le x (insert y (insert u (insert v E)))
  have := card_insert_le y (insert u (insert v E))
  have := card_insert_le u (insert v E)
  have := card_insert_le v E
  have := data.size S hs
  omega

def labels : Finset (ℕ × ℕ) := {(1,2),(1,3),(2,2),(2,3),(3,2)}

def chosen (m : Fin 4) (a : ℕ × ℕ) (b : Bool) : Bool :=
  if m.val = 0 then decide (a ≠ (2,2))
  else if m.val = 1 then decide (a ≠ (1,3))
  else if m.val = 2 then decide (a.1 ≠ 2 ∨ b ≠ false)
  else decide (a.1 ≠ 2 ∨ b ≠ true)

def tickets (m : Fin 4) :=
  (labels ×ˢ (univ : Finset Bool)).filter fun a => chosen m a.1 a.2

private theorem size : ∀ m : Fin 4, (tickets m).card = 8 := by decide +kernel

private theorem indices : ∀ g ∈ special, ∀ r ∈ g.divisors, ∀ p ∈ r.primeFactors,
    ok 1 (g/r*p) → (g/r,p) ∈ labels := by decide +kernel

def Avoid (G : Family) (x y : ℤ) (m : Fin 4) :=
  ∀ S ∈ G, ∀ r p b, Outer S x y r p b →
    ∃ d q a, Outer S x y d q a ∧ chosen m ((y-x).natAbs/d,q) a

theorem avoid (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (small : (y-x).natAbs ∈ special) (six : 6 ∈ orders G x y)
    (cap : (occupied G).card ≤ k+6) : ∃ m : Fin 4, Avoid G x y m := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  by_cases four : 4 ∈ orders G x y
  case neg =>
    refine ⟨0,?_⟩
    intro S hs r p b h
    refine ⟨r,p,b,h,?_⟩
    change decide ((g/r,p) ≠ (2,2)) = true
    apply decide_eq_true
    intro eq
    have i : g/r*p ∈ orders G x y := (mem_filter.mp (h.index hs lt)).2
    have he : g/r = 2 := congrArg Prod.fst eq
    have hp : p = 2 := congrArg Prod.snd eq
    rw [he,hp] at i
    exact four i
  by_cases all : ∀ S ∈ G, joins S x y (g/2)
  · refine ⟨1,?_⟩
    intro S hs r p b h
    by_cases eq : (g/r,p) = (1,3)
    · have he : g/r = 1 := congrArg Prod.fst eq
      have div := Nat.div_mul_cancel h.dv
      change g/r*r = g at div
      rw [he,one_mul] at div
      subst r
      have h2 := descend lt six (v := 2) (by decide) (by decide)
      have prime : 2 ∈ g.primeFactors := Nat.mem_primeFactors.mpr
        ⟨by decide,order_dvd h2,hg⟩
      refine ⟨g,2,b,⟨h.dv,prime,all S hs,h.ext_pt⟩,?_⟩
      change decide ((g/g,2) ≠ (1,3)) = true
      simp
    exact ⟨r,p,b,h,decide_eq_true eq⟩
  push Not at all
  obtain ⟨S,hs,no⟩ := all
  obtain ⟨lost,miss⟩ := missing_mark data lt sh hs small six four cap no
  refine ⟨if lost then 3 else 2,?_⟩
  intro U hu r p b h
  have hb : OffBoard G (occupied G) x y := fun T ht _ hz _ _ => row_sub ht hz
  have good : g/r ≠ 2 ∨ b ≠ lost := by
    by_contra! wrong
    have eq : g/2 = r := by rw [← wrong.1]; exact Nat.div_div_self h.dv hg
    have hm : mark x y r b ∈ occupied G := (mem_filter.mp (h.mark_mem lt hu hb)).1
    rw [wrong.2,← eq] at hm
    exact miss hm
  refine ⟨r,p,b,h,?_⟩
  cases lost <;> exact decide_eq_true good

theorem exterior_cost (lt : x < y) (hf : Good G) (small : (y-x).natAbs ∈ special)
    (m : Fin 4) (mode : Avoid G x y m) (incl : ∀ u ∈ orders G x y, ok 1 u) :
    (outsiders G x y false ∪ outsiders G x y true).card ≤ 8 := by
  let g := (y-x).natAbs
  have hg : g ≠ 0 := by unfold g; omega
  rw [← size m]
  apply count_cert (fun S a => Outer S x y (g/a.1.1) a.1.2 a.2)
  · intro S hs
    have selected (b : Bool) (hb : S ∈ outsiders G x y b) :
        ∃ a ∈ tickets m, Outer S x y (g/a.1.1) a.1.2 a.2 := by
      obtain ⟨hS,r,p,h⟩ := mem_filter.mp hb
      obtain ⟨d,q,b',out,used⟩ := mode S hS r p b h
      have ok' := incl _ (mem_filter.mp (out.index hS lt)).2
      have hd := indices g small d (Nat.mem_divisors.mpr ⟨out.dv,hg⟩) q out.prime ok'
      refine ⟨((g/d,q),b'),mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_univ _⟩,used⟩,?_⟩
      change Outer S x y (g/(g/d)) q b'
      rw [Nat.div_div_self out.dv hg]
      exact out
    exact (mem_union.mp hs).elim (selected false) (selected true)
  have member {T : Block} (ht : T ∈ outsiders G x y false ∪ outsiders G x y true) : T ∈ G :=
    (mem_union.mp ht).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
  intro S hs T ht a _ h1 h2
  exact Outer.unique hf (member hs) (member ht) lt h1 h2

private theorem holes_one : ∀ g ∈ special, (∑ u ∈ g.divisors, missed 1 u) ≤ 1 := by
  decide +kernel

theorem bound (data : ClassData G x y k) (lt : x < y) (sh : Shared G)
    (small : (y-x).natAbs ∈ special) (six : 6 ∈ orders G x y)
    (cap : (occupied G).card ≤ k+6) (incl : ∀ u ∈ orders G x y, ok 1 u) :
    G.card ≤ 9 := by
  obtain ⟨m,mode⟩ := avoid data lt sh small six cap
  have ext := exterior_cost lt data.good small m mode incl
  have gaps : (ADSharp.gaps G x y).card ≤ 1 := by
    refine (ADClipEleven.gap_cost data.good lt six incl).trans
      ((sum_le_sum ?_).trans (holes_one _ small))
    intro u _
    split <;> omega
  have cov : G.card ≤ (ADSharp.gaps G x y).card +
      (outsiders G x y false ∪ outsiders G x y true).card := by
    apply count_union
    intro S hs
    have bad : ¬ AP (PairRay.reach S x y) := by
      have eq : reach S x y = S := by
        unfold PairRay.reach
        apply filter_true_of_mem
        intro z hz
        obtain ⟨T,ht,st,hzt⟩ := sh S hs z hz
        exact ⟨S ∩ T,inter_subset_left,data.good hs ht st,
          mem_inter.mpr ⟨data.left hs,data.left ht⟩,mem_inter.mpr ⟨data.right hs,data.right ht⟩,
          mem_inter.mpr ⟨hz,hzt⟩⟩
      rw [eq]
      exact data.bad S hs
    rcases certificates lt (data.left hs) (data.right hs) bad with h|⟨r,p,b,h⟩
    · exact Or.inl (mem_filter.mpr ⟨hs,h⟩)
    right
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,r,p,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,r,p,h⟩)
  omega

end
end Conjectures.Erdos272.Middle.ADClipMarks

