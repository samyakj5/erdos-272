module

public import LeanNext.TripleTinyWindow
public import LeanNext.TripleTinyRates

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal and eq:pairs-fee.
For two contacts, charge the short intervals containing either pair to
two triangular endpoint sets. The ordinary loss is largest when the
cutoff equals the sum of the two gaps, clipped at twelve. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyIntervals
open Finset WorstPoint
open TripleTinyRates (width missing)
open scoped Classical
noncomputable section

variable {F : Family} {W S : Block} {c : ℤ} {n m : ℕ} {e f : ℤ × ℤ}

def gap (e : ℤ × ℤ) := (e.2-e.1).natAbs

def cone (m : ℕ) := ((range 12) ×ˢ (range 12)).filter (fun p => p.1+p.2 < m)

def rooms (e : ℤ × ℤ) (m : ℕ) : Pool :=
  (cone (m-gap e)).image
    (fun p => (min e.1 e.2 - (p.1:ℤ),max e.1 e.2 + (p.2:ℤ)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem sizes : ∀ j ∈ Icc 0 12, (cone j).card ≤ TripleTinyRates.tri j := by decide +kernel

theorem price (e : ℤ × ℤ) (hm : m ≤ 12) : (rooms e m).card ≤ TripleTinyRates.tri (m-gap e) :=
  card_image_le.trans (sizes (m-gap e) (mem_Icc.mpr (by omega)))

theorem contains (hm : m ≤ 12) (short : (hi S-lo S).natAbs < m)
    (x : e.1 ∈ S) (y : e.2 ∈ S) : (lo S,hi S) ∈ rooms e m := by
  have l := lo_le x
  have r := le_hi x
  have u := lo_le y
  have v := le_hi y
  let a := (min e.1 e.2-lo S).toNat
  let b := (hi S-max e.1 e.2).toNat
  have fit : a+b < m-gap e := by unfold a b gap; omega
  refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by change a < 12; omega),mem_range.mpr (by change b < 12; omega)⟩,fit⟩,?_⟩
  apply Prod.ext
  · change min e.1 e.2 - (a:ℤ) = lo S
    unfold a
    omega
  change max e.1 e.2 + (b:ℤ) = hi S
  unfold b
  omega

theorem pay (w : Witness F n c W) (hn : 52 ≤ n) (hu : n ≤ 57)
    (fixed : ∀ S ∈ regular F, S ⊆ TripleInner.core n → TripleSteps.hits {e,f} S) :
    (ordinary F).card +
      min 144 (9*TripleInner.lost F n + missing (gap e) (gap f)) ≤
        TripleEnd.stepCost (n-1) 1 + 3 := by
  let t := width (gap e) (gap f)
  let Z := rooms e t ∪ rooms f t
  have hm : t ≤ 12 := min_le_left ..
  have allowed (S : Block) (hs : S ∈ ordinary F) (inside : S ⊆ TripleInner.core n)
      (short : (hi S-lo S).natAbs < t) : (lo S,hi S) ∈ Z := by
    obtain ⟨p,hp,x,y,_⟩ := fixed S (mem_byStep.mp hs).1 inside
    rw [mem_insert,mem_singleton] at hp
    rcases hp with hp|hp
    · subst p
      exact mem_union.mpr (.inl (contains hm short x y))
    subst p
    exact mem_union.mpr (.inr (contains hm short x y))
  have total : Z.card ≤ TripleTinyRates.tri (t-gap e) + TripleTinyRates.tri (t-gap f) :=
    (card_union_le ..).trans (Nat.add_le_add (price e hm) (price f hm))
  have saved : missing (gap e) (gap f) ≤ t*(t+1)/2-Z.card :=
    Nat.sub_le_sub_left total (TripleTinyRates.tri t)
  have bound := TripleTinyWindow.extra w hn hu hm allowed
  omega

end
end Conjectures.Erdos272.Middle.TripleTinyIntervals
