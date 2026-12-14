module

public import Conjectures.Erdos272.ReserveGridException

/-! Counting the exceptions whose every private pair is blocked. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {F : Family} {n i j k : ℕ} {c : ℤ}

open scoped Classical

def blockPool (n : ℕ) (c : ℤ) (B : Finset ℕ) : Pool :=
  (links c (board n)).filter fun e => Blocked B (spanStep c e)

def bad (F : Family) (c : ℤ) : Family :=
  (source F c).filter (PureBlocked (blocks F c) c)

def quota (n : ℕ) (c : ℤ) (B : Finset ℕ) : ℕ :=
  ∑ k ∈ B, ∑ j ∈ before B k, ∑ i ∈ before B j,
    (leg n c i k).card * (leg n c j k).card

def exceptions (n : ℕ) (c : ℤ) (B : Finset ℕ) : Pool :=
  B.biUnion fun k => (before B k).biUnion fun j => (before B j).biUnion fun i =>
    leg n c i k ×ˢ leg n c j k

theorem exceptions_count (n : ℕ) (c : ℤ) (B : Finset ℕ) :
    (exceptions n c B).card ≤ quota n c B := by
  unfold exceptions quota
  refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
  refine card_biUnion_le.trans (sum_le_sum fun i _ => ?_)
  rw [card_product]

theorem bad_count (hf : Good F) (hb : Inside n F) (c : ℤ) :
    (bad F c).card ≤ quota n c (blocks F c) := by
  refine le_trans ?_ (exceptions_count n c _)
  apply count_cert (fun S e => e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ Spans S c e.1 e.2)
  · intro S hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨k,hk,j,hj,i,hi,x,hx,y,hy,h1,h2,hn⟩ := exception_pair hf hb hs h
    exact ⟨(x,y),mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr
      ⟨i,hi,mem_product.mpr ⟨hx,hy⟩⟩⟩⟩,h1,h2,hn⟩
  · intro S hs T ht e _ hs' ht'
    obtain ⟨hs,hcs,-⟩ := mem_source.mp (mem_filter.mp hs).1
    obtain ⟨ht,hct,-⟩ := mem_source.mp (mem_filter.mp ht).1
    exact hf.unique hs ht hcs hs'.1 hs'.2.1 hct ht'.1 ht'.2.1 hs'.2.2

end ReserveGrid

end
end Conjectures.Erdos272
