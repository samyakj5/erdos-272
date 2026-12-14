module

public import Conjectures.Erdos272.ReefPrefix

/-! Bound contacts within the first group by the square of its size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Reef
open Holes CloseRows Ledge
open scoped Classical
variable {n d e s k t q i j g b N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}

def aim (E : Family) (d : ℕ) (S T : Block) :=
  (if S ∈ E then 0 else probeAt d S T) + charge (fringe S) (cut T) 1 + charge (off S) (fringe T) 1

theorem split_contact {E : Family} (r : Run n k s d G) (hs : S ∈ G) (ht : T ∈ G)
    (he : ∀ S ∈ E, ∀ T ∈ G, lo (core T) ≤ lo (core S) → T ∈ E) :
    1 ≤ aim E d S T + aim E d T S + charge (fringe S) (fringe T) 1 +
        (if S ∈ E then (if T ∈ E then 1 else 0) else glance d S T) := by
  by_cases hpE : S ∈ E ∧ T ∈ E
  · rw [ite_eq_left hpE.1,ite_eq_left hpE.2]
    omega
  obtain ⟨x,hx,hy⟩ := r.good.hits hs ht (r.ne hs)
  unfold aim
  by_cases hp : x ∈ core S
  · by_cases hq : x ∈ core T
    · unfold probeAt glance
      rcases lt_trichotomy (lo (core T)) (lo (core S)) with hl|hl|hl
      · rw [ite_eq_right (show S ∉ E from fun hh => hpE ⟨hh,he S hh T ht hl.le⟩)]
        rcases r.strict hs ht hp hq hl with h|h <;> rw [ite_eq_left h] <;> omega
      · rw [ite_eq_right (show S ∉ E from fun hh => hpE ⟨hh,he S hh T ht hl.le⟩)]
        rw [ite_eq_right (show S ∉ E from fun hh => hpE ⟨hh,he S hh T ht hl.le⟩)]
        rw [ite_eq_left (show supports d (lo (core S)+2*d) T from hl ▸ r.front ht)]
        omega
      rw [ite_eq_right (show T ∉ E from fun hh => hpE ⟨he T hh S hs hl.le,hh⟩)]
      rcases r.strict ht hs hq hp hl with h|h <;> rw [ite_eq_left h] <;> omega
    have hy' : x ∈ fringe T := mem_sdiff.mpr ⟨hy,hq⟩
    by_cases hr : x ∈ cut S
    · have := charge_hit hy' hr 1
      omega
    have := charge_hit (show x ∈ off S from mem_sdiff.mpr ⟨hp,hr⟩) hy' 1
    omega
  have hx' : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hp⟩
  by_cases hq : x ∈ core T
  · by_cases hr : x ∈ cut T
    · have := charge_hit hx' hr 1
      omega
    have := charge_hit (show x ∈ off T from mem_sdiff.mpr ⟨hq,hr⟩) hx' 1
    omega
  have := charge_hit hx' (show x ∈ fringe T from mem_sdiff.mpr ⟨hy,hq⟩) 1
  omega


end ShortBound.Reef
end
end Conjectures.Erdos272
