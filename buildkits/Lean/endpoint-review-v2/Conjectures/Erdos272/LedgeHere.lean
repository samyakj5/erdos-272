module

public import Conjectures.Erdos272.LedgeSupport

/-! Count cores at a prescribed position using common fringe labels. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


def side (G : Family) (e : ℕ) := G.filter (fun S => pitch S=e)

theorem Run.same (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hs : S ∈ G) (ht : T ∈ G) (he : pitch S=pitch T)
    (hx : x ∈ cut S) (hx' : x ∈ cut T) (hz : z ∈ fringe S) (hz' : z ∈ fringe T) : S=T := by
  let H := side G (pitch S)
  have b := r.batch hl (r.line hs).pos (show H ⊆ G from filter_subset ..)
    (fun _ hh => (mem_filter.mp hh).2)
  unfold cut at hx'
  rw [← he] at hx'
  exact b.exclusive (mem_filter.mpr ⟨hs,rfl⟩) (mem_filter.mpr ⟨ht,he.symm⟩) hz hz' hx hx'

theorem Run.on_core (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hsub : F ⊆ G) (hc : ∀ S ∈ F, x ∈ core S) (hz : ∀ S ∈ F, z ∈ fringe S)
    (he : ∀ S ∈ F, pitch S=e) : F.card ≤ 2 := by
  by_cases hh : F.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hh]
  obtain ⟨S,hs⟩ := hh
  have hp : 0 < e := (he S hs) ▸ (r.line (hsub hs)).pos
  have b := r.batch hl hp hsub he
  have hv : ∀ S ∈ F, ∃ z' ∈ ({z} : Block), z' ∈ fringe S :=
    fun S hS => ⟨z,mem_singleton_self _,hz S hS⟩
  have hsub' : F ⊆ here F core x := fun S hS => mem_filter.mpr ⟨hS,hc S hS⟩
  simpa using (card_le_card hsub').trans (Pine.coreCard b hv x)

theorem Run.either_core (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hsub : F ⊆ G) (hc : ∀ S ∈ F, x ∈ core S) (hz : ∀ S ∈ F, z ∈ fringe S) : F.card ≤ 4 := by
  have hh : F ⊆ side F d ∪ side F (2*d) := by
    intro S hs
    rcases r.tracks (hsub hs) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have ht (e : ℕ) : (side F e).card ≤ 2 := r.on_core hl ((filter_subset ..).trans hsub)
    (fun S hs => hc S (mem_filter.mp hs).1) (fun S hs => hz S (mem_filter.mp hs).1)
    (fun _ hs => (mem_filter.mp hs).2)
  exact (card_le_card hh).trans ((card_union_le ..).trans (Nat.add_le_add (ht d) (ht (2*d))))

def fine (d : ℕ) := if d=3 then 1 else 0

def toll (d : ℕ) := 2+4*fine d

def touchAt (G : Family) (d : ℕ) (x : ℤ) := G.filter (supports d x)

theorem Run.at_support (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S) (x : ℤ) :
    (touchAt G d x).card ≤ V.card + toll d := by
  let H := touchAt G d x
  let E := H.filter fun S => pitch S=2*d ∧ x-d ∈ fringe S
  let D := H.filter fun S => d=3 ∧ x-2 ∈ fringe S
  have hsub : H ⊆ G := filter_subset ..
  have hh {S : Block} (hs : S ∈ H) : supports d x S := (mem_filter.mp hs).2
  have he : E.card ≤ 2 := r.on_core hl ((filter_subset ..).trans hsub)
    (fun _ hs => (hh (mem_filter.mp hs).1).1)
    (fun _ hs => (mem_filter.mp hs).2.2) (fun _ hs => (mem_filter.mp hs).2.1)
  have hd : D.card ≤ 4*fine d := by
    by_cases hh' : d=3
    · rw [fine,ite_eq_left hh',mul_one]
      exact r.either_core hl ((filter_subset ..).trans hsub)
        (fun _ hs => (hh (mem_filter.mp hs).1).1) (fun _ hs => (mem_filter.mp hs).2.2)
    simp [D,hh']
  have hw : (H \ (E ∪ D)).card ≤ V.card := by
    apply count_cert (fun S z => z ∈ fringe S)
    · exact fun _ hs => hv _ (hsub (mem_sdiff.mp hs).1)
    intro S hs T ht z _ hz hz'
    by_contra hne
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    have ht := (mem_sdiff.mp ht).1
    apply hn
    rcases r.conflict (hsub hs) (hsub ht) hne (hh hs) (hh ht) hz hz' with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,h.1,h.2.2.1⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,h.1,h.2.1⟩)
  have hi : E ∪ D ⊆ H := union_subset (filter_subset ..) (filter_subset ..)
  have hj := card_sdiff_add_card_eq_card hi
  exact hj.ge.trans (Nat.add_le_add hw ((card_union_le ..).trans (Nat.add_le_add he hd)))


theorem Run.mixed (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T)
    (hx : x ∈ cut S) (hx' : x ∈ cut T) (hz : z ∈ fringe S) (hz' : z ∈ fringe T) :
    d=3 ∧ x-2 ∈ fringe S ∧ x-2 ∈ fringe T ∧ (pitch S=2*d ∨ pitch T=2*d) := by
  have he : pitch S ≠ pitch T := fun h => hne (r.same hl hs ht h hx hx' hz hz')
  rcases r.conflict hs ht hne (r.back hs hx) (r.back ht hx') hz hz' with h|h
  · exact (he (h.1.trans h.2.1.symm)).elim
  have := r.tracks hs
  have := r.tracks ht
  exact ⟨h.1,h.2.1,h.2.2,by omega⟩

theorem Run.at_cut (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S) (x : ℤ) :
    (here G cut x).card ≤ V.card + fine d := by
  let H := here G cut x
  let D := H.filter fun S => d=3 ∧ pitch S=2*d ∧ x-2 ∈ fringe S
  have hsub : H ⊆ G := filter_subset ..
  have hh {S : Block} (hs : S ∈ H) : x ∈ cut S := (mem_filter.mp hs).2
  have hd : D.card ≤ fine d := by
    by_cases hh' : d=3
    · rw [fine,ite_eq_left hh']
      apply card_le_one.mpr
      intro S hs T ht
      obtain ⟨hs,_,hs',hz⟩ := mem_filter.mp hs
      obtain ⟨ht,_,ht',hz'⟩ := mem_filter.mp ht
      exact r.same hl (hsub hs) (hsub ht) (hs'.trans ht'.symm) (hh hs) (hh ht) hz hz'
    simp [D,hh']
  have hw : (H \ D).card ≤ V.card := by
    apply count_cert (fun S z => z ∈ fringe S)
    · exact fun _ hs => hv _ (hsub (mem_sdiff.mp hs).1)
    intro S hs T ht z _ hz hz'
    by_contra hne
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
    obtain ⟨ht,hn'⟩ := mem_sdiff.mp ht
    obtain ⟨hd,h₁,h₂,he|he⟩ := r.mixed hl (hsub hs) (hsub ht) hne (hh hs) (hh ht) hz hz'
    · exact hn (mem_filter.mpr ⟨hs,hd,he,h₁⟩)
    exact hn' (mem_filter.mpr ⟨ht,hd,he,h₂⟩)
  have hi : D ⊆ H := filter_subset ..
  exact (card_sdiff_add_card_eq_card hi).ge.trans (Nat.add_le_add hw hd)

end ShortBound.Ledge

end
end Conjectures.Erdos272
