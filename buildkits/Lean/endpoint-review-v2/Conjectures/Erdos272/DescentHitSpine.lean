module

public import Conjectures.Erdos272.DescentTwins

/-! A long progression meeting a witness lies in the chosen longest core. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace PairRay.Hit
open scoped Classical
open ShortBound WorstPoint DescentArm
variable {n t d e : ℕ} {x y : ℤ} {G : Family} {D P Q S W : Block}

/-- An almost full progression contains two consecutive terms in any other such progression. -/
theorem common_step (hp : Line P d) (hq : Line Q e) (hp' : P ⊆ S) (hq' : Q ⊆ S)
    (hs : S.card+1 < P.card + Q.card - (S \ Q).card) :
    e ∣ d ∧ (P ∩ Q).Nonempty := by
  have ha : (trim P d 1 ∩ Q).card + (trim P d 1 \ Q).card = (trim P d 1).card :=
    card_inter_add_card_sdiff _ _
  have hb := card_le_card (show trim P d 1 \ Q ⊆ S \ Q from
    sdiff_subset_sdiff ((filter_subset ..).trans hp') Subset.rfl)
  have hc := trim_size hp 1
  have hd := card_sdiff_add_card_eq_card hq'
  have hi : (S \ Q).card < (trim P d 1 ∩ Q).card := by omega
  by_cases hh : ∃ z ∈ trim P d 1 ∩ Q, z - (d:ℤ) ∈ Q
  · obtain ⟨z,hz,hz'⟩ := hh
    obtain ⟨hz,hy⟩ := mem_inter.mp hz
    exact ⟨Int.natCast_dvd_natCast.mp (by simpa using hq.divides hz' hy),
      z,mem_inter.mpr ⟨(mem_trim.mp hz).1,hy⟩⟩
  exfalso
  apply hi.not_ge
  apply count_inj (fun z => z - (d:ℤ))
  · intro z hz
    exact mem_sdiff.mpr ⟨hp' (by simpa using trim_start hp (mem_inter.mp hz).1),
      fun he => hh ⟨z,hz,he⟩⟩
  exact fun _ _ _ _ h => by omega

theorem long_sub (hs : 3*t ≤ S.card+1) (hp : Line P d) (hp' : P ⊆ S)
    (hl : (S \ P).card < t) : P ⊆ core S := by
  have h := core_longest (hp.ne.mono hp')
  obtain ⟨e,hq⟩ := h.ap
  have hh := h.longest hp' hp.ap
  have hm := card_sdiff_add_card_eq_card hp'
  have hu := card_sdiff_add_card_eq_card h.sub
  obtain ⟨hd,hw⟩ := common_step hp hq hp' h.sub (by omega)
  have he := (common_step hq hp h.sub hp' (by omega)).1
  obtain rfl := Nat.dvd_antisymm he hd
  obtain ⟨z,hz⟩ := hw
  exact h.no_extend hq hp hp' (mem_inter.mp hz).2 (mem_inter.mp hz).1

theorem hit_ray (hs : 3*t ≤ S.card+1) (hj : joins S x y d) (hd : x ∈ D ∨ y ∈ D)
    (hl : (S \ reachable S x d).card < t) : Hits D (core S) := by
  obtain ⟨T,ht,ht',hx,hy⟩ := hj
  have hx' : x ∈ reachable S x d := mem_filter.mpr ⟨ht hx,T,ht,ht',hx,hx⟩
  have hy' : y ∈ reachable S x d := mem_filter.mpr ⟨ht hy,T,ht,ht',hx,hy⟩
  have hp : Line (reachable S x d) d := by
    apply line_of_centre ht'.pos hx'
    intro z hz _
    obtain ⟨_,U,hu,hu',ha,hb⟩ := mem_filter.mp hz
    exact ⟨U,fun w hw => mem_filter.mpr ⟨hu hw,U,hu,hu',ha,hw⟩,hu',ha,hb⟩
  have hb := long_sub hs hp (filter_subset ..) hl
  exact hd.elim (fun h => ⟨x,h,hb hx'⟩) (fun h => ⟨y,h,hb hy'⟩)

def raised (D : Block) (t : ℕ) (S : Block) :=
  if Hits D (core S) ∨ S.card+1 < 3*t then clipped t S else t

def totalHit (D : Block) (G : Family) (t : ℕ) := ∑ S ∈ G, raised D t S

end PairRay.Hit

end
end Conjectures.Erdos272
