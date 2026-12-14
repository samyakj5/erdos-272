module

public import Conjectures.Erdos272.PairRayGateEnds

/-! Assigning every avoider either a missing point or the endpoints of an interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

/-- The intervals for which just one of the two endpoints can vary. -/
def Border (n : ℕ) (p : ℤ) (c : ℤ) (B : Block) : Prop :=
  B = trunk n p B ∧ (leftEnd p B = c ∨ rightEnd n p B = (n:ℤ)+1)

def tip (n : ℕ) (p : ℤ) (B : Block) : ℤ :=
  if rightEnd n p B = (n:ℤ)+1 then leftEnd p B else rightEnd n p B

def Seen (F : Family) (n : ℕ) (p : ℤ) (c x : ℤ) : Prop :=
  ∃ B ∈ avoids F c, B = trunk n p B ∧ x ∈ B

def tag (F : Family) (n : ℕ) (p : ℤ) (c : ℤ) (B : Block) : ℤ :=
  if Seen F n p c (tip n p B) then tip n p B else c

theorem Common.tip_hole (h : Common F n c p) (hb : B ∈ avoids F c) :
    tip n p B ∈ holes F c n ∧ tip n p B ∉ B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have := mem_board.mp h.centre
  have := mem_board.mp h.point
  unfold tip
  split
  · exact ⟨hole_of_miss (mem_board.mpr (by omega)) hb h1.2.2,h1.2.2⟩
  · exact ⟨hole_of_miss (mem_board.mpr (by omega)) hb h2.2.2,h2.2.2⟩

theorem Common.at_tip (h : Common F n c p) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hb' : Border n p c B) (ht' : Border n p c C)
    (hne : B ≠ C) : tip n p B ∈ C ∨ tip n p C ∈ B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have h3 := h.left_end ht
  have h4 := h.right_end ht
  have := mem_board.mp h.point
  have := h.lt
  have ht1 := hb'.2
  have ht2 := ht'.2
  have hm : leftEnd p B ≠ leftEnd p C ∨ rightEnd n p B ≠ rightEnd n p C := by
    by_contra! he
    exact hne (hb'.1.trans ((show trunk n p B = trunk n p C by
      rw [trunk,trunk,he.1,he.2]).trans ht'.1.symm))
  have inB : tip n p C ∈ B ↔ tip n p C ∈ Ioo (leftEnd p B) (rightEnd n p B) :=
    Finset.ext_iff.mp hb'.1 _
  have inC : tip n p B ∈ C ↔ tip n p B ∈ Ioo (leftEnd p C) (rightEnd n p C) :=
    Finset.ext_iff.mp ht'.1 _
  rw [inB,inC,mem_Ioo,mem_Ioo]
  unfold tip
  split_ifs <;> omega

theorem tag_seen (hs : Seen F n p c (tip n p B)) (_hb : B ∈ avoids F c)
    (ht : C ∈ avoids F c) (h : Common F n c p) (hm : tip n p B ∈ C) :
    tag F n p c B ≠ tag F n p c C := by
  intro he
  rw [tag,ite_eq_left hs,tag] at he
  split at he
  · exact (h.tip_hole ht).2 (he ▸ hm)
  · exact (mem_avoids.mp ht).2 (he ▸ hm)

theorem Common.tag_inj (h : Common F n c p) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hb' : Border n p c B) (ht' : Border n p c C)
    (he : tag F n p c B = tag F n p c C) : B = C := by
  by_contra hn
  rcases h.at_tip hb ht hb' ht' hn with hx|hx
  · exact tag_seen ⟨C,ht,ht'.1,hx⟩ hb ht h hx he
  exact tag_seen ⟨B,hb,hb'.1,hx⟩ ht hb h hx he.symm

theorem Common.extra_ne_tag (h : Common F n c p) (hb : B ∈ avoids F c)
    (hx : x ∈ extra n p B) (C : Block) : x ≠ tag F n p c C := by
  unfold tag
  split
  · rename_i hs
    rintro rfl
    obtain ⟨T,ht,he,hu⟩ := hs
    have hbt := h.exclusive hb ht hx hu
    subst T
    exact (mem_sdiff.mp hx).2 (show tip n p C ∈ trunk n p B from
      (Finset.ext_iff.mp he _).mp hu)
  · rintro rfl
    exact (mem_avoids.mp hb).2 (mem_sdiff.mp hx).1

def uncharged (n : ℕ) (p : ℤ) (c : ℤ) (B : Block) : Prop :=
  B ≠ trunk n p B ∨ Border n p c B

def assigned (n : ℕ) (p : ℤ) (c : ℤ) (B : Block) : Prop :=
  B = trunk n p B ∧ c < leftEnd p B ∧ rightEnd n p B ≤ n

theorem Common.avoid_split (h : Common F n c p) (hb : B ∈ avoids F c) :
    uncharged n p c B ∨ assigned n p c B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  by_cases he : B = trunk n p B
  · by_cases ht : leftEnd p B = c ∨ rightEnd n p B = (n:ℤ)+1
    · exact .inl (.inr ⟨he,ht⟩)
    exact .inr ⟨he,by omega,by omega⟩
  · exact .inl (.inl he)

theorem Common.avoid_pay (h : Common F n c p) (hs : 2 ≤ (avoids F c).card) :
    (avoids F c).card ≤ (holes F c n).card + (openings F n c).card := by
  let A := (avoids F c).filter (uncharged n p c)
  let D := (avoids F c).filter (assigned n p c)
  have h0 : (avoids F c).card ≤ A.card + D.card := by
    apply count_union
    intro B hb
    exact Or.imp (fun p => mem_filter.mpr ⟨hb,p⟩) (fun p => mem_filter.mpr ⟨hb,p⟩)
      (h.avoid_split hb)
  apply h0.trans
  apply Nat.add_le_add
  · apply count_cert (fun B x => x ∈ extra n p B ∨ (Border n p c B ∧ x = tag F n p c B))
    · intro B hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      rcases he with he|he
      · have hne : (extra n p B).Nonempty := by
          by_contra! hn
          have sub : B ⊆ trunk n p B := by
            intro x hx
            by_contra hy
            have h' : x ∈ extra n p B := mem_sdiff.mpr ⟨hx,hy⟩
            simp [hn] at h'
          exact he (Subset.antisymm sub (h.trunk_sub hb))
        obtain ⟨x,hx⟩ := hne
        obtain ⟨T,ht,hn⟩ := exists_mem_ne hs B
        have hin := (mem_sdiff.mp hx).1
        have ht' : x ∉ T := fun h' => hn (h.exclusive hb ht hx h').symm
        exact ⟨x,hole_of_miss (h.inside (avoids_sub _ _ hb) hin) ht ht',.inl hx⟩
      · refine ⟨tag F n p c B,?_,.inr ⟨he,rfl⟩⟩
        unfold tag
        split
        · exact (h.tip_hole hb).1
        exact hole_of_miss h.centre hb (mem_avoids.mp hb).2
    · intro B hb T ht x _ he he'
      have hb' := (mem_filter.mp hb).1
      have ht' := (mem_filter.mp ht).1
      rcases he with hx|⟨hB,hx⟩ <;> rcases he' with hy|⟨hT,hy⟩
      · exact h.exclusive hb' ht' hx (mem_sdiff.mp hy).1
      · exact (h.extra_ne_tag hb' hx T hy).elim
      · exact (h.extra_ne_tag ht' hy B hx).elim
      · exact h.tag_inj hb' ht' hB hT (hx.symm.trans hy)
  · apply count_inj (fun B => (leftEnd p B,rightEnd n p B))
    · intro B hb
      obtain ⟨hb,he,hl,hr⟩ := mem_filter.mp hb
      have hi := h.left_end hb
      have hj := h.right_end hb
      have hc := mem_board.mp h.centre
      apply mem_filter.mpr
      refine ⟨mem_links.mpr ?_,hl,(show trunk n p B ∈ F from he ▸ (avoids_sub _ _ hb))⟩
      dsimp only
      rw [mem_board,mem_board]
      omega
    · intro B hb T ht he
      have h1 := (mem_filter.mp hb).2.1
      have h2 := (mem_filter.mp ht).2.1
      exact h1.trans ((congrArg (fun p : Pair => Ioo p.1 p.2) he).trans h2.symm)


end GatePay

end
end Conjectures.Erdos272
