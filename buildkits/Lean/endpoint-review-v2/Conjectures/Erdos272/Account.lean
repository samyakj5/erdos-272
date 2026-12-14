module

public import Conjectures.Erdos272.Ends

/-! An injection paying for interval and noninterval avoiders, and the exact bound in the dense case. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {B C : Block}
open scoped Classical

/-- The intervals for which just one of the two endpoints can vary. -/
def Border (n k : ℕ) (c : ℤ) (B : Block) : Prop :=
  B = trunk n k B ∧ (Lend k B = c ∨ Rend n k B = (n:ℤ)+1)

def tip (n k : ℕ) (B : Block) : ℤ :=
  if Rend n k B = (n:ℤ)+1 then Lend k B else Rend n k B

def Seen (F : Family) (n k : ℕ) (c x : ℤ) : Prop :=
  ∃ B ∈ avoids F c, B = trunk n k B ∧ x ∈ B

def tag (F : Family) (n k : ℕ) (c : ℤ) (B : Block) : ℤ :=
  if Seen F n k c (tip n k B) then tip n k B else c

theorem Dense.tip_hole (h : Dense F n k c) (hb : B ∈ avoids F c) :
    tip n k B ∈ holes F c n ∧ tip n k B ∉ B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have := h.low
  have := h.room
  unfold tip
  split
  · exact ⟨hole_of_miss (mem_board.mpr (by omega)) hb h1.2.2,h1.2.2⟩
  · exact ⟨hole_of_miss (mem_board.mpr (by omega)) hb h2.2.2,h2.2.2⟩

theorem Dense.at_tip (h : Dense F n k c) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hb' : Border n k c B) (ht' : Border n k c C)
    (hne : B ≠ C) : tip n k B ∈ C ∨ tip n k C ∈ B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  have h3 := h.left_end ht
  have h4 := h.right_end ht
  have := h.room
  have := h.pos
  have ht1 := hb'.2
  have ht2 := ht'.2
  have hm : Lend k B ≠ Lend k C ∨ Rend n k B ≠ Rend n k C := by
    by_contra! he
    exact hne (hb'.1.trans ((show trunk n k B = trunk n k C by
      rw [trunk,trunk,he.1,he.2]).trans ht'.1.symm))
  have inB : tip n k C ∈ B ↔ tip n k C ∈ Ioo (Lend k B) (Rend n k B) :=
    Finset.ext_iff.mp hb'.1 _
  have inC : tip n k B ∈ C ↔ tip n k B ∈ Ioo (Lend k C) (Rend n k C) :=
    Finset.ext_iff.mp ht'.1 _
  rw [inB,inC,mem_Ioo,mem_Ioo]
  unfold tip
  split_ifs <;> omega

theorem tag_seen (hs : Seen F n k c (tip n k B)) (_hb : B ∈ avoids F c)
    (ht : C ∈ avoids F c) (h : Dense F n k c) (hm : tip n k B ∈ C) :
    tag F n k c B ≠ tag F n k c C := by
  intro he
  rw [tag,ite_eq_left hs,tag] at he
  split at he
  · exact (h.tip_hole ht).2 (he ▸ hm)
  · exact (mem_avoids.mp ht).2 (he ▸ hm)

theorem Dense.tag_inj (h : Dense F n k c) (hb : B ∈ avoids F c) (ht : C ∈ avoids F c)
    (hb' : Border n k c B) (ht' : Border n k c C)
    (he : tag F n k c B = tag F n k c C) : B = C := by
  by_contra hn
  rcases h.at_tip hb ht hb' ht' hn with hx|hx
  · exact tag_seen ⟨C,ht,ht'.1,hx⟩ hb ht h hx he
  exact tag_seen ⟨B,hb,hb'.1,hx⟩ ht hb h hx he.symm

theorem Dense.extra_ne_tag (h : Dense F n k c) (hb : B ∈ avoids F c)
    (hx : x ∈ extra n k B) (C : Block) : x ≠ tag F n k c C := by
  unfold tag
  split
  · rename_i hs
    rintro rfl
    obtain ⟨T,ht,he,hu⟩ := hs
    have hbt := h.exclusive hb ht hx hu
    subst T
    exact (mem_sdiff.mp hx).2 (show tip n k C ∈ trunk n k B from
      (Finset.ext_iff.mp he _).mp hu)
  · rintro rfl
    exact (mem_avoids.mp hb).2 (mem_sdiff.mp hx).1

def uncharged (n k : ℕ) (c : ℤ) (B : Block) : Prop :=
  B ≠ trunk n k B ∨ Border n k c B

def assigned (n k : ℕ) (c : ℤ) (B : Block) : Prop :=
  B = trunk n k B ∧ c < Lend k B ∧ Rend n k B ≤ n

theorem Dense.avoid_split (h : Dense F n k c) (hb : B ∈ avoids F c) :
    uncharged n k c B ∨ assigned n k c B := by
  have h1 := h.left_end hb
  have h2 := h.right_end hb
  by_cases he : B = trunk n k B
  · by_cases ht : Lend k B = c ∨ Rend n k B = (n:ℤ)+1
    · exact .inl (.inr ⟨he,ht⟩)
    exact .inr ⟨he,by omega,by omega⟩
  · exact .inl (.inl he)

theorem Dense.avoid_pay (h : Dense F n k c) (hs : 2 ≤ (avoids F c).card) :
    (avoids F c).card ≤ (holes F c n).card + (gates F n k c).card := by
  let A := (avoids F c).filter (uncharged n k c)
  let D := (avoids F c).filter (assigned n k c)
  have h0 : (avoids F c).card ≤ A.card + D.card := by
    apply count_union
    intro B hb
    exact Or.imp (fun p => mem_filter.mpr ⟨hb,p⟩) (fun p => mem_filter.mpr ⟨hb,p⟩)
      (h.avoid_split hb)
  apply h0.trans
  apply Nat.add_le_add
  · apply count_cert (fun B x => x ∈ extra n k B ∨ (Border n k c B ∧ x = tag F n k c B))
    · intro B hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      rcases he with he|he
      · have hne : (extra n k B).Nonempty := by
          by_contra! hn
          have sub : B ⊆ trunk n k B := by
            intro x hx
            by_contra hy
            have h' : x ∈ extra n k B := mem_sdiff.mpr ⟨hx,hy⟩
            simp [hn] at h'
          exact he (Subset.antisymm sub (h.trunk_sub hb))
        obtain ⟨x,hx⟩ := hne
        obtain ⟨T,ht,hn⟩ := exists_mem_ne hs B
        have hin := (mem_sdiff.mp hx).1
        have ht' : x ∉ T := fun h' => hn (h.exclusive hb ht hx h').symm
        exact ⟨x,hole_of_miss (h.inside (avoids_sub _ _ hb) hin) ht ht',.inl hx⟩
      · refine ⟨tag F n k c B,?_,.inr ⟨he,rfl⟩⟩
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
  · apply count_inj (fun B => (Lend k B,Rend n k B))
    · intro B hb
      obtain ⟨hb,he,hl,hr⟩ := mem_filter.mp hb
      apply h.toBand.gate.mpr
      exact ⟨⟨hl,(h.left_end hb).2.1,(h.right_end hb).1,hr⟩,
        (show trunk n k B ∈ F from he ▸ (avoids_sub _ _ hb))⟩
    · intro B hb T ht he
      have h1 := (mem_filter.mp hb).2.1
      have h2 := (mem_filter.mp ht).2.1
      exact h1.trans ((congrArg (fun p : Pair => Ioo p.1 p.2) he).trans h2.symm)

theorem dense_bound (h : Dense F n k c) (hf : Good F) (hs : 1 ≤ (avoids F c).card) :
    F.card ≤ n.choose 2 + 1 := by
  by_cases hl : (avoids F c).card ≤ 2
  · exact few_avoiders hf h.inside h.centre hs hl
  have hr := h.toBand.redirect hf h.inside
  have hk := h.toBand.safe (h.inside.sub (through_sub F c)) F
  have hq := combined_pay hf h.inside (through_sub F c) (star_through F c)
    (gate_sub F n k c) hr hk
  rw [h.no_credits hf (by omega),card_empty] at hq
  have hb := h.avoid_pay (by omega)
  have hh := holes_card F c n
  have ht := split_through F c
  have h1 := base_decomp h.centre
  unfold base at h1
  omega

end
end Conjectures.Erdos272
