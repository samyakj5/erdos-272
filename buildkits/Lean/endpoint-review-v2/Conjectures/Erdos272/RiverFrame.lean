module

public import Conjectures.Erdos272.LagoonBlocks
public import Conjectures.Erdos272.BarCases

/-! Two complementary estimates for the family of sets below the second threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace WorstPoint.Dawn
open PairRay.DescentArm
open PairRay.Hit ShortBound
variable {n k t N i Q m : ℕ} {F G : Family} {B A E T X I Y P V Z : Block} {x c u : ℤ}

def riverSlots (k r : ℕ) := (k-3)*(k-2)+3+r
def portSlots (k r : ℕ) := (k-1)*(k-3)+1+r

def River (F : Family) (n k : ℕ) (far : Bool) :=
  ∃ I X T P V, Frame F n k I X T P V ∧
    (far = false ∨ (2 ≤ I.card ∧ I.card+4 ≤ k)) ∧
    ((I.card+T.card = k ∧ I.card+X.card+2=k) ∨
     (I.card+T.card+1 = k ∧ X.card = T.card ∧ P=∅))

def FarPair (F : Family) (k : ℕ) :=
  ∃ E ∈ lower F k, ∃ T ∈ lower F k, (E ∩ T).card+4 ≤ k

theorem extractFar (w : Witness F n c B) (r : Second F c u Y) (hB : Y.card ≤ B.card)
    (hn : 2*Y.card ≤ n) (z : FarPair F Y.card) : River F n Y.card true := by
  obtain ⟨E,hE,T,hT,hj⟩ := z
  have cover (S) (hS : S ∈ lower F Y.card) : u ∈ S ∧ c ∈ S := by
    obtain ⟨he,hl⟩ := mem_filter.mp hS
    constructor
    · by_contra h
      exact hl.not_ge (r.lower _ (mem_avoids.mpr ⟨he,h⟩))
    by_contra h
    exact hl.not_ge (hB.trans (w.lower _ (mem_avoids.mpr ⟨he,h⟩)))
  have he := (mem_filter.mp hE).1
  have ht := (mem_filter.mp hT).1
  let I := E ∩ T
  have hi : I ⊆ E := inter_subset_left
  have hi' : I ⊆ T := inter_subset_right
  have hp : 2 ≤ I.card := by
    have huc := cover _ hE
    have huc' := cover _ hT
    have hsub : ({c,u} : Block) ⊆ I :=
      insert_subset (mem_inter.mpr ⟨huc.2,huc'.2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨huc.1,huc'.1⟩))
    simpa [r.diff] using card_le_card hsub
  change I.card+4 ≤ Y.card at hj
  let b := Y.card-1-I.card
  have hb : I.card+b+1=Y.card := by unfold b; omega
  have h₁ := card_sdiff_add_card_eq_card hi
  have h₂ := card_sdiff_add_card_eq_card hi'
  have hte := (mem_filter.mp hT).2
  have hee := (mem_filter.mp hE).2
  have hdiff : E \ I ⊆ board n \ T := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨w.inside he hz,fun hv => hz' (mem_inter.mpr ⟨hz,hv⟩)⟩
  obtain ⟨X,hX,hX',hx⟩ := exists_subsuperset_card_eq hdiff
    (by omega : (E \ I).card ≤ b) (by
      have := card_sdiff_add_card_eq_card (w.inside ht)
      rw [card_board] at this
      omega)
  have hw : T \ I ⊆ board n \ X := by
    intro z hz
    have hy := (mem_sdiff.mp hz).1
    exact mem_sdiff.mpr ⟨w.inside ht hy,fun h => (mem_sdiff.mp (hX' h)).2 hy⟩
  obtain ⟨V,hV,hV',hv⟩ := exists_subsuperset_card_eq hw
    (by omega : (T \ I).card ≤ b) (by
      have := card_sdiff_add_card_eq_card (hX'.trans (sdiff_subset ..))
      rw [card_board] at this
      omega)
  refine ⟨I,X,V,∅,∅,⟨hi.trans (w.inside he),hX'.trans (sdiff_subset_sdiff Subset.rfl hi'),
    by omega,by omega,.inr ⟨hp,by omega,by omega⟩,empty_subset _,by simp,?_,?_,by simp⟩,
    .inr ⟨hp,hj⟩,.inr ⟨by omega,by omega,rfl⟩⟩
  · intro S hS hl
    obtain ⟨a,ha,ha'⟩ := hit_diff (w.good.hits he hS (w.good.ne w.many he)) hl
    obtain ⟨a',hb,hb'⟩ := hit_diff (w.good.hits ht hS (w.good.ne w.many ht)) hl
    exact .inl ⟨⟨a,hX ha,ha'⟩,⟨a',hV hb,hb'⟩⟩
  exact fun _ hx hv => (mem_sdiff.mp (hV' hv)).2 hx

theorem riverBundle (w : Witness F n c B) (hA : A ⊆ board n) (hy : Y ∈ F) (hk : Y.card = k)
    (hn : 2*k ≤ n) (hh : A.card+2 ≤ k) (hp : 1 ≤ (A ∩ Y).card)
    (hj : (A ∩ Y).card+3 ≤ k) (hP : P ⊆ board n) (hs : P.card ≤ 1 ∧ V.card ≤ 1)
    (hd : ∀ x ∈ P, x ∉ V)
    (ht : ∀ S ∈ F, Hits A S ∨ Hits P S ∧ Hits V S) : River F n k false := by
  let I := A ∩ Y
  let T := Y \ I
  have hi : I ⊆ Y := inter_subset_right
  have hu : T.card + I.card = k := (card_sdiff_add_card_eq_card hi).trans hk
  have ht' : (A \ Y).card + I.card = A.card := card_sdiff_add_card_inter A Y
  have h₁ : (A \ Y).card ≤ T.card-2 := by omega
  have h₂ : T.card-2 ≤ (board n \ Y).card := by
    have hT := card_sdiff_add_card_eq_card (w.inside hy)
    rw [card_board] at hT
    omega
  obtain ⟨X,hX,hX',hv⟩ := exists_subsuperset_card_eq
    (sdiff_subset_sdiff hA Subset.rfl) h₁ h₂
  change I.card+3 ≤ k at hj
  refine ⟨I,X,T,P,V,⟨hi.trans (w.inside hy),hX'.trans (sdiff_subset_sdiff Subset.rfl hi),hp,hj,
    .inl ⟨by omega,by omega⟩,hP,hs,?_,?_,hd⟩,Or.inl rfl,Or.inl ⟨by omega,by omega⟩⟩
  · intro S hS hno
    rcases ht S hS with ⟨x,hx,hx'⟩ |h
    · have hnx : x ∉ Y := fun hxT => hno ⟨x,mem_inter.mpr ⟨hx,hxT⟩,hx'⟩
      exact .inl ⟨⟨x,hX (mem_sdiff.mpr ⟨hx,hnx⟩),hx'⟩,
        hit_diff (w.good.hits hy hS (w.good.ne w.many hy)) hno⟩
    exact .inr h
  exact fun _ hx ht => (mem_sdiff.mp (hX' hx)).2 (mem_sdiff.mp ht).1

theorem riverDense (w : Witness F n c B) (r : Second F c u Y) (hB : Y.card ≤ B.card)
    (hn : 2*Y.card ≤ n) (h : Y.card < (lower F Y.card).card) : River F n Y.card false := by
  have hy := (mem_avoids.mp r.misses).1
  have huy := (mem_avoids.mp r.misses).2
  have cover (S : Block) (hS : S ∈ lower F Y.card) : u ∈ S ∧ c ∈ S := by
    obtain ⟨he,hl⟩ := mem_filter.mp hS
    constructor
    · by_contra h
      exact hl.not_ge (r.lower _ (mem_avoids.mpr ⟨he,h⟩))
    by_contra h
    exact hl.not_ge (hB.trans (w.lower _ (mem_avoids.mpr ⟨he,h⟩)))
  by_cases hv : ∃ E ∈ lower F Y.card, E.card+2 ≤ Y.card
  · obtain ⟨E,hE,hk⟩ := hv
    have he := (mem_filter.mp hE).1
    have hi : E ∩ Y ⊂ E := (ssubset_iff_of_subset inter_subset_left).mpr
      ⟨u,(cover E hE).1,fun hi => huy (mem_inter.mp hi).2⟩
    have hp : 1 ≤ (E ∩ Y).card := by
      obtain ⟨x,hx,hx'⟩ := w.good.hits he hy (w.good.ne w.many he)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
    exact riverBundle (P:=∅) (V:=∅) w (w.inside he) hy rfl hn hk hp
      (by have := card_lt_card hi; omega) (empty_subset _) (by simp) (by simp)
      (fun _ hs => .inl (w.good.hits he hs (w.good.ne w.many he)))
  have size (S : Block) (hS : S ∈ lower F Y.card) : S.card+1 = Y.card := by
    have := (mem_filter.mp hS).2
    have : ¬S.card+2 ≤ Y.card := fun hp => hv ⟨S,hS,hp⟩
    omega
  obtain ⟨E,hE,T,hT,x,hx,hxE,hxT,hd⟩ :
      ∃ E ∈ lower F Y.card, ∃ T ∈ lower F Y.card, ∃ x ∈ Y, x ∈ E ∧ x ∈ T ∧ E ≠ T := by
    by_contra hf
    apply h.not_ge
    apply count_cert (fun S x => x ∈ S)
    · exact fun _ hs => w.good.hits hy (mem_filter.mp hs).1 (w.good.ne w.many hy)
    exact fun S hs T ht x hx h₁ h₂ => by
      by_contra h
      exact hf ⟨S,hs,T,ht,x,hx,h₁,h₂,h⟩
  let I := E ∩ T
  have he := (mem_filter.mp hE).1
  have ht := (mem_filter.mp hT).1
  have hi : I ⊆ E := inter_subset_left
  have hj : I ⊆ T := inter_subset_right
  have hne := size _ hE
  have hnt := size _ hT
  have hnI : I.card < E.card := by
    by_contra! h
    exact hd ((eq_of_subset_of_card_le hi h).symm.trans
      (eq_of_subset_of_card_le hj (by omega)))
  have huc := cover _ hE
  have huc' := cover _ hT
  have hp : 2 ≤ I.card := by
    have hsub : ({c,u} : Block) ⊆ I :=
      insert_subset (mem_inter.mpr ⟨huc.2,huc'.2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨huc.1,huc'.1⟩))
    simpa [r.diff] using card_le_card hsub
  have h₁ := card_sdiff_add_card_eq_card hi
  have h₂ := card_sdiff_add_card_eq_card hj
  have hdiff : ∀ x ∈ E \ I, x ∉ T \ I := by
    intro z hz hz'
    exact (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hz').1⟩)
  have hmeet (S : Block) (hS : S ∈ F) (hl : ¬Hits I S) : Hits (E \ I) S ∧ Hits (T \ I) S :=
    ⟨hit_diff (w.good.hits he hS (w.good.ne w.many he)) hl,
     hit_diff (w.good.hits ht hS (w.good.ne w.many ht)) hl⟩
  by_cases hv : I.card+3 ≤ Y.card
  · exact ⟨I,E \ I,T \ I,∅,∅,⟨hi.trans (w.inside he),sdiff_subset_sdiff (w.inside he) Subset.rfl,
      by omega,hv,.inr ⟨hp,by omega,by omega⟩,empty_subset _,by simp,
      fun S hS hl => .inl (hmeet S hS hl),hdiff,by simp⟩,Or.inl rfl,.inr ⟨by omega,by omega,by simp⟩⟩
  have hu : I ∩ Y ⊂ I := (ssubset_iff_of_subset inter_subset_left).mpr
    ⟨u,mem_inter.mpr ⟨huc.1,huc'.1⟩,fun hu => huy (mem_inter.mp hu).2⟩
  exact riverBundle w (hi.trans (w.inside he)) hy rfl hn (by omega)
    (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨hxE,hxT⟩,hx⟩⟩)
    (by have := card_lt_card hu; omega) ((sdiff_subset ..).trans (w.inside he))
    ⟨by omega,by omega⟩ hdiff (fun S hS => or_iff_not_imp_left.mpr (hmeet S hS))

end WorstPoint.Dawn
end
end Conjectures.Erdos272

