module
public import Definitions

/-! Equivalence to the literal indexed statement in the proof archive. -/

@[expose] public section
namespace Erdos272
open Finset

/-- No infinite length can occur, and a zero step can be replaced by step one. -/
theorem ap_equiv (S : Finset ℕ) :
    (∃ l > 0, (SetLike.coe S).IsAPOfLength l) ↔
    ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧ S = (range k).image (fun u => a + u*d) := by
  constructor
  · rintro ⟨l,hl,a,d,heq,hs⟩
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard] at heq
    subst l
    have hk : 0 < S.card := by exact_mod_cast hl
    by_cases hd : d = 0
    · subst d
      refine ⟨a,1,1,by decide,by decide,?_⟩
      ext x
      rw [← Finset.mem_coe, hs]
      have hex : ∃ i, i < S.card := ⟨0,hk⟩
      simp [hex, eq_comm]
    refine ⟨a,d,S.card,Nat.pos_of_ne_zero hd,hk,?_⟩
    ext x
    rw [← Finset.mem_coe, hs]
    simp
  · rintro ⟨a,d,k,hd,hk,rfl⟩
    have hi : Function.Injective (fun u : ℕ => a + u*d) :=
      fun _ _ h => Nat.mul_right_cancel hd (Nat.add_left_cancel h)
    refine ⟨(k : ℕ∞),by exact_mod_cast hk,a,d,?_,?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hi,
        card_range]
    · ext x
      simp

/-- Our literal formula before taking the maximum. -/
def indexedSizes (n : ℕ) : Set ℕ :=
    {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
      (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
        A i ∩ A j = (Finset.range k).image (fun u => a + u*d)}

theorem sizes_eq (n : ℕ) :
    indexedSizes n = {#A | (A : _) (_ : IsArithInterSet n A)} := by
  ext t
  constructor
  · rintro ⟨A,hi,hb,hp⟩
    refine ⟨univ.image A,⟨?_,?_⟩,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]⟩
    · intro S hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (hb i)
    intro S hs T ht hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact (ap_equiv _).mpr (hp i j (fun he => hne (congrArg A he)))
  rintro ⟨G,⟨hb,hp⟩,rfl⟩
  let e := G.equivFin.symm
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  exact ⟨_,hi,fun i => mem_powerset.mp (hb (e i).property),
    fun i j he => (ap_equiv _).mp (hp (e i).property (e j).property (hi.ne he))⟩

theorem maximum_attained (n : ℕ) :
    IsGreatest (indexedSizes n) (maxArithInterCard n) := by
  classical
  rw [sizes_eq]
  let allF := ((Icc 1 n).powerset.powerset).filter (IsArithInterSet n)
  have h0 : (∅ : Finset (Finset ℕ)) ∈ allF := by
    simp [allF, IsArithInterSet]
  obtain ⟨G,hG,hmax⟩ := allF.exists_max_image Finset.card ⟨∅,h0⟩
  have best : IsGreatest {#A | (A : _) (_ : IsArithInterSet n A)} (#G) := by
    refine ⟨⟨G,(mem_filter.mp hG).2,rfl⟩,?_⟩
    rintro _ ⟨A,ha,rfl⟩
    exact hmax A (mem_filter.mpr ⟨mem_powerset.mpr ha.1,ha⟩)
  unfold maxArithInterCard
  rw [best.csSup_eq]
  exact best

theorem statement_equiv (n m : ℕ) :
    maxArithInterCard n = m ↔ IsGreatest (indexedSizes n) m :=
  ⟨fun h => h ▸ maximum_attained n, fun h => (maximum_attained n).unique h⟩

theorem full_statement_equiv :
    (∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N) ↔
    ∀ n : ℕ, 1 ≤ n → IsGreatest (indexedSizes n) (n.choose 2 + (n+3)/4) := by
  simp only [statement_equiv, erdos_272.answer]

end Erdos272
