module

public import Mathlib.Order.Lattice.Nat
public import Conjectures.Erdos272.Eventual

/-! The source problem using distinct subsets of {1,…,n}, with no auxiliary hypotheses. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {n t k a d : ℕ} {A D : Finset ℕ} {S : Block} {F : Family} {G : Finset (Finset ℕ)}

/-- A progression of positive length with positive integer step, including singletons. -/
def progression (A : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧ A = (range k).image (fun i => a + i * d)

/-- The finite-family formulation. Members are distinct because G is a finset. -/
def admissible (n : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  G ⊆ (Icc 1 n).powerset ∧ (G : Set (Finset ℕ)).Pairwise (fun A D => progression (A ∩ D))

/-- The maximum on [n]. We will exhibit a family attaining this value. -/
def maximum (n : ℕ) : ℕ := sSup {k : ℕ | ∃ G, admissible n G ∧ G.card = k}

def toIntSet (A : Finset ℕ) : Block := A.image (fun j : ℕ => (j:ℤ))
def toNatSet (S : Block) : Finset ℕ := S.image Int.toNat

theorem toIntSet_inj : Function.Injective toIntSet :=
  image_injective Nat.cast_injective

theorem toIntSet_inter (A D : Finset ℕ) :
    toIntSet (A ∩ D) = toIntSet A ∩ toIntSet D :=
  image_inter A D Nat.cast_injective

theorem toIntSet_seq (a d k : ℕ) :
    toIntSet ((range k).image (fun i => a + i*d)) = seqAP a d k := by
  simp [toIntSet,seqAP,image_image,Function.comp_def]

theorem toIntSet_iff : AP (toIntSet A) ↔ progression A := by
  constructor
  · intro h
    obtain ⟨a,d,k,hd,hk,he⟩ := (ap_iff _).mp h
    have ha : a ∈ toIntSet A := by
      rw [he]
      exact mem_seqAP.mpr ⟨0,hk,by simp⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨j,d,k,hd,hk,toIntSet_inj (he.trans (toIntSet_seq j d k).symm)⟩
  rintro ⟨a,d,k,hd,hk,rfl⟩
  rw [toIntSet_seq]
  exact (seqAP_line _ hd hk).ap

theorem toIntSet_board : toIntSet A ⊆ board n ↔ A ⊆ Icc 1 n := by
  constructor
  · intro h j hj
    have := mem_board.mp (h (mem_image_of_mem _ hj))
    exact mem_Icc.mpr (by omega)
  intro h j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  have := mem_Icc.mp (h ha)
  exact mem_board.mpr (by omega)

theorem toIntSet_toNatSet (hb : S ⊆ board n) : toIntSet (toNatSet S) = S := by
  rw [toIntSet,toNatSet,image_image]
  refine (image_congr (g:=id) ?_).trans image_id
  intro x hx
  have h := mem_board.mp (hb hx)
  exact Int.toNat_of_nonneg (by omega)

theorem lift_iff :
    (Inside n (G.image toIntSet) ∧ Good (G.image toIntSet)) ↔ admissible n G := by
  constructor
  · rintro ⟨hb,hf⟩
    refine ⟨fun A ha => mem_powerset.mpr (toIntSet_board.mp (hb (mem_image_of_mem _ ha))),?_⟩
    intro A ha D hd hne
    rw [← toIntSet_iff,toIntSet_inter]
    exact hf (mem_image_of_mem _ ha) (mem_image_of_mem _ hd) (toIntSet_inj.ne hne)
  rintro ⟨hb,hf⟩
  constructor
  · intro S hs
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
    exact toIntSet_board.mpr (mem_powerset.mp (hb ha))
  intro S hs T ht hne
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨D,hd,rfl⟩ := mem_image.mp ht
  rw [← toIntSet_inter,toIntSet_iff]
  exact hf ha hd (fun he => hne (congrArg _ he))

theorem toIntSet_toNatFamily (hb : Inside n F) :
    (F.image toNatSet).image toIntSet = F := by
  rw [image_image]
  refine (image_congr (g:=id) ?_).trans image_id
  exact fun _ hs => toIntSet_toNatSet (hb hs)

theorem realizable_iff :
    (∃ G, admissible n G ∧ G.card = k) ↔ (∃ F, Inside n F ∧ Good F ∧ F.card = k) := by
  constructor
  · rintro ⟨G,hg,rfl⟩
    obtain ⟨hb,hf⟩ := lift_iff.mpr hg
    exact ⟨_,hb,hf,card_image_of_injective _ toIntSet_inj⟩
  rintro ⟨F,hb,hf,rfl⟩
  refine ⟨F.image toNatSet, lift_iff.mp ?_,?_⟩
  · rw [toIntSet_toNatFamily hb]
    exact ⟨hb,hf⟩
  rw [← card_image_of_injective _ toIntSet_inj,toIntSet_toNatFamily hb]

/-- The explicit indexed formulation rules out repeated copies of a set. -/
theorem indexed_iff :
    (∃ A : Fin k → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ Icc 1 n) ∧
      ∀ i j, i ≠ j → progression (A i ∩ A j)) ↔
    (∃ G, admissible n G ∧ G.card = k) := by
  constructor
  · rintro ⟨A,hi,hb,hp⟩
    refine ⟨univ.image A,⟨?_,?_⟩,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]⟩
    · intro S hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (hb i)
    intro S hs T ht hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact hp i j (fun he => hne (congrArg A he))
  rintro ⟨G,⟨hb,hp⟩,rfl⟩
  let e := G.equivFin.symm
  have hi : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  exact ⟨_,hi,fun i => mem_powerset.mp (hb (e i).property),
    fun i j he => hp (e i).property (e j).property (hi.ne he)⟩

theorem ceiling_quarter (n : ℕ) : IsLeast {a : ℕ | n ≤ 4*a} ((n+3)/4) := by
  refine ⟨show n ≤ 4*((n+3)/4) by omega,?_⟩
  intro a ha
  change n ≤ 4*a at ha
  omega

theorem nat_exact_of_size (hn : Size n t) :
    IsGreatest {k : ℕ | ∃ G, admissible n G ∧ G.card = k} (n.choose 2 + (n+3)/4) := by
  refine ⟨realizable_iff.mpr (exact_of_size hn).1,?_⟩
  exact fun _ h => (exact_of_size hn).2 (realizable_iff.mp h)

/-- An equality of maximum cardinalities for all sufficiently large n. -/
theorem eventual_maximum : ∃ N : ℕ, ∀ n ≥ N, maximum n = n.choose 2 + (n+3)/4 := by
  obtain ⟨N,hN⟩ := size_eventual
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,ht⟩ := hN n hn
  exact (nat_exact_of_size ht).csSup_eq

/-- The largest t for all sufficiently large n, with only the source predicates visible. -/
theorem erdos_272_eventual :
    ∃ N : ℕ, ∀ n ≥ N, IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  obtain ⟨N,hN⟩ := size_eventual
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,ht⟩ := hN n hn
  refine ⟨indexed_iff.mpr (nat_exact_of_size ht).1,?_⟩
  exact fun _ h => (nat_exact_of_size ht).2 (indexed_iff.mp h)

end
end Conjectures.Erdos272
