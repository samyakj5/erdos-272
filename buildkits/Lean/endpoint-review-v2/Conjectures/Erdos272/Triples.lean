module

public import Conjectures.Erdos272.Spine

/-! Packing private ordered triples. A short longest progression gives many per member. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {P : Block}
open scoped Classical

abbrev Triple := ℤ × Pair
def boxThree (S : Block) := S ×ˢ (S ×ˢ S)
def privateTriples (S : Block) :=
  (boxThree S).filter fun p => ¬ Spans S p.1 p.2.1 p.2.2

@[simp] theorem mem_triple {p : Triple} :
    p ∈ privateTriples S ↔ p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S ∧
      ¬ Spans S p.1 p.2.1 p.2.2 := by
  simp only [privateTriples,mem_filter,boxThree,mem_product,and_assoc]

theorem pack_triples (hf : Good F) (hb : Inside n F)
    (hk : ∀ S ∈ F, k ≤ (privateTriples S).card) :
    F.card*k ≤ n^3 := by
  have hcard : (boxThree (board n)).card = n^3 := by
    rw [boxThree,card_product,card_product,card_board]
    ring
  rw [← hcard]
  apply count_pack privateTriples _ _ k hk
  · intro S hs p hp
    obtain ⟨hx,hy,hz,_⟩ := mem_triple.mp hp
    exact mem_product.mpr ⟨hb hs hx,mem_product.mpr ⟨hb hs hy,hb hs hz⟩⟩
  · intro S hs T ht p hp hp'
    obtain ⟨hx,hy,hz,h⟩ := mem_triple.mp hp
    obtain ⟨hx',hy',hz',_⟩ := mem_triple.mp hp'
    exact hf.unique hs ht hx hy hz hx' hy' hz' h

def rowTriples (S : Block) (z : ℤ) : Pool :=
  (S ×ˢ S).filter (fun p => ¬ Spans S z p.1 p.2)

theorem pack_rows (hs : T ⊆ S) (hk : ∀ z ∈ T, k ≤ (rowTriples S z).card) :
    T.card*k ≤ (privateTriples S).card := by
  apply count_pack (fun z => (rowTriples S z).image (Prod.mk z))
  · intro z hz p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    exact mem_triple.mpr ⟨hs hz,(mem_product.mp hq).1,(mem_product.mp hq).2,hh⟩
  · intro x _ y _ p hx hy
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,_,he⟩ := mem_image.mp hy
    exact (congrArg Prod.fst he).symm
  · intro z hz
    rw [card_image_of_injective _ (fun a b he => congrArg Prod.snd he)]
    exact hk z hz

theorem Size.gap (h : Size n t) {i j C : ℕ} (hij : i < j) (hc : C ≤ 10^40) :
    C*t^i ≤ t^j := by
  calc
    C*t^i ≤ t*t^i := Nat.mul_le_mul_right _ (hc.trans h.big)
    _ = t^(i+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right h.pos hij

theorem short_row (h : Longest S P) (hb : S ⊆ board n) (hn : Size n t)
    (hs : t^40 < S.card) (hm : P.card < t^38) (hz : z ∈ S) :
    t^78 ≤ (rowTriples S z).card := by
  let D (x : ℤ) := S.filter (fun y => ¬ Spans S z x y)
  have hd : ∀ x ∈ S.erase z, t^39 ≤ (D x).card := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    have hu := reachable_many h hz hx hne.symm hb hn
    have hw := card_filter_add_card_filter_not (s := S) (Spans S z x)
    have hh : t*P.card ≤ t^39 :=
      (Nat.mul_le_mul_left t hm.le).trans (le_of_eq (pow_succ' t 38).symm)
    have := hn.gap (by decide : 39 < 40) (by decide : 2 ≤ 10^40)
    dsimp [D]
    omega
  have hx : t^39 ≤ (S.erase z).card := by
    rw [card_erase_of_mem hz]
    have := Nat.pow_le_pow_right hn.pos (by decide : 39 ≤ 40)
    omega
  rw [show 78 = 39+39 by decide,pow_add]
  apply (Nat.mul_le_mul_right _ hx).trans
  apply count_pack (fun x => (D x).image (Prod.mk x))
  · intro x hx p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_erase.mp hx).2,(mem_filter.mp hy).1⟩,
      (mem_filter.mp hy).2⟩
  · intro x _ y _ p hx hy
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    obtain ⟨u,_,he⟩ := mem_image.mp hy
    exact (congrArg Prod.fst he).symm
  · intro x hx
    rw [card_image_of_injective _ (fun a b he => congrArg Prod.snd he)]
    exact hd x hx

theorem short_spine (h : Longest S P) (hb : S ⊆ board n) (hn : Size n t)
    (hs : t^40 < S.card) (hm : P.card < t^38) :
    t^118 ≤ (privateTriples S).card := by
  rw [show 118 = 40+78 by decide,pow_add]
  exact (Nat.mul_le_mul_right _ hs.le).trans
    (pack_rows Subset.rfl (fun _ => short_row h hb hn hs hm))

end
end Conjectures.Erdos272
