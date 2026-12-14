module

public import Conjectures.Erdos272.LostTriples

/-! Fringe positions of high uncovered degree lie in two tails. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace Holes

variable {a : ℤ} {L : ℕ}

def away (n : ℕ) (A : Family) (x : ℤ) :=
  (board n).filter (Blank A x)

def allowed (n : ℕ) (A : Family) (L : ℕ) :=
  (board n).filter fun x => L ≤ (away n A x).card

theorem mem_away : y ∈ away n A x ↔ y ∈ board n ∧ Blank A x y := mem_filter
theorem mem_allowed : x ∈ allowed n A L ↔ x ∈ board n ∧ L ≤ (away n A x).card := mem_filter

theorem Atlas.left (h : Atlas n A a) (hx : x ∈ allowed n A L) (hl : x ≤ a)
    (hy : y ∈ board n) (hyx : y ≤ x) : y ∈ allowed n A L := by
  apply mem_allowed.mpr
  refine ⟨hy,(mem_allowed.mp hx).2.trans (card_le_card ?_)⟩
  intro z hz
  obtain ⟨hz,hb⟩ := mem_away.mp hz
  exact mem_away.mpr ⟨hz,fun I hI hY => hb I hI (segment (h.line hI) hY (h.centre hI) hyx hl)⟩

theorem Atlas.right (h : Atlas n A a) (hx : x ∈ allowed n A L) (hl : a ≤ x)
    (hy : y ∈ board n) (hxy : x ≤ y) : y ∈ allowed n A L := by
  apply mem_allowed.mpr
  refine ⟨hy,(mem_allowed.mp hx).2.trans (card_le_card ?_)⟩
  intro z hz
  obtain ⟨hz,hb⟩ := mem_away.mp hz
  exact mem_away.mpr ⟨hz,fun I hI hY => hb I hI (segment (h.line hI) (h.centre hI) hY hl hxy)⟩

def degreeSet (A : Family) (x : ℤ) := (region A).filter (Blank A x)

theorem degree_sum (A : Family) :
    ∑ x ∈ region A, (degreeSet A x).card ≤ 2 * (holes A).card := by
  let f := fun x : ℤ => (degreeSet A x).image (Prod.mk x)
  have he (x : ℤ) (_ : x ∈ region A) : (degreeSet A x).card = (f x).card :=
    (card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)).symm
  rw [sum_congr rfl he,two_mul]
  have hp : (holes A).card + ((holes A).image Prod.swap).card ≤
      (holes A).card + (holes A).card := Nat.add_le_add_left card_image_le _
  apply le_trans _ ((card_union_le _ _).trans hp)
  apply count_disjoint f
  · intro x hx p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    rcases le_total x y with h|h
    · exact mem_union.mpr (.inl (mem_holes.mpr ⟨hx,hy,h,hb⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(y,x),mem_holes.mpr ⟨hy,hx,h,hb.swap⟩,rfl⟩))
  intro x _ y _ p hp hq
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  obtain ⟨r,_,hr⟩ := mem_image.mp hq
  exact (congrArg Prod.fst hr).symm

def exterior (n : ℕ) (A : Family) := board n \ region A

theorem Atlas.cut (h : Atlas n A a) :
    (exterior n A).card + (region A).card = n := by
  rw [exterior,card_sdiff_add_card_eq_card h.sub,card_board]

theorem miss (n : ℕ) (A : Family) (x : ℤ) :
    (away n A x).card ≤ (degreeSet A x).card + (exterior n A).card := by
  apply count_union
  intro y hy
  obtain ⟨hy,hb⟩ := mem_away.mp hy
  by_cases hj : y ∈ region A
  · exact .inl (mem_filter.mpr ⟨hj,hb⟩)
  exact .inr (mem_sdiff.mpr ⟨hy,hj⟩)

theorem links (n : ℕ) (A : Family) (L : ℕ) :
    ((allowed n A L).card - (exterior n A).card)*(L - (exterior n A).card) ≤
    2*(holes A).card := by
  let X := allowed n A L ∩ region A
  have hx : (allowed n A L).card ≤ X.card + (exterior n A).card := by
    apply count_union
    intro y hy
    by_cases hj : y ∈ region A
    · exact .inl (mem_inter.mpr ⟨hy,hj⟩)
    exact .inr (mem_sdiff.mpr ⟨(mem_allowed.mp hy).1,hj⟩)
  have ht (x : ℤ) (ha : x ∈ X) : L - (exterior n A).card ≤ (degreeSet A x).card := by
    have hh := (mem_allowed.mp (mem_inter.mp ha).1).2.trans (miss n A x)
    omega
  have hc := (sum_le_sum ht).trans ((sum_le_sum_of_subset (show X ⊆ region A from
    inter_subset_right)).trans (degree_sum A))
  simpa using (Nat.mul_le_mul_right (L - (exterior n A).card)
    (show (allowed n A L).card - (exterior n A).card ≤ X.card by omega)).trans
      (by simpa using hc : X.card * (L - (exterior n A).card) ≤ 2*(holes A).card)

theorem Atlas.space (h : Atlas n A a) :
    4*(holes A).card + (exterior n A).card*(2*n-(exterior n A).card) ≤ deficit n A := by
  have h₁ := h.cut
  have h₂ := h.eq
  have h₃ := h.cells
  have h₄ : 2*n-(exterior n A).card = n + (region A).card := by omega
  rw [h₄]
  nlinarith only [h₂,h₃,congrArg (fun b : ℕ => b * (n+(region A).card)) h₁,h.size]


private theorem labels_arith {e o L D n M : ℕ} (ho : o ≤ n)
    (hs : 4*M+o*(2*n-o) ≤ D) (hl : (e-o)*(L-o) ≤ 2*M)
    (hb : L ≤ n) (hd : D+2*L*L < 2*L*n) : 2*L*e ≤ D := by
  have ho' : o < L := by
    by_contra! hh
    have h₁ : 2*n-o+o=2*n := by omega
    have t := Nat.mul_le_mul_right (2*n-o-L) hh
    have l : 2*n-o-L+L=2*n-o := by omega
    nlinarith only [t,hs,hd,congrArg (fun b : ℕ => L*b) h₁,
      congrArg (fun b : ℕ => L*b) l,congrArg (fun b : ℕ => o*b) l,Nat.zero_le M,
      Nat.zero_le (L^2)]
  have h₁ : 2*n-o+o=2*n := by omega
  have h₂ : L-o+o=L := by omega
  have h₃ : e*(L-o) ≤ 2*M+o*(L-o) := by
    have he : e ≤ e-o+o := by omega
    exact (Nat.mul_le_mul_right (L-o) he).trans (by rw [add_mul]; exact Nat.add_le_add_right hl _)
  have h₄ : 2*e*(L-o)+2*o*n+o^2 ≤ D+2*o*L := by
    nlinarith only [h₃,hs,congrArg (fun b : ℕ => o*b) h₁,
      congrArg (fun b : ℕ => o*b) h₂]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L-o by omega)
  nlinarith only [Nat.mul_le_mul_left L h₄,Nat.mul_le_mul_left o hd.le,
    congrArg (fun b : ℕ => D*b) h₂,Nat.zero_le (L*o^2)]

theorem Atlas.allowed_bound (h : Atlas n A a) (hl : L ≤ n)
    (hd : deficit n A + 2*L*L < 2*L*n) :
    2*L*(allowed n A L).card ≤ deficit n A :=
  labels_arith (by have := h.cut; omega) h.space (links n A L) hl hd

def Solid (S : Block) := ∀ ⦃x y z : ℤ⦄, x ∈ S → y ∈ S → x ≤ z → z ≤ y → z ∈ S

theorem solid_board (n : ℕ) : Solid (board n) := by
  intro x y z hx hy hl hr
  exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans hl, hr.trans (mem_Icc.mp hy).2⟩

def SameGrid (T : Block) (d : ℕ) : Prop :=
  ∀ ⦃x y : ℤ⦄, x ∈ T → y ∈ T → (d:ℤ) ∣ y-x

theorem count_residue (hs : Solid S) (ht : SameGrid T d) (hb : T ⊆ S) (_hd : 0 < d) :
    T.card*d ≤ S.card + d := by
  by_cases he : T.Nonempty
  · let f := fun x : ℤ => Ioc (x-d) x
    have sep (x y : ℤ) (hx : x ∈ T) (hy : y ∈ T) (hlt : x < y) : x ≤ y-d := by
      have := Int.le_of_dvd (sub_pos.mpr hlt) (ht hx hy)
      omega
    have hw : (T.erase (lo T)).card*d ≤ S.card := by
      apply count_pack f
      · intro x hx z hz
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
        obtain ⟨hn,hx⟩ := mem_erase.mp hx
        have hp := sep _ _ (lo_mem he) hx (lt_of_le_of_ne (lo_le hx) hn.symm)
        exact hs (hb (lo_mem he)) (hb hx) (hp.trans h₁.le) h₂
      · intro x hx y hy z hz hz'
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
        obtain ⟨h₃,h₄⟩ := mem_Ioc.mp hz'
        obtain ⟨_,hx⟩ := mem_erase.mp hx
        obtain ⟨_,hy⟩ := mem_erase.mp hy
        rcases lt_trichotomy x y with h|h|h
        · exact ((h₂.trans (sep _ _ hx hy h)).not_gt h₃).elim
        · exact h
        exact ((h₄.trans (sep _ _ hy hx h)).not_gt h₁).elim
      · intro x _
        rw [show f x = Ioc (x-d) x from rfl, Int.card_Ioc]
        omega
    rw [← card_erase_add_one (lo_mem he),add_mul,one_mul]
    exact Nat.add_le_add_right hw d
  simp [not_nonempty_iff_eq_empty.mp he]

end Holes

end
end Conjectures.Erdos272
