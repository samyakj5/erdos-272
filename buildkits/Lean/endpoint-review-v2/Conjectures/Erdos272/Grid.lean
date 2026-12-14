module

public import Conjectures.Erdos272.Rectangle

/-! From a filled rectangle to any subfamily. A deficit requires both a wide interval and the left triple. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


variable {l r : ℕ} {p q : Pair} {U : Pool}

def box (l r : ℕ) : Pool := Icc (-(l:ℤ)) 0 ×ˢ Icc 0 (r:ℤ)

structure Grid (U : Pool) (l r : ℕ) : Prop where
  cells : U ⊆ box l r
  long : ∀ p ∈ U, p.1 + 2 ≤ p.2
  left : ∃ p ∈ U, p.1 = -(l:ℤ)
  right : ∃ p ∈ U, p.2 = (r:ℤ)

def bills (U : Pool) (l r : ℕ) : Pool := (prim l r).filter fun q =>
  ∃ p ∈ U, p.1 ≤ q.1 ∧ q.2 ≤ p.2

def Wide (p : Pair) : Prop := p.1 ≤ -2 ∧ 2 ≤ p.2

def Deficit (U : Pool) : Prop := (∃ p ∈ U, Wide p) ∧ (-2,0) ∈ U

@[simp] theorem mem_box : p ∈ box l r ↔
    (-(l:ℤ) ≤ p.1 ∧ p.1 ≤ 0) ∧ (0 ≤ p.2 ∧ p.2 ≤ (r:ℤ)) := by
  simp [box]

theorem card_box (l r : ℕ) : (box l r).card = l*r+(l+r)+1 := by
  rw [box,card_product,Int.card_Icc,Int.card_Icc]
  have ha : ((0:ℤ)+1- -↑l).toNat = l+1 := by omega
  have hb : ((r:ℤ)+1-0).toNat = r+1 := by omega
  rw [ha,hb]
  ring

theorem Grid.charge (h : Grid U l r) (hp : p ∈ U)
    (h1 : p.1 ≤ q.1) (h2 : q.2 ≤ p.2) (hq : q.1 < q.2)
    (hx : q.1 ≠ 0) (hy : q.2 ≠ 0) (hc : Int.gcd q.1 q.2 = 1) :
    q ∈ bills U l r := by
  have := mem_box.mp (h.cells hp)
  apply mem_filter.mpr
  exact ⟨mem_prim.mpr ⟨mem_marks.mpr (by omega),mem_marks.mpr (by omega),hq,hc⟩,p,hp,h1,h2⟩

theorem Grid.absent (h : Grid U l r) (hq : q ∈ prim l r \ bills U l r) :
    q ∈ box l r ∧ q ∉ U ∧ q.1 < 0 ∧ 0 < q.2 := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hq
  obtain ⟨hx,hy,hle,hg⟩ := mem_prim.mp hm
  rw [mem_marks] at hx hy
  have hu : q ∉ U := fun hk => hn (mem_filter.mpr ⟨hm,q,hk,le_rfl,le_rfl⟩)
  have hx' : q.1 < 0 := by
    by_contra! hh
    obtain ⟨p,hp,hpr⟩ := h.right
    have := mem_box.mp (h.cells hp)
    exact hn (mem_filter.mpr ⟨hm,p,hp,by omega⟩)
  have hy' : 0 < q.2 := by
    by_contra! hh
    obtain ⟨p,hp,hpl⟩ := h.left
    have := mem_box.mp (h.cells hp)
    exact hn (mem_filter.mpr ⟨hm,p,hp,by omega⟩)
  exact ⟨mem_box.mpr (by omega),hu,hx',hy'⟩

theorem Grid.refill (h : Grid U l r) :
    U.card + (prim l r).card ≤ (box l r).card + (bills U l r).card := by
  have hs : prim l r \ bills U l r ⊆ box l r \ U := fun _ he =>
    mem_sdiff.mpr ⟨(h.absent he).1,(h.absent he).2.1⟩
  have h1 := card_le_card hs
  have h2 := card_sdiff_add_card_eq_card h.cells
  have h3 := card_sdiff_add_card_eq_card (show bills U l r ⊆ prim l r from filter_subset ..)
  omega

theorem Grid.slack (h : Grid U l r) :
    27*U.card ≤ 25*(bills U l r).card + 27*(l+r+1) + 25 := by
  have hx := h.refill
  rw [card_box] at hx
  have hp := product_bound l r
  have hk := prim_density l r
  rw [sq] at hk
  have hc := card_le_card h.cells
  rw [card_box] at hc
  omega

def shortBill (p : Pair) : Pair :=
  if p.2 = 0 then (p.1,-1) else if p.1 = 0 then (1,p.2) else p

theorem Grid.narrow (h : Grid U l r) (hn : ¬ ∃ p ∈ U, Wide p) :
    U.card ≤ (bills U l r).card := by
  apply count_inj shortBill
  · intro p hp
    have h0 := mem_box.mp (h.cells hp)
    have h1 := h.long p hp
    have h2 : ¬ Wide p := fun he => hn ⟨_,hp,he⟩
    unfold Wide at h2
    unfold shortBill
    split
    · apply h.charge hp <;> dsimp
      all_goals first | omega | simp [Int.gcd_eq_natAbs_gcd_natAbs]
    split
    · apply h.charge hp <;> dsimp
      all_goals first | omega | simp
    apply h.charge hp
    all_goals try omega
    rcases (show p.1 = -1 ∨ p.2 = 1 by omega) with he|he <;>
      simp [he,Int.gcd_eq_natAbs_gcd_natAbs]
  · intro p hp q hq he
    have := mem_box.mp (h.cells hp)
    have := mem_box.mp (h.cells hq)
    unfold shortBill at he
    apply Prod.ext <;> split_ifs at he <;> have he1 := congrArg Prod.fst he <;>
      have he2 := congrArg Prod.snd he <;> (try dsimp only at he1 he2) <;> omega


private theorem Grid.wide_fill (h : Grid U l r) (hw : ∃ p ∈ U, Wide p) :
    U.card ≤ (bills U l r).card+1 ∧
      ((-2,0) ∉ U → U.card ≤ (bills U l r).card) := by
  obtain ⟨p,hp,hp'⟩ := hw
  have := mem_box.mp (h.cells hp)
  unfold Wide at hp'
  have hl : 2 ≤ l := by omega
  have hr : 2 ≤ r := by omega
  let V := prim l r \ bills U l r
  let W : Pool := insert (0,0) (insert (-1,0) (insert (0,1) V))
  have sV : V ⊆ box l r \ U := fun _ he => mem_sdiff.mpr ⟨(h.absent he).1,(h.absent he).2.1⟩
  have hV (q : Pair) (hq : q ∈ V) : q.1 < 0 ∧ 0 < q.2 := (h.absent hq).2.2
  have hW : W.card = V.card + 3 := by
    have h0 : (0,1) ∉ V := fun e => absurd (hV _ e).1 (by decide)
    have h1 : (-1,0) ∉ V := fun e => absurd (hV _ e).2 (by decide)
    have h2 : (0,0) ∉ V := fun e => absurd (hV _ e).1 (by decide)
    simp [W,h0,h1,h2, -card_union_of_disjoint]
  have hb (q : Pair) (h1 : -(l:ℤ) ≤ q.1 ∧ q.1 ≤ 0) (h2 : 0 ≤ q.2 ∧ q.2 ≤ r)
      (h3 : q.2 < q.1+2) : q ∈ box l r \ U :=
    mem_sdiff.mpr ⟨mem_box.mpr ⟨h1,h2⟩,fun hh => h3.not_ge (h.long q hh)⟩
  have sW : W ⊆ box l r \ U := by
    refine insert_subset (hb _ ?_ ?_ ?_) (insert_subset (hb _ ?_ ?_ ?_)
      (insert_subset (hb _ ?_ ?_ ?_) sV)) <;> dsimp <;> omega
  have h0 : V.card + (bills U l r).card = (prim l r).card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have h1 := card_sdiff_add_card_eq_card h.cells
  rw [card_box] at h1
  have h2 := rectangle_bound hl hr
  constructor
  · have := card_le_card sW
    omega
  · intro hn
    have he : (-2,0) ∉ V := fun e => absurd (hV _ e).2 (by decide)
    have he' : (-2,0) ∉ W := by simp [W,he]
    have h4 : (-2,0) ∈ box l r \ U :=
      mem_sdiff.mpr ⟨mem_box.mpr (by dsimp; omega),hn⟩
    have h5 := card_le_card (insert_subset h4 sW)
    rw [card_insert_of_notMem he'] at h5
    omega

theorem Grid.pay (h : Grid U l r) :
    U.card ≤ (bills U l r).card + 1 ∧ (¬ Deficit U → U.card ≤ (bills U l r).card) := by
  by_cases hw : ∃ p ∈ U, Wide p
  · obtain ⟨h1,h2⟩ := h.wide_fill hw
    exact ⟨h1, fun hn => h2 (fun he => hn ⟨hw,he⟩)⟩
  · have hn := h.narrow hw
    exact ⟨by omega, fun _ => hn⟩

end
end Conjectures.Erdos272
