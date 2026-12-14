module

public import Conjectures.Erdos272.CoprimePlane

/-! A row-to-column verification of the primitive-pair counts. -/
@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical

variable {n a b i j : ℕ} {A B C : Block}

def tally (S T : Block) := (sift (S ×ˢ T)).card
def seg (a b : ℕ) : Block := Ioc (a:ℤ) b
def pref (a b : ℕ) := tally (seg 0 a) (seg 0 b)

theorem tally_swap (S T : Block) : tally S T = tally T S := by
  apply card_bij' (fun p _ => Prod.swap p) (fun p _ => Prod.swap p)
  · intro p hp
    simp only [mem_sift,mem_product,Prod.fst_swap,Prod.snd_swap] at *
    exact ⟨hp.1.symm,(Int.gcd_comm ..).trans hp.2⟩
  · intro p hp
    simp only [mem_sift,mem_product,Prod.fst_swap,Prod.snd_swap] at *
    exact ⟨hp.1.symm,(Int.gcd_comm ..).trans hp.2⟩
  · simp
  · simp

theorem split_left (hd : Disjoint A B) (C : Block) :
    tally (A ∪ B) C = tally A C + tally B C := by
  have h : sift ((A ∪ B) ×ˢ C) = sift (A ×ˢ C) ∪ sift (B ×ˢ C) := by
    ext p
    simp only [mem_sift,mem_product,mem_union]
    tauto
  have h1 : Disjoint (sift (A ×ˢ C)) (sift (B ×ˢ C)) := by
    refine disjoint_left.mpr (fun p hp hq => ?_)
    exact disjoint_left.mp hd (mem_product.mp (mem_sift.mp hp).1).1
      (mem_product.mp (mem_sift.mp hq).1).1
  unfold tally
  rw [h,card_union_of_disjoint h1]

theorem split_right (hd : Disjoint B C) (A : Block) :
    tally A (B ∪ C) = tally A B + tally A C := by
  rw [tally_swap,split_left hd,tally_swap B,tally_swap C]

theorem seg_split (hab : a ≤ b) (hbc : b ≤ i) :
    seg a i = seg a b ∪ seg b i ∧ Disjoint (seg a b) (seg b i) := by
  unfold seg
  constructor
  · ext x
    simp only [mem_union,mem_Ioc]
    omega
  · rw [disjoint_left]
    intro x hx hy
    simp only [mem_Ioc] at *
    omega

theorem step (i j : ℕ) :
    pref (i+1) (j+1) + pref i j = pref i (j+1) + pref (i+1) j +
      (if Nat.gcd (i+1) (j+1) == 1 then 1 else 0) := by
  have h1 := seg_split (Nat.zero_le i) (Nat.le_succ i)
  have h2 := seg_split (Nat.zero_le j) (Nat.le_succ j)
  have h3 : tally (seg i (i+1)) (seg j (j+1)) =
      (if Nat.gcd (i+1) (j+1) == 1 then 1 else 0) := by
    have hv (i : ℕ) : seg i (i+1) = {(↑(i+1:ℕ):ℤ)} := by
      ext x
      simp only [seg,mem_Ioc,mem_singleton]
      omega
    rw [hv,hv,tally,sift]
    have sing (a b : ℤ) : ({a} : Block) ×ˢ ({b} : Block) = {(a,b)} := by
      ext p
      simp [Prod.ext_iff]
    rw [sing,filter_singleton]
    simp only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast,beq_iff_eq]
    by_cases hp : Nat.gcd (i+1) (j+1) = 1 <;> simp [hp]
  unfold pref
  rw [h1.1,h2.1,split_left h1.2,split_left h1.2,split_right h2.2 (seg i (i+1)),h3]
  simp only [Nat.succ_eq_add_one]
  omega

theorem block_lines (hb : block a b = true) (hl : a ≤ i) (hu : i < a+b) :
    line i (i+1) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [block,Bool.and_eq_true] at hb
    by_cases he : i = a+b
    · exact he.symm ▸ hb.1
    exact ih hb.2 (by omega)

theorem line_ok (hl : line i a = true) (hj : j < a) : ok i j = true := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [line,Bool.and_eq_true] at hl
    by_cases he : j = a
    · exact he.symm ▸ hl.1
    exact ih hl.2 (by omega)

theorem zero_col (hl : line i a = true) :
    atCell (i+1) 0 = 0 ∧ correction (i+1) ≤ 60000 := by
  induction a with
  | zero => simpa only [line,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using hl
  | succ a ih =>
    rw [line,Bool.and_eq_true] at hl
    exact ih hl.2

theorem swap (i j : ℕ) : atCell i j = atCell j i := by
  rw [atCell,atCell,max_comm,min_comm]

def Checked (n : ℕ) : Prop := ∀ i < n, line i (i+1) = true

theorem verified (hc : Checked n) (hi : i ≤ n) (hj : j ≤ n) : atCell i j = pref i j := by
  have aux (u : ℕ) (x y : ℕ) (hu : x+y ≤ u) (hx : x ≤ n) (hy : y ≤ n) :
      atCell x y = pref x y := by
    induction u generalizing x y with
    | zero =>
      have h1 : x=0 := by omega
      have h2 : y=0 := by omega
      rw [h1,h2,show atCell 0 0 = 0 by decide +kernel]
      simp [pref,tally,seg,sift]
    | succ u ih =>
      cases x with
      | zero =>
        cases y with
        | zero => exact ih 0 0 (by omega) (by omega) (by omega)
        | succ y =>
          rw [swap,(zero_col (hc y hy)).1]
          simp [pref,tally,seg,sift]
      | succ x =>
        cases y with
        | zero =>
          rw [(zero_col (hc x hx)).1]
          simp [pref,tally,seg,sift]
        | succ y =>
          have aux' (p q : ℕ) (hp : p < n) (hq : q ≤ p) :
              atCell (p+1) (q+1)+atCell p q = atCell p (q+1)+atCell (p+1) q+
                (if Nat.gcd (p+1) (q+1) == 1 then 1 else 0) := by
            have h := line_ok (hc p hp) (j:=q) (by omega)
            simp only [ok,Bool.and_eq_true,beq_iff_eq] at h
            simpa only [beq_iff_eq] using h.1
          have h : atCell (x+1) (y+1)+atCell x y = atCell x (y+1)+atCell (x+1) y+
                (if Nat.gcd (x+1) (y+1) == 1 then 1 else 0) := by
            rcases le_total y x with he|he
            · exact aux' x y hx he
            have h := aux' y x hy he
            rwa [swap (y+1),swap y x,swap y (x+1),swap (y+1) x,Nat.gcd_comm,add_comm (atCell (x+1) y)] at h
          rw [ih x y (by omega) (by omega) (by omega),
            ih x (y+1) (by omega) (by omega) (by omega),ih (x+1) y (by omega) (by omega) (by omega)] at h
          exact Nat.add_right_cancel (h.trans (step x y).symm)
  exact aux (i+j) i j le_rfl hi hj

end
end Conjectures.Erdos272.ReserveGrid.Plane

