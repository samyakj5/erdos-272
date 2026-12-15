module

public import LeanNext.SmallBridgeRepeat

/-! Level three and level four cost a single residue class each,
plus one possible exception. The first two levels can be filtered
by an independent condition, for example by comparing two steps. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeFans
open Finset CloseRows ShortBound Holes WorstPoint
open SevenBridge (priced)
open scoped Classical BigOperators
noncomputable section

variable {n k d b j : ℕ} {G F A : Family} {Z B V U : Block} {x y a c : ℤ}

private theorem sum_flags (Z V : Block) :
    (∑ x ∈ Z, if x ∈ V then 1 else (0 : ℕ)) ≤ V.card := by
  rw [sum_boole,Nat.cast_id]
  exact card_le_card fun _ hx => (mem_filter.mp hx).2

theorem repeat_mark (l : Data n k A F a) (h : Batch n k 1 d Z G)
    (sub : G ⊆ F) (lo : 6 ≤ k) (r : ℤ)
    (ht : j < (fans (column G d r) x).card) : x ∈ SevenBridge.marks n k d j A := by
  have width := (Nat.mul_le_mul_right d
    (Nat.mul_le_mul_right (length k 1) ht)).trans (h.column_fan r x)
  have base : length k 1 = k-3 := by unfold length; omega
  change (j+1)*length k 1*d ≤ n+d at width
  rw [base] at width
  have good : d ≤ SevenBridge.limit n k j := by
    have hp : 0 < (j+1)*(k-3)-1 := by
      have := Nat.mul_le_mul_right (k-3) (show 1 ≤ j+1 by omega)
      omega
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm,Nat.sub_mul,one_mul]
    omega
  rw [SevenBridge.marks,ite_eq_left good]
  have he : Spur.extent k 1 j = k-5+j*(k-3) := by
    unfold Spur.extent
    rw [show k-2*1-3 = k-5 by omega,show k-2*1-1 = k-3 by omega]
  rw [← he]
  exact Spur.repeated (by decide : 0 < 1) l h sub ht

theorem step_generic (l : Data n k A F a) (lo : 6 ≤ k) (hd : 0 < d)
    (cap : ∀ x, (fans (atStep F 1 d) x).card ≤ 2*b)
    (first : ∀ S ∈ atStep F 1 d, fringe S ⊆ V)
    (second : ∀ x r, 2 ≤ (fans (column (atStep F 1 d) d r) x).card → x ∈ U) :
    (atStep F 1 d).card ≤
      V.card + U.card + charge n k d 2 A + charge n k d 3 A + 6 + 2*(b-2) := by
  let G := atStep F 1 d
  let R := (SevenBridge.marks n k d 2 A).filter (triple G d)
  let T := (SevenBridge.marks n k d 3 A).filter (triple G d)
  let cost := fun x : ℤ => 1 + (if x ∈ U then 1 else 0) +
    (if x ∈ R then 1 else 0) + (if x ∈ T then 1 else (0 : ℕ))
  have h : Batch n k 1 d V G := by
    have ht := l.make (by omega : 3*1+2 ≤ k) hd
    exact ⟨ht.good,ht.inside,ht.long,ht.step_pos,ht.size,ht.line,ht.count,ht.positive,
      fun S hs => first S hs⟩
  have sub : G ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have bill (x : ℤ) (_ : x ∈ V) (r : ℤ) :
      min 4 (fans (column G d r) x).card ≤ cost x := by
    have b1 : 1 < (fans (column G d r) x).card → x ∈ U := second x r
    have b2 (h2 : 2 < (fans (column G d r) x).card) : x ∈ R :=
      mem_filter.mpr ⟨repeat_mark (j:=2) l h sub lo r h2,⟨r,h2⟩⟩
    have b3 (h3 : 3 < (fans (column G d r) x).card) : x ∈ T :=
      mem_filter.mpr ⟨repeat_mark (j:=3) l h sub lo r h3,⟨r,by omega⟩⟩
    have pay {m : ℕ} {P : Prop} [Decidable P] (j : ℕ) (h : j < m → P) :
        min (j+1) m ≤ min j m + (if P then 1 else 0) := by
      by_cases ht : j < m
      · rw [ite_eq_left (h ht)]
        omega
      omega
    have := pay 1 b1
    have := pay 2 b2
    have := pay 3 b3
    unfold cost
    omega
  have total := priced h cap cost bill
  simp only [cost,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at total
  have f := sum_flags V U
  have g := (sum_flags V R).trans (marked_bound l.atlas h 2)
  have t := (sum_flags V T).trans (marked_bound l.atlas h 3)
  change G.card ≤ _
  omega

theorem step_cost (l : Data n k A F a) (lo : 6 ≤ k) (hd : 0 < d)
    (cap : ∀ x, (fans (atStep F 1 d) x).card ≤ 2*b) :
    (atStep F 1 d).card ≤ (Holes.allowed n A ((k-5)*d)).card +
      (SevenBridge.marks n k d 1 A).card + charge n k d 2 A + charge n k d 3 A +
      6 + 2*(b-2) := by
  have h := l.make (by omega : 3*1+2 ≤ k) hd
  rw [show k-2*1-3 = k-5 by omega] at h
  have sub : atStep F 1 d ⊆ F := (filter_subset ..).trans (filter_subset ..)
  exact step_generic l lo hd cap (fun _ hs => h.labels hs)
    (fun _ r => repeat_mark (j:=1) l h sub lo r)

end
end Conjectures.Erdos272.Middle.SmallBridgeFans
