module

public import LeanNext.SevenBridgeColumns

/-!
Proposition lg:seven, Section lg:one. On a fixed core step, pay for a
single residue per label, at most four times. Deleting the other residues
costs at most six rows. A single exceptional label may cost more than four.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset CloseRows ShortBound Holes WorstPoint
open scoped Classical BigOperators
noncomputable section

variable {n k d b j : ℕ} {G F A : Family} {Z B : Block} {x y a c : ℤ}

private theorem column_only (hx : ¬ Several G d x) :
    ∃ r : ℤ, (fans G x).card ≤ (fans (column G d r) x).card := by
  unfold Several at hx
  push Not at hx
  obtain ⟨r,hr⟩ := hx
  refine ⟨r,card_le_card ?_⟩
  intro S hs
  obtain ⟨sg,sx⟩ := mem_filter.mp hs
  have hr' : res d S = r := hr S hs
  have eq : res d S = r % (d : ℤ) := by
    rw [← hr']
    simp only [res,Int.emod_emod]
  have ht : (d : ℤ) ∣ lo (core S)-r :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  exact mem_filter.mpr ⟨mem_column.mpr ⟨sg,ht⟩,sx⟩

private theorem dominant (h : Batch n k 1 d Z G)
    (hx : Several G d x) (hy : Several G d y) (hne : x ≠ y) :
    ∃ r : ℤ, (fans G x).card ≤ (fans (column G d r) x).card + 2 := by
  obtain ⟨r,_,_,hr⟩ := colors h hne hx hy
  refine ⟨r,le_trans ?_ (Nat.add_le_add_left (Hit.pair_fan h y x) _)⟩
  apply count_union
  intro S hs
  rcases hr S hs with hr' | yes
  · obtain ⟨sg,sx⟩ := mem_filter.mp hs
    have eq : res d S = r % (d : ℤ) := by
      rw [← hr']
      simp only [res,Int.emod_emod]
    have ht : (d : ℤ) ∣ lo (core S)-r :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
    exact .inl (mem_filter.mpr ⟨mem_column.mpr ⟨sg,ht⟩,sx⟩)
  exact .inr (mem_filter.mpr ⟨hs,yes⟩)

private theorem sum_flags (Z V : Block) :
    (∑ x ∈ Z, if x ∈ V then 1 else (0 : ℕ)) ≤ V.card := by
  rw [sum_boole,Nat.cast_id]
  exact card_le_card fun _ hx => (mem_filter.mp hx).2

theorem priced (h : Batch n k 1 d Z G)
    (cap : ∀ x, (fans G x).card ≤ 2*b)
    (cost : ℤ → ℕ)
    (ok : ∀ x ∈ Z, ∀ r : ℤ, min 4 (fans (column G d r) x).card ≤ cost x) :
    G.card ≤ (∑ x ∈ Z, cost x) + 6 + 2*(b-2) := by
  let V := Z.filter (Several G d)
  let H := Z.filter fun x => 5 ≤ (fans G x).card
  let p := if V.card ≤ 1 then 4 else 2
  have hv : V.card ≤ 3 := several_card h fun _ hx => (mem_filter.mp hx).2
  have hv' : p*V.card ≤ 6 := by
    unfold p
    split <;> omega
  have hh : H.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
    SmallHeight.heavy_unique h (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hh' : 2*(b-2)*H.card ≤ 2*(b-2) :=
    (Nat.mul_le_mul_left _ hh).trans_eq (Nat.mul_one _)
  have raw (x : ℤ) (hx : x ∈ Z) : min 4 (fans G x).card ≤
      cost x + p*(if x ∈ V then 1 else 0) := by
    by_cases xm : x ∈ V
    · rw [ite_eq_left xm,mul_one]
      by_cases sm : V.card ≤ 1
      · rw [show p = 4 from ite_eq_left sm]
        omega
      obtain ⟨y,hy,ne⟩ : ∃ y ∈ V, x ≠ y := by
        by_contra! no
        exact sm (card_le_one.mpr fun i hi j hj => (no i hi).symm.trans (no j hj))
      obtain ⟨r,hr⟩ := dominant h (mem_filter.mp xm).2 (mem_filter.mp hy).2 ne
      have := ok x hx r
      rw [show p = 2 from ite_eq_right sm]
      omega
    have no : ¬ Several G d x := fun yes => xm (mem_filter.mpr ⟨hx,yes⟩)
    obtain ⟨r,hr⟩ := column_only no
    have := ok x hx r
    omega
  have more (x : ℤ) (hx : x ∈ Z) : (fans G x).card ≤
      cost x + p*(if x ∈ V then 1 else 0) + 2*(b-2)*(if x ∈ H then 1 else 0) := by
    have := raw x hx
    by_cases hm : x ∈ H
    · rw [ite_eq_left hm,mul_one]
      have := cap x
      omega
    have : ¬ 5 ≤ (fans G x).card := fun yes => hm (mem_filter.mpr ⟨hx,yes⟩)
    omega
  have sum := sum_le_sum more
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at sum
  have p1 := (Nat.mul_le_mul_left p (sum_flags Z V)).trans hv'
  have p2 := (Nat.mul_le_mul_left (2*(b-2)) (sum_flags Z H)).trans hh'
  apply le_trans _ (sum.trans (Nat.add_le_add (Nat.add_le_add_left p1 _) p2))
  apply count_cover (fans G)
  intro S hs
  obtain ⟨x,hx⟩ := card_pos.mp (h.positive hs)
  exact ⟨x,h.labels hs hx,mem_filter.mpr ⟨hs,hx⟩⟩

def limit (n k j : ℕ) := n/((j+1)*(k-3)-1)

def marks (n k d j : ℕ) (A : Family) : Block :=
  if d ≤ limit n k j then Holes.allowed n A ((k-5+j*(k-3))*d) else ∅

private theorem repeat_mark (l : Data n k A F a) (h : Batch n k 1 d Z G)
    (sub : G ⊆ F) (lo : 6 ≤ k) (r : ℤ)
    (ht : j < (fans (column G d r) x).card) : x ∈ marks n k d j A := by
  have width := (Nat.mul_le_mul_right d
    (Nat.mul_le_mul_right (length k 1) ht)).trans (h.column_fan r x)
  have base : length k 1 = k-3 := by unfold length; omega
  change (j+1)*length k 1*d ≤ n+d at width
  rw [base] at width
  have good : d ≤ limit n k j := by
    have hp : 0 < (j+1)*(k-3)-1 := by
      have := Nat.mul_le_mul_right (k-3) (show 1 ≤ j+1 by omega)
      omega
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm,Nat.sub_mul,one_mul]
    omega
  rw [marks,ite_eq_left good]
  have he : Spur.extent k 1 j = k-5+j*(k-3) := by
    unfold Spur.extent
    rw [show k-2*1-3 = k-5 by omega,show k-2*1-1 = k-3 by omega]
  rw [← he]
  exact Spur.repeated (by decide : 0 < 1) l h sub ht

theorem step_cost (l : Data n k A F a) (lo : 6 ≤ k) (hd : 0 < d)
    (cap : ∀ x, (fans (atStep F 1 d) x).card ≤ 2*b) :
    (atStep F 1 d).card ≤ (Holes.allowed n A ((k-5)*d)).card +
      (marks n k d 1 A).card + (marks n k d 2 A).card + (marks n k d 3 A).card +
      6 + 2*(b-2) := by
  let Z := Holes.allowed n A ((k-5)*d)
  let cost := fun x : ℤ => 1 + (if x ∈ marks n k d 1 A then 1 else 0) +
    (if x ∈ marks n k d 2 A then 1 else 0) + (if x ∈ marks n k d 3 A then 1 else (0 : ℕ))
  have h : Batch n k 1 d Z (atStep F 1 d) := by
    have ht := l.make (by omega : 3*1+2 ≤ k) hd
    rwa [show k-2*1-3 = k-5 by omega] at ht
  have sub : atStep F 1 d ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have bill (x : ℤ) (_ : x ∈ Z) (r : ℤ) :
      min 4 (fans (column (atStep F 1 d) d r) x).card ≤ cost x := by
    have b1 := repeat_mark (x:=x) (j:=1) l h sub lo r
    have b2 := repeat_mark (x:=x) (j:=2) l h sub lo r
    have b3 := repeat_mark (x:=x) (j:=3) l h sub lo r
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
  have := sum_flags Z (marks n k d 1 A)
  have := sum_flags Z (marks n k d 2 A)
  have := sum_flags Z (marks n k d 3 A)
  change _ ≤ Z.card + _ + _ + _ + _ + _
  omega

end
end Conjectures.Erdos272.Middle.SevenBridge
