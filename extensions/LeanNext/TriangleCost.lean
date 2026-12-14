module

public import Conjectures.Erdos272.RayErrorsRegular
public import Conjectures.Erdos272.PairRayFixed

/-! Triangle case of Proposition prop:pairs-pre in pairs.tex.
The regular count is eq:pairs-regular. We prove its comparison with
B(n) by the exact finite sum through n = 128 and an analytic bound
after that. The analytic argument also removes the upper endpoint. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TriangleCost
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {x y z : ℤ} {n m d : ℕ} {S : Block}

/-- f(3,q+1), where q is the maximum number of gaps. -/
def cap (q : ℕ) : ℕ := (q*q + 4*q - 8)/4

theorem step_bound (hf : Good F) (hb : Inside (m+1) F) (hd : 0 < d) :
    (byStep (regular F) d).card ≤ cap (m/d) := by
  by_cases he : (byStep (regular F) d).Nonempty
  · have h := (RegularEstimate.step_cap hf hb hd he).2
    rw [sq] at h
    unfold cap
    omega
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

/-- At least two vertices on each row suffice for the nonregular
part of the argument. Each fixed pair costs at most n−2 crooked
rows plus the pair itself. -/
def piece (F : Family) (x y : ℤ) : Family :=
  (F \ regular F).filter (fun S => x ∈ S ∧ y ∈ S)

theorem piece_bound (hf : Good F) (hb : Inside n F) (xy : x ≠ y) :
    (piece F x y).card ≤ n-1 := by
  by_cases ne : (piece F x y).Nonempty
  · let A := piece F x y
    let G := A.erase ({x,y} : Block)
    have sub : G ⊆ F :=
      fun _ ht => (mem_sdiff.mp (mem_filter.mp (mem_erase.mp ht).2).1).1
    have left : Star G x := fun _ ht => (mem_filter.mp (mem_erase.mp ht).2).2.1
    have right : Star G y := fun _ ht => (mem_filter.mp (mem_erase.mp ht).2).2.2
    have two : ({x,y} : Block).card = 2 := by simp [xy]
    have bad (T : Block) (ht : T ∈ G) : ¬ AP T := by
      intro ap
      have miss := (mem_sdiff.mp (mem_filter.mp (mem_erase.mp ht).2).1).2
      have sz : 3 ≤ T.card := by
        by_contra! small
        exact (mem_erase.mp ht).1 (eq_of_subset_of_card_le
          (insert_subset (left ht) (singleton_subset_iff.mpr (right ht))) (by omega)).symm
      exact miss (mem_regular.mpr ⟨sub ht,ap,sz⟩)
    have ha : A.card ≤ G.card + 1 := by
      have h : A ⊆ insert ({x,y} : Block) G := by
        intro T ht
        by_cases he : T = {x,y}
        · exact mem_insert.mpr (.inl he)
        exact mem_insert.mpr (.inr (mem_erase.mpr ⟨he,ht⟩))
      exact (card_le_card h).trans (card_insert_le ..)
    change A.card ≤ n-1
    by_cases hg : G.Nonempty
    · have := PairRay.fixed_pair (hf.sub sub) (hb.sub sub) left right xy bad hg
      omega
    obtain ⟨T,ht⟩ := ne
    obtain ⟨hT,hx,hy⟩ := mem_filter.mp ht
    have hxy : ({x,y} : Block) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
    have hn := card_le_card (hxy.trans (hb (mem_sdiff.mp hT).1))
    rw [two,card_board] at hn
    rw [not_nonempty_iff_eq_empty.mp hg,card_empty] at ha
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem nonregular_of_cover (hf : Good F) (hb : Inside n F)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ S ∈ F, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S)) :
    F.card ≤ (regular F).card + 3*(n-1) := by
  have sub : F \ regular F ⊆ (piece F x y ∪ piece F x z) ∪ piece F y z := by
    intro S hs
    rcases cover S (mem_sdiff.mp hs).1 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have hsum := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le (piece F x y) (piece F x z)
  have hxy := piece_bound hf hb xy
  have hxz := piece_bound hf hb xz
  have hyz := piece_bound hf hb yz
  have h := card_sdiff_add_card_eq_card (regular_sub F)
  omega

theorem hit (hf : Good F) (pair : ({x,y} : Block) ∈ F) (hs : S ∈ F) :
    x ∈ S ∨ y ∈ S := by
  obtain ⟨a,ha,ha'⟩ := hf.hits pair hs ⟨x,mem_insert_self ..⟩
  rw [mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Or.inl ha'
  exact Or.inr ha'

theorem cover_of_pairs (hf : Good F)
    (pxy : ({x,y} : Block) ∈ F) (pxz : ({x,z} : Block) ∈ F) (pyz : ({y,z} : Block) ∈ F)
    (S : Block) (hs : S ∈ F) :
    (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S) := by
  by_cases hx : x ∈ S
  · rcases hit hf pyz hs with hy | hz
    · exact Or.inl ⟨hx,hy⟩
    exact Or.inr (Or.inl ⟨hx,hz⟩)
  exact Or.inr (Or.inr ⟨(hit hf pxy hs).resolve_left hx,(hit hf pxz hs).resolve_left hx⟩)

theorem nonregular (hf : Good F) (hb : Inside n F)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pxy : ({x,y} : Block) ∈ F) (pxz : ({x,z} : Block) ∈ F) (pyz : ({y,z} : Block) ∈ F) :
    F.card ≤ (regular F).card + 3*(n-1) :=
  nonregular_of_cover hf hb xy xz yz (cover_of_pairs hf pxy pxz pyz)

/-- Evaluate the exact regular allowance by increasing step. -/
def stepSum (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => stepSum m j + cap (m/(j+1))

theorem stepSum_eq (m j : ℕ) :
    stepSum m j = ∑ d ∈ Icc 1 j, cap (m/d) := by
  induction j with
  | zero => simp [stepSum]
  | succ j ih => rw [stepSum,ih,sum_Icc_succ_top (by omega)]

theorem regular_count (hf : Good F) (hb : Inside (m+1) F) :
    (regular F).card ≤ stepSum m (m/2) := by
  rw [RegularEstimate.truncate hf hb,stepSum_eq]
  exact sum_le_sum fun _ hd => step_bound hf hb (mem_Icc.mp hd).1

theorem target (m : ℕ) : szabo (m+1) = (m+1)*m/2 + 1 + m/4 := by
  simp only [szabo,base,Nat.choose_two_right,Nat.add_sub_cancel]

def test (m : ℕ) : Bool :=
  decide (stepSum m (m/2) + 3*m ≤ (m+1)*m/2 + 1 + m/4)

def checks : ℕ → Bool
  | 0 => true
  | j+1 => checks j && test (51+j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Exactly m = n−1 from 51 through 127 inclusive. -/
theorem checked : checks 77 = true := by decide +kernel

theorem checked_at {i j : ℕ} (pass : checks j = true) (index : i < j) :
    test (51+i) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [checks,Bool.and_eq_true] at pass
    by_cases e : i = j
    · subst i
      exact pass.2
    exact ih pass.1 (by omega)

theorem initial (hf : Good F) (hb : Inside (m+1) F) (lo : 51 ≤ m) (hi : m < 128) :
    (regular F).card + 3*m ≤ szabo (m+1) := by
  have h := checked_at (i := m-51) checked (by omega)
  rw [show 51+(m-51)=m by omega,test] at h
  rw [target]
  exact (Nat.add_le_add_right (regular_count hf hb) _).trans (of_decide_eq_true h)

/-- Keep the square savings at steps one and two. Elsewhere use
the 3/8 bound. -/
theorem sharpen (hf : Good F) (hb : Inside (m+1) F) (hm : 128 ≤ m) (hd : 0 < d) :
    8*(byStep (regular F) d).card + (if d = 1 then m^2 + 16 else 0) +
        (if d = 2 then (m/2)^2 + 16 else 0) ≤
      3*(m/d)^2 + (if d = 1 then 8*m else 0) + (if d = 2 then 8*(m/2) else 0) := by
  have h := step_bound hf hb hd
  unfold cap at h
  by_cases e : d = 1
  · subst d
    simp only [Nat.div_one] at h
    simp only [Nat.div_one,ite_true,ite_eq_right (by decide : (1:ℕ) ≠ 2),sq]
    omega
  by_cases t : d = 2
  · subst d
    simp only [ite_eq_right e,ite_true,sq]
    omega
  simp only [ite_eq_right e,ite_eq_right t,add_zero]
  exact RegularEstimate.loose_cap hf hb hd

theorem tail (hf : Good F) (hb : Inside (m+1) F) (hm : 128 ≤ m) :
    (regular F).card + 3*m ≤ szabo (m+1) := by
  have h1 : 1 ∈ Icc 1 (m/2) := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h2 : 2 ∈ Icc 1 (m/2) := mem_Icc.mpr ⟨by decide,by omega⟩
  have hs := sum_le_sum (s := Icc 1 (m/2))
    (fun _ hd => sharpen hf hb hm (mem_Icc.mp hd).1)
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left h1,ite_eq_left h2] at hs
  rw [← RegularEstimate.truncate hf hb] at hs
  have sub : (∑ d ∈ Icc 1 (m/2), (m/d)^2) ≤ ∑ d ∈ Icc 1 m, (m/d)^2 :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by omega))
      (fun _ _ _ => Nat.zero_le _)
  have lim := (Nat.mul_le_mul_left 3 sub).trans (floor_square m)
  have gain : 64*(m/2) ≤ (m/2)^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [target,Nat.add_mul,one_mul]
  simp only [sq] at hs lim gain
  omega

theorem regular_budget (hf : Good F) (hb : Inside n F) (lo : 52 ≤ n) :
    (regular F).card + 3*(n-1) ≤ szabo n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one]
    by_cases hm : m < 128
    · exact initial hf hb (by omega) hm
    exact tail hf hb (by omega)

theorem bound_of_cover (hf : Good F) (hb : Inside n F) (lo : 52 ≤ n)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ S ∈ F, (x ∈ S ∧ y ∈ S) ∨ (x ∈ S ∧ z ∈ S) ∨ (y ∈ S ∧ z ∈ S)) :
    F.card ≤ szabo n :=
  (nonregular_of_cover hf hb xy xz yz cover).trans (regular_budget hf hb lo)

/-- Triangle branch of Proposition prop:pairs-pre. -/
theorem bound (hf : Good F) (hb : Inside n F) (lo : 52 ≤ n) (_hi : n ≤ 299)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pxy : ({x,y} : Block) ∈ F) (pxz : ({x,z} : Block) ∈ F) (pyz : ({y,z} : Block) ∈ F) :
    F.card ≤ szabo n :=
  bound_of_cover hf hb lo xy xz yz (cover_of_pairs hf pxy pxz pyz)

end
end Conjectures.Erdos272.Middle.TriangleCost
