module

public import Conjectures.Erdos272.QuadraticRate

/-! For each step all the admissible rates hold simultaneously. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound

open CloseRows Holes
variable {a : ℤ} {i Q Δ L E : ℕ} {Z : Block}

theorem v_rate (h : Batch n k s d Z G) (hi : i*n ≤ Q*d) (hp : 0 < i) (x z : ℤ) :
    (fans (column G d x) z).card ≤ (Q+i)/(i*length k s) := by
  have ha : 0 < length k s := by unfold length; have := h.long; omega
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply mul_cancel h.step_pos
  nlinarith only [hi,Nat.mul_le_mul_left i (h.column_fan x z)]

theorem w_rate (h : Atlas n A a) (hi : i*n ≤ Q*d) (hp : 0 < i) (hd : 0 < d)
    (he : (Holes.allowed n A L).card*unit ≤ E*n) (x : ℤ) (hn : 0 < n) :
    (Holes.allowed n A L ∩ stripe n d x).card ≤ E*Q/(i*unit)+2 := by
  let Z := Holes.allowed n A L
  let V := Z ∩ stripe n d x
  have ht : V.card*d ≤ Z.card+2*d := h.per_grid
    ((stripe_grid n d x).sub inter_subset_right) hd inter_subset_left
  have hh : (V.card-2)*d ≤ Z.card := by
    rw [Nat.sub_mul]
    omega
  apply Nat.sub_le_iff_le_add.mp
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp unit_pos)).mpr
  apply mul_cancel hn
  change (V.card-2)*(i*unit)*n ≤ E*Q*n
  nlinarith only [Nat.mul_le_mul_left ((V.card-2)*unit) hi,
    Nat.mul_le_mul_right (unit*Q) hh,Nat.mul_le_mul_right Q he]

theorem per_step (h : Atlas n A a) (hn : 5000 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hs : 0 < s)
    (hg : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) G) :
    G.card*unit ≤ rate k s Δ Q i*n := by
  have he := labels (k:=k) (s:=s) h hn hq hi hu
  have hf := bound_first hg hs he
  unfold rate
  dsimp only
  split
  · exact hf
  next hi' =>
    have hp := Nat.pos_of_ne_zero hi'
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min hf (bound_second hg hn he (v_rate hg hi hp)
      (fun x => w_rate h hi hp hg.step_pos he x (by omega)))

def near (G : Family) (s : ℕ) := G.filter fun S => f S ≤ s

def atStep (G : Family) (s d : ℕ) :=
  (near G s).filter fun S => step (core S) = d

structure Data (n k : ℕ) (A G : Family) (a : ℤ) : Prop where
  atlas : Atlas n A a
  inside : Inside n (G ∪ A)
  good : Good (G ∪ A)
  crooked : ∀ ⦃S⦄, S ∈ G → ¬ AP S
  big : ∀ ⦃S⦄, S ∈ G → k ≤ S.card

theorem Data.fringe (h : Data n k A G a) (hk : 0 < k) (hs : S ∈ G) :
    0 < f S :=
  card_pos.mpr (fringe_ne (card_pos.mp (hk.trans_le (h.big hs))) (h.crooked hs))

theorem Data.make (h : Data n k A G a) (hk : 3*s+2 ≤ k) (hd : 0 < d) :
    Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) (atStep G s d) := by
  have sub : atStep G s d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  have hh : atStep G s d ⊆ G ∪ A := sub.trans subset_union_left
  have hl (S : Block) (hS : S ∈ atStep G s d) : Line (core S) d := by
    rw [← (mem_filter.mp hS).2]
    exact (core_longest (card_pos.mp (by have := h.big (sub hS); omega))).ap.line
  refine ⟨h.good.sub hh,h.inside.sub hh,hk,hd,fun _ hs => h.big (sub hs),fun _ => hl _,
    fun _ hs => (mem_filter.mp (mem_filter.mp hs).1).2,
    fun _ hs => h.fringe (by omega) (sub hs),?_⟩
  intro S hs z hz
  exact allowed_label h.good h.inside subset_union_right (fun _ hI => h.atlas.line hI)
    (hh hs) (h.crooked (sub hs)) (hl _ hs) hz (h.big (sub hs))
    (mem_filter.mp (mem_filter.mp hs).1).2

end ShortBound

end
end Conjectures.Erdos272
