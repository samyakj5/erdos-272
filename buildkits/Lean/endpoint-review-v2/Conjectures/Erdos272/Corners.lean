module

public import Conjectures.Erdos272.Stability

/-! Coding intervals by a pair in a triangle. Two square blocks near its corners. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


def edgeCode (k : ℕ) (S : Block) : Pair := (lo S,hi S-k+1)
def triangle (n k : ℕ) := pairs (board (n-k+1))
def endsBlock (x : ℤ) (q : ℕ) : Pool := Icc (x+1) (x+q) ×ˢ Icc (x+q+1) (x+2*q)
def occupied (F : Family) (c k : ℕ) := (intervals F c).image (edgeCode k)
def margin (n : ℕ) := n/100000000

theorem interval_line (hs : S ∈ intervals F c) : Line S 1 := by
  obtain ⟨hs',he⟩ := mem_byStep.mp hs
  rw [← he]
  exact (mem_regular.mp (mem_avoidingAP.mp hs').1).2.1.line

theorem interval_sub (F : Family) (c : ℕ) : intervals F c ⊆ F :=
  (byStep_sub ..).trans ((avoids_sub ..).trans (regular_sub ..))

theorem interval_misses (hs : S ∈ intervals F c) : S ∈ avoids F c :=
  mem_avoids.mpr ⟨interval_sub _ _ hs,(mem_avoidingAP.mp (mem_byStep.mp hs).1).2⟩

theorem edge_inj (hs : S ∈ intervals F c) (ht : T ∈ intervals F c)
    (he : edgeCode k S = edgeCode k T) : S = T := by
  unfold edgeCode at he
  rw [Prod.mk.injEq] at he
  exact (interval_line hs).ext (interval_line ht) he.1 (by omega)

theorem occupied_card (F : Family) (c k : ℕ) :
    (occupied F c k).card = (intervals F c).card := by
  rw [occupied,card_image_iff.mpr]
  exact fun _ hs _ ht => edge_inj hs ht

theorem Scene.occupied_sub (h : Scene F n t c p B) :
    occupied F c (extent B) ⊆ triangle n (extent B) := by
  intro u hu
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
  have hh := (interval_line hs).bounds (h.inside (interval_sub _ _ hs))
  have he := (interval_line hs).span
  rw [Nat.cast_one,mul_one] at he
  have hk := h.shortest (mem_byStep.mp hs).1
  rw [triangle,mem_pairs,mem_board,mem_board,edgeCode]
  dsimp
  omega

theorem triangle_size (hk : k ≤ n) :
    ((triangle n k).card:ℚ) = tri n k + ((n:ℚ)-k)/2 := by
  have h := pair_rational (board (n-k+1))
  rw [card_board,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk] at h
  unfold triangle tri
  linarith only [h]

theorem endsBlock_card (x : ℤ) (q : ℕ) : (endsBlock x q).card = q^2 := by
  rw [endsBlock,card_product,Int.card_Icc,Int.card_Icc,sq]
  congr 1 <;> omega

theorem endsBlock_sub {q : ℕ} (hx : 0 ≤ x) (hy : x+2*q ≤ ((n-k+1:ℕ):ℤ)) :
    endsBlock x q ⊆ triangle n k := by
  intro u hu
  simp only [endsBlock,mem_product,mem_Icc] at hu
  rw [triangle,mem_pairs,mem_board,mem_board]
  omega

theorem Scene.regular_near (h : Scene F n t c p B) (hn : Narrow n c B) :
    ((regular F).card:ℚ) ≤ (intervals F c).card + 3000000*noise n := by
  have hc := h.rooted_cost
  have hh := h.avoid_long h.is_long
  unfold Narrow at hn
  linarith only [hc,hh,hn,h.rect_le,split_regular_AP F c,noise_nonneg n,
    sq_nonneg (gap n (extent B)),show (0:ℚ) ≤ (c:ℚ)*n by positivity]

theorem Scene.interval_le (h : Scene F n t c p B) :
    ((intervals F c).card:ℚ) ≤ tri n (extent B) + (n:ℚ) := by
  have hh := Nat.cast_le (α := ℚ) |>.mpr (card_le_card h.occupied_sub)
  rw [occupied_card,triangle_size h.width.le] at hh
  linarith only [hh,Nat.cast_nonneg (α:=ℚ) (extent B),Nat.cast_nonneg (α:=ℚ) n]

theorem Size.margin_size (h : Size n t) :
    n ≤ 200000000*margin n ∧ 100000000*margin n ≤ n := by
  have := h.huge
  unfold margin; omega

theorem Size.margin_lower (h : Size n t) :
    4000000*noise n < (margin n:ℚ)^2 := by
  have hh : (n:ℚ) ≤ 200000000*margin n := by exact_mod_cast h.margin_size.1
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  unfold noise
  linarith only [hk,sq_pos_of_pos h.ratpos]

theorem Scene.corner (h : Scene F n t c p B) (hn : Narrow n c B)
    (hx : 0 ≤ x) (hy : x+2*(margin n:ℤ) ≤ ((n-extent B+1:ℕ):ℤ)) :
    ∃ S ∈ intervals F c, edgeCode (extent B) S ∈ endsBlock x (margin n) := by
  have h1 := h.occupied_sub
  have h2 := endsBlock_sub hx hy
  by_contra! he
  have hd : Disjoint (occupied F c (extent B)) (endsBlock x (margin n)) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    exact he _ hs hv
  have ht := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hd,occupied_card,endsBlock_card] at ht
  have hk : ((intervals F c).card:ℚ) + (margin n:ℚ)^2 ≤ (triangle n (extent B)).card := by
    exact_mod_cast ht
  rw [triangle_size h.width.le] at hk
  linarith only [hk,h.regular_near hn,h.toRooted.plain h.ex,h.size.margin_lower,h.size.low_noise,
    Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) (extent B)]

end
end Conjectures.Erdos272
