module

public import Conjectures.Erdos272.Cropped

/-! A weighted count of pairs of almost-progressions, with the common fringe paid once. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

variable {Z : Block} {g : ℕ}

def charge (V W : Block) (b : ℕ) := ∑ x ∈ V, if x ∈ W then b else 0

theorem charge_hit (hx : x ∈ S) (hy : x ∈ T) (b : ℕ) : b ≤ charge S T b := by
  simpa [hy,charge] using (single_le_sum (f := fun z => if z ∈ T then b else 0)
    (fun _ _ => Nat.zero_le _) hx)

theorem charge_sum {V : Block → Block} {W : Block → ℕ}
    (hp : ∀ x ∈ S, ∑ T ∈ here G V x, W T ≤ b) :
    ∑ T ∈ G, charge S (V T) (W T) ≤ S.card*b := by
  unfold charge
  rw [sum_comm]
  simpa only [here,sum_filter,sum_const,smul_eq_mul] using sum_le_sum hp

def fromCore (S T : Block) :=
  if lo (core S) ∈ core T then f T else 0
def fromShort (d : ℕ) (S T : Block) :=
  charge (fringe S) (short d T) (f T)
def fromEnd (s d : ℕ) (S T : Block) :=
  charge (tail d S) (fringe T) s
def directed (s d : ℕ) (S T : Block) :=
  fromCore S T + fromShort d S T + fromEnd s d S T

theorem Batch.pair (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G) :
    min (f S) (f T) ≤ directed s d S T + directed s d T S + charge (fringe S) (fringe T) s := by
  obtain ⟨x,hx,hy⟩ := h.good.hits hs ht (h.ne hs)
  have hf := h.count hs
  have ht' := h.count ht
  unfold directed fromCore fromShort fromEnd
  by_cases hp : x ∈ core S
  · by_cases hq : x ∈ core T
    · rcases le_total (lo (core S)) (lo (core T)) with he|he
      · rw [ite_eq_left (h.first hs ht hp hq he)]
        omega
      rw [ite_eq_left (h.first ht hs hq hp he)]
      omega
    have hy' : x ∈ fringe T := mem_sdiff.mpr ⟨hy,hq⟩
    by_cases hr : x ∈ short d S
    · have := charge_hit hy' hr (f S)
      omega
    have := charge_hit (show x ∈ tail d S from mem_sdiff.mpr ⟨hp,hr⟩) hy' s
    omega
  have hx' : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hp⟩
  by_cases hq : x ∈ core T
  · by_cases hr : x ∈ short d T
    · have := charge_hit hx' hr (f T)
      omega
    have := charge_hit (show x ∈ tail d T from mem_sdiff.mpr ⟨hq,hr⟩) hx' s
    omega
  have := charge_hit hx' (show x ∈ fringe T from mem_sdiff.mpr ⟨hy,hq⟩) s
  omega

theorem shared_bound (V : Block) (hg : ∀ z, (fans G z).card ≤ g) (s : ℕ) :
    ∑ T ∈ G, charge V (fringe T) s ≤ V.card*(s*g) := by
  apply charge_sum (W:=fun _ => s)
  intro x _
  simpa only [sum_const,smul_eq_mul,mul_comm,here,fans] using Nat.mul_le_mul_left s (hg x)

theorem Batch.directed_bound (h : Batch n k s d Z G) (hs : S ∈ G)
    (hg : ∀ z, (fans G z).card ≤ g) :
    ∑ T ∈ G, directed s d S T ≤ 2*Z.card + f S*Z.card + (f S+1)*(s*g) := by
  unfold directed
  rw [sum_add_distrib,sum_add_distrib]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · simpa only [here,sum_filter,fromCore] using h.at_core (lo (core S))
  · exact charge_sum (V:=short d) (W:=f) (fun x _ => h.at_short x)
  exact (shared_bound (tail d S) hg s).trans (Nat.mul_le_mul_right _ (h.tail_card hs))

def penalty (s g e : ℕ) := 2*e+3*s*g
def firstCost (s g e : ℕ) := 4*e+2*s*g

theorem Batch.all_pairs (h : Batch n k s d Z G) (hg : ∀ z, (fans G z).card ≤ g) :
    ∑ S ∈ G, ∑ T ∈ G, min (f S) (f T) ≤
      firstCost s g Z.card * G.card + penalty s g Z.card * ∑ S ∈ G, f S := by
  have hp := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht => h.pair hs ht))
  apply hp.trans
  simp only [sum_add_distrib]
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => directed s d T S)]
  have hd := sum_le_sum (s:=G) (fun S hs => h.directed_bound hs hg)
  have he := sum_le_sum (s:=G) (fun S _ => shared_bound (fringe S) hg s)
  apply (Nat.add_le_add (Nat.add_le_add hd hd) he).trans
  simp only [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul]
  unfold firstCost penalty f
  exact le_of_eq (by ring)


def freq (G : Family) (i : ℕ) := (G.filter fun S => i < f S).card

private theorem card_layers (ha : b ≤ s) :
    ∑ i ∈ range s, (if i < b then 1 else 0 : ℕ) = b := by
  rw [sum_boole, Nat.cast_id]
  have he : (range s).filter (· < b) = range b := by
    ext; simp; omega
  rw [he,card_range]

theorem Batch.layers (h : Batch n k s d Z G) :
    ∑ i ∈ range s, freq G i = ∑ S ∈ G, f S := by
  have e (i : ℕ) : freq G i = ∑ S ∈ G, (if i < f S then 1 else 0 : ℕ) := by
    simp [freq]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl (fun _ hs => card_layers (h.count hs))

theorem Batch.layer_pairs (h : Batch n k s d Z G) :
    ∑ i ∈ range s, (freq G i)^2 = ∑ S ∈ G, ∑ T ∈ G, min (f S) (f T) := by
  have ee (i : ℕ) : (freq G i)^2 =
      ∑ S ∈ G, ∑ T ∈ G, (if i < min (f S) (f T) then 1 else 0 : ℕ) := by
    have e (S T : Block) :
        (if i < min (f S) (f T) then 1 else 0 : ℕ) =
          (if i < f S then 1 else 0)*(if i < f T then 1 else 0) := by
      split_ifs <;> omega
    simp_rw [e,← mul_sum,← sum_mul]
    simp [freq,sq]
  simp_rw [ee]
  rw [sum_comm]
  refine sum_congr rfl (fun S hs => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun T _ => card_layers ((min_le_left ..).trans (h.count hs)))

theorem Batch.first_layer (h : Batch n k s d Z G) : freq G 0 = G.card := by
  unfold freq
  rw [filter_true_of_mem (fun _ hs => h.positive hs)]

private theorem complete (u : ℕ → ℕ) (a b : ℕ) (hs : 0 < s)
    (hd : ∑ i ∈ range s, u i ^ 2 ≤ a * u 0 + b * ∑ i ∈ range s, u i) :
    4*(u 0)^2 ≤ 4*(a+b)*u 0 + (s-1)*b^2 := by
  have hb (i : ℕ) (_ : i ∈ (range s).erase 0) :
      4*b*u i ≤ 4*u i ^ 2 + b^2 := by
    zify
    nlinarith only [sq_nonneg (2*(u i : ℤ)-b)]
  have hi : 0 ∈ range s := mem_range.mpr hs
  have hu := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem hi,card_range] at hu
  rw [← add_sum_erase _ _ hi,← add_sum_erase (range s) u hi] at hd
  nlinarith only [hu,hd]

theorem Batch.quadratic (h : Batch n k s d Z G) (hg : ∀ z, (fans G z).card ≤ g) (hs : 0 < s) :
    4*G.card^2 ≤ 4*(6*Z.card+5*s*g)*G.card+(s-1)*(2*Z.card+3*s*g)^2 := by
  have ha := h.all_pairs hg
  rw [← h.layers,← h.layer_pairs,← h.first_layer] at ha
  have hh := complete _ _ _ hs ha
  rw [h.first_layer] at hh
  rw [show firstCost s g Z.card+penalty s g Z.card = 6*Z.card+5*s*g by
    unfold firstCost penalty; ring] at hh
  exact hh

end CloseRows

end
end Conjectures.Erdos272
