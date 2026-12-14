module

public import Conjectures.Erdos272.LiteSteps

/-! Charge close starts once and assess each end at its actual fringe size. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace CloseRows

variable {Z : Block} {g : ℕ}

def probe (s d : ℕ) (x : ℤ) := x+(2*(s:ℤ)+1)*d

theorem Batch.side_probe (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hk : 4*s+2 ≤ k) (hx : x ∈ core S) (hy : x ∈ core T)
    (hl : lo (core T) ≤ lo (core S)+(s:ℤ)*d)
    (hr : lo (core S) ≤ lo (core T)+(s:ℤ)*d) :
    probe s d (lo (core S)) ∈ short d T := by
  have hp := h.line ht
  have hq := h.line hs
  have hf : (fringe T).card ≤ s := h.count ht
  have hlen : 3*s+2 ≤ (core T).card := by have := core_card T; have := h.size ht; omega
  have h1 := mul_le_mul_of_nonneg_right
    (show (s:ℤ) + (2*s+1) ≤ ((core T).card:ℤ)-1 by omega) (Int.natCast_nonneg d)
  have h2 := mul_le_mul_of_nonneg_right
    (show ((f T:ℤ)+1) ≤ (s:ℤ)+1 by unfold f; omega) (Int.natCast_nonneg d)
  have h3 : lo (core T)+((f T:ℤ)+1)*d ≤ probe s d (lo (core S)) := by
    unfold probe; nlinarith only [hl,h2]
  apply mem_trim.mpr
  refine ⟨hp.fills (lo_mem hp.ne) (hi_mem hp.ne) ?_ ?_ ?_,by push_cast; exact h3⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity)) h3
  · unfold probe; nlinarith only [hr,h1,hp.width]
  · have h4 := dvd_sub (hp.divides (lo_mem hp.ne) hy) (hq.divides (lo_mem hq.ne) hx)
    rw [show probe s d (lo (core S))-lo (core T) =
      ((x-lo (core T))-(x-lo (core S))) + (2*(s:ℤ)+1)*d by unfold probe; ring]
    exact dvd_add h4 (dvd_mul_left ..)

theorem Batch.wide_start (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hx : x ∈ core S) (hy : x ∈ core T)
    (hl : lo (core T)+(s:ℤ)*d < lo (core S)) :
    lo (core S) ∈ short d T := by
  have h0 : lo (core T) ≤ lo (core S) :=
    (le_add_of_nonneg_right (by positivity)).trans hl.le
  have hi := h.first ht hs hy hx h0
  obtain ⟨i,hi'⟩ := (h.line ht).divides (lo_mem (h.line ht).ne) hi
  have hu : (s:ℤ) < i := by
    by_contra! he
    nlinarith only [hl,hi',mul_le_mul_of_nonneg_left he (Int.natCast_nonneg d)]
  refine mem_trim.mpr ⟨hi,?_⟩
  push_cast
  nlinarith only [hi',mul_le_mul_of_nonneg_left
    (show (f T:ℤ)+1 ≤ i by have := h.count ht; omega) (Int.natCast_nonneg d)]

def closeCharge (s d : ℕ) (S T : Block) :=
  if probe s d (lo (core S)) ∈ short d T then f T else 0

def edgeCharge (s d : ℕ) (S T : Block) :=
  (if lo (core S) ∈ short d T then f T else 0) + fromShort d S T + fromEnd s d S T

theorem Batch.probe_pair (h : Batch n k s d Z G) (hh : 4*s+2 ≤ k)
    (hs : S ∈ G) (ht : T ∈ G) :
    min (f S) (f T) ≤ edgeCharge (f S) d S T + edgeCharge (f T) d T S +
      charge (fringe S) (fringe T) (f S) + closeCharge s d S T := by
  obtain ⟨x,hx,hy⟩ := h.good.hits hs ht (h.ne hs)
  have hf := h.count hs
  have ht' := h.count ht
  unfold edgeCharge closeCharge fromShort fromEnd
  by_cases hp : x ∈ core S
  · by_cases hq : x ∈ core T
    · by_cases he : lo (core T)+(s:ℤ)*d < lo (core S)
      · rw [ite_eq_left (h.wide_start hs ht hp hq he)]
        omega
      by_cases hf' : lo (core S)+(s:ℤ)*d < lo (core T)
      · rw [ite_eq_left (h.wide_start ht hs hq hp hf')]
        omega
      rw [ite_eq_left (h.side_probe hs ht hh hp hq (le_of_not_gt hf') (le_of_not_gt he))]
      omega
    have hy' : x ∈ fringe T := mem_sdiff.mpr ⟨hy,hq⟩
    by_cases hr : x ∈ short d S
    · have := charge_hit hy' hr (f S)
      omega
    have := charge_hit (show x ∈ tail d S from mem_sdiff.mpr ⟨hp,hr⟩) hy' (f S)
    omega
  have hx' : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hp⟩
  by_cases hq : x ∈ core T
  · by_cases hr : x ∈ short d T
    · have := charge_hit hx' hr (f T)
      omega
    have := charge_hit (show x ∈ tail d T from mem_sdiff.mpr ⟨hq,hr⟩) hx' (f T)
    omega
  have := charge_hit hx' (show x ∈ fringe T from mem_sdiff.mpr ⟨hy,hq⟩) (f S)
  omega


theorem Batch.probe_sum (h : Batch n k s d Z G) (S : Block) :
    ∑ T ∈ G, closeCharge s d S T ≤ Z.card := by
  simpa only [closeCharge,here,sum_filter] using h.at_short (probe s d (lo (core S)))

theorem Batch.edge_bound (h : Batch n k s d Z G) (hs : S ∈ G)
    (hg : ∀ z, (fans G z).card ≤ g) :
    ∑ T ∈ G, edgeCharge (f S) d S T ≤ Z.card + f S*Z.card + (f S+1)*(f S*g) := by
  unfold edgeCharge
  rw [sum_add_distrib,sum_add_distrib]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · simpa only [here,sum_filter] using h.at_short (lo (core S))
  · exact charge_sum (V:=short d) (W:=f) (fun x _ => h.at_short x)
  exact (shared_bound (tail d S) hg (f S)).trans (Nat.mul_le_mul_right _ (h.tail_card hs))


theorem Batch.probe_all (h : Batch n k s d Z G) (hh : 4*s+2 ≤ k)
    (hg : ∀ z, (fans G z).card ≤ g) :
    (∑ S ∈ G, ∑ T ∈ G, min (f S) (f T)) + (3*s*g)*G.card ≤
      (3*Z.card) * G.card + (2*Z.card+(3*s+5)*g) * ∑ S ∈ G, f S := by
  have hp := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht => h.probe_pair hh hs ht))
  apply (Nat.add_le_add_right hp _).trans
  simp only [sum_add_distrib]
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => edgeCharge (f T) d T S)]
  have hd := sum_le_sum (s:=G) (fun S hs => h.edge_bound hs hg)
  have he := sum_le_sum (s:=G) (fun S _ => shared_bound (fringe S) hg (f S))
  have hn := sum_le_sum (s:=G) (fun S _ => h.probe_sum S)
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hd hd) he) hn) _).trans
  have hq : (∑ _S ∈ G, 3*s*g) = 3*s*g*G.card := by rw [sum_const,smul_eq_mul,mul_comm]
  have hr : (∑ _S ∈ G, 3*Z.card) = 3*Z.card*G.card := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [← hq,← hr,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  change _ + _ + f S*(f S*g) + _ + _ ≤ _
  have hl : f S*f S+s ≤ (s+1)*f S := by
    have hz : 1 ≤ f S := h.positive hs
    nlinarith only [Nat.mul_le_mul (h.count hs) hz,Nat.mul_le_mul hz (h.count hs),
      Nat.mul_le_mul_left (f S-1) (h.count hs),Nat.sub_add_cancel hz,
      congrArg (fun x => x*f S) (Nat.sub_add_cancel hz),congrArg (fun x => x*s) (Nat.sub_add_cancel hz)]
  nlinarith only [Nat.mul_le_mul_right (3*g) hl]

private theorem probe_complete (u : ℕ → ℕ) (a b : ℕ) (hs : 0 < s)
    {c l : ℕ} (he : a+b = l+c)
    (hd : (∑ i ∈ range s, u i ^ 2) + c*u 0 ≤ a * u 0 + b * ∑ i ∈ range s, u i) :
    4*(u 0)^2 ≤ 4*l*u 0 + (s-1)*b^2 := by
  have hb (i : ℕ) (_ : i ∈ (range s).erase 0) :
      4*b*u i ≤ 4*u i ^ 2 + b^2 := by
    zify
    nlinarith only [sq_nonneg (2*(u i : ℤ)-b)]
  have hi : 0 ∈ range s := mem_range.mpr hs
  have hu := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem hi,card_range] at hu
  rw [← add_sum_erase _ _ hi,← add_sum_erase (range s) u hi] at hd
  nlinarith only [hu,hd,congrArg (fun b => b*u 0) he]

theorem Batch.probe_quadratic (h : Batch n k s d Z G) (hg : ∀ z, (fans G z).card ≤ g) (hs : 0 < s) (hk : 4*s+2 ≤ k) :
    4*G.card^2 ≤ 4*(5*Z.card+5*g)*G.card+(s-1)*(2*Z.card+(3*s+5)*g)^2 := by
  have ha := h.probe_all hk hg
  rw [← h.layers,← h.layer_pairs,← h.first_layer] at ha
  have hh := probe_complete _ _ _ hs (l:=5*Z.card+5*g) (by ring) ha
  rw [h.first_layer] at hh
  exact hh

end CloseRows

end
end Conjectures.Erdos272

