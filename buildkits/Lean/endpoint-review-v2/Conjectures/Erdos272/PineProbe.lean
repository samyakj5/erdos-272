module

public import Conjectures.Erdos272.PineBand

/-! Charge each pair of almost-progressions using one distinguished label on each. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Pine
open Holes CloseRows
open scoped Classical
variable {n k d s g : ℕ} {x : ℤ} {G : Family} {S T Z V : Block}

def front (k s d : ℕ) (S T : Block) : ℕ :=
  if 4*s+2 ≤ k then (if lo (core S) ∈ short d T then 1 else 0)
  else (if lo (core S) ∈ core T then 1 else 0)

def glance (k s d : ℕ) (S T : Block) : ℕ :=
  if 4*s+2 ≤ k then (if probe s d (lo (core S)) ∈ short d T then 1 else 0) else 0

def arrow (k s d : ℕ) (S T : Block) :=
  front k s d S T + charge (fringe S) (short d T) 1 + charge (tail d S) (fringe T) 1

theorem intersects (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G) :
    1 ≤ arrow k s d S T + arrow k s d T S + charge (fringe S) (fringe T) 1 +
      glance k s d S T := by
  obtain ⟨x,hx,hy⟩ := h.good.hits hs ht (h.ne hs)
  unfold arrow
  by_cases hp : x ∈ core S
  · by_cases hq : x ∈ core T
    · unfold front glance
      by_cases hh : 4*s+2 ≤ k
      · simp only [hh,ite_true]
        by_cases he : lo (core T)+(s:ℤ)*d < lo (core S)
        · rw [ite_eq_left (h.wide_start hs ht hp hq he)]
          omega
        by_cases hf' : lo (core S)+(s:ℤ)*d < lo (core T)
        · rw [ite_eq_left (h.wide_start ht hs hq hp hf')]
          omega
        rw [ite_eq_left (h.side_probe hs ht hh hp hq (le_of_not_gt hf') (le_of_not_gt he))]
        omega
      simp only [hh,ite_false]
      rcases le_total (lo (core S)) (lo (core T)) with he|he
      · rw [ite_eq_left (h.first hs ht hp hq he)]
        omega
      rw [ite_eq_left (h.first ht hs hq hp he)]
      omega
    have hy' : x ∈ fringe T := mem_sdiff.mpr ⟨hy,hq⟩
    by_cases hr : x ∈ short d S
    · have := charge_hit hy' hr 1
      omega
    have := charge_hit (show x ∈ tail d S from mem_sdiff.mpr ⟨hp,hr⟩) hy' 1
    omega
  have hx' : x ∈ fringe S := mem_sdiff.mpr ⟨hx,hp⟩
  by_cases hq : x ∈ core T
  · by_cases hr : x ∈ short d T
    · have := charge_hit hx' hr 1
      omega
    have := charge_hit (show x ∈ tail d T from mem_sdiff.mpr ⟨hq,hr⟩) hx' 1
    omega
  have := charge_hit hx' (show x ∈ fringe T from mem_sdiff.mpr ⟨hy,hq⟩) 1
  omega

theorem shortCard (h : Batch n k s d Z G) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (x : ℤ) : (here G (short d) x).card ≤ V.card := by
  apply count_cert (fun S z => z ∈ fringe S)
  · exact fun S hs => hv S (mem_filter.mp hs).1
  intro S hs T ht z _ hz hz'
  exact h.exclusive (mem_filter.mp hs).1 (mem_filter.mp ht).1 hz hz'
    (mem_filter.mp hs).2 (mem_filter.mp ht).2

theorem coreCard (h : Batch n k s d Z G) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (x : ℤ) : (here G core x).card ≤ 2*V.card := by
  let y := x+((s:ℤ)+1)*d
  have hs : here G core x ⊆ here G (short d) x ∪ here G (short d) y := by
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    rcases h.split hs hx with hx'|hy
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hx'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hs,hy⟩)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (shortCard h hv _) (shortCard h hv _)))

def factor (k s : ℕ) := if 4*s+2 ≤ k then 3 else 4

theorem probe_total (h : Batch n k s d Z G) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (S : Block) :
    2*(∑ T ∈ G, front k s d S T) + (∑ T ∈ G, glance k s d S T) ≤ factor k s*V.card := by
  by_cases hh : 4*s+2 ≤ k
  · simp only [front,glance,factor,hh,ite_true,sum_boole,Nat.cast_id]
    have h₁ := shortCard h hv (lo (core S))
    have h₂ := shortCard h hv (probe s d (lo (core S)))
    unfold here at *
    omega
  simp only [front,glance,factor,hh,ite_false,sum_boole,Nat.cast_id,sum_const_zero,add_zero]
  have h₁ := coreCard h hv (lo (core S))
  unfold here at *
  omega

def units (k s : ℕ) := factor k s + 2*s

theorem counting (h : Batch n k s d Z G) (hv : ∀ S ∈ G, ∃ z ∈ V, z ∈ fringe S)
    (hg : ∀ z, (fans G z).card ≤ g) :
    G.card ≤ units k s*V.card + (3*s+2)*g := by
  have h₁ := sum_le_sum (s:=G) (fun S hs => sum_le_sum (s:=G) (fun T ht => intersects h hs ht))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₁
  rw [sum_comm (s:=G) (t:=G) (f:=fun S T => arrow k s d T S)] at h₁
  have help (S) (hs : S ∈ G) :
      2*(∑ T ∈ G, arrow k s d S T) + (∑ T ∈ G, charge (fringe S) (fringe T) 1) +
        (∑ T ∈ G, glance k s d S T) ≤ units k s*V.card + (3*s+2)*g := by
    have ha : ∑ T ∈ G, charge (fringe S) (short d T) 1 ≤ s*V.card := by
      apply le_trans _ (Nat.mul_le_mul_right V.card (h.count hs))
      apply charge_sum (V:=short d) (W:=fun _ => 1)
      intro x _
      simpa using shortCard h hv x
    have hb := (shared_bound (tail d S) hg 1).trans
      (Nat.mul_le_mul_right _ ((h.tail_card hs).trans (Nat.add_le_add_right (h.count hs) _)))
    have hc := (shared_bound (fringe S) hg 1).trans (Nat.mul_le_mul_right _ (h.count hs))
    unfold arrow units
    rw [sum_add_distrib,sum_add_distrib]
    nlinarith only [ha,hb,hc,probe_total h hv S]
  have he := sum_le_sum help
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at he
  by_cases hh : G.card = 0
  · rw [hh]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hh)
  linarith only [h₁,he]

end ShortBound.Pine
end
end Conjectures.Erdos272
