module

public import Conjectures.Erdos272.BasinHead

/-! At most one cropped interval is shortened in each column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem head_unique (h : Batch n k s d Z G) (hs : S ∈ G) (ht : T ∈ G)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hg : (d:ℤ) ∣ lo (core T)-lo (core S))
    (he : nearHead d s z S) (he' : nearHead d s z T) : S = T := by
  unfold nearHead at *
  rcases le_total (lo (core S)) (lo (core T)) with hst|hts
  · exact starts h hs ht hz hz' hg hst (by rw [add_mul,one_mul]; omega)
  exact (starts h ht hs hz' hz (by simpa using dvd_neg.mpr hg) hts
    (by rw [add_mul,one_mul]; omega)).symm

def pen (s d : ℕ) := if refines s d then s else 0

theorem higher (h : Batch n k s d Z G) (hV : ∀ S ∈ F, core S ⊆ V) (hf : F ⊆ G)
    (hg : SameGrid V d) (hn : (fans F z).Nonempty) :
    (fans F z).card * (k-s-1) + 1 ≤ V.card + pen s d := by
  let W := fans F z
  obtain ⟨S,hS,hmin⟩ := exists_min_image W (fun T => lo (core T)) hn
  have hb (T) (ht : T ∈ W) := hf (mem_filter.mp ht).1
  have hm (T) (ht : T ∈ W) : k-s ≤ (core T).card := by
    have := h.size (hb T ht)
    have hh : (fringe T).card ≤ s := h.count (hb T ht)
    have := core_card T
    omega
  have hu := hV S (mem_filter.mp hS).1
  have he : ∑ T ∈ W.erase S, (fine d s z T).card ≤ (V \ core S).card := by
    apply count_disjoint (fine d s z)
    · intro T ht x hx
      obtain ⟨hneq,hT⟩ := mem_erase.mp ht
      refine mem_sdiff.mpr ⟨hV T (mem_filter.mp hT).1 (fine_sub d s z T hx),fun hxs => hneq ?_⟩
      exact (preserve h (hb S hS) (hb T hT) (mem_filter.mp hS).2
        (mem_filter.mp hT).2 (hmin T hT) hxs hx).symm
    intro T ht U hu y hy hy'
    have hT := (mem_erase.mp ht).2
    have hU := (mem_erase.mp hu).2
    rcases le_total (lo (core T)) (lo (core U)) with e|e
    · exact preserve h (hb T hT) (hb U hU) (mem_filter.mp hT).2 (mem_filter.mp hU).2 e
        (fine_sub d s z T hy) hy'
    exact (preserve h (hb U hU) (hb T hT) (mem_filter.mp hU).2 (mem_filter.mp hT).2 e
      (fine_sub d s z U hy') hy).symm
  let bad := fun T => refines s d = true ∧ nearHead d s z T
  have hw : ((W.erase S).filter bad).card*s ≤ pen s d := by
    unfold pen
    split
    next hr =>
      apply le_trans _ (one_mul s).le
      apply Nat.mul_le_mul_right
      apply card_le_one.mpr
      intro T ht U hu
      have hT := (mem_erase.mp (mem_filter.mp ht).1).2
      have hU := (mem_erase.mp (mem_filter.mp hu).1).2
      exact head_unique h (hb T hT) (hb U hU) (mem_filter.mp hT).2 (mem_filter.mp hU).2
        (hg (hV _ (mem_filter.mp hT).1 (lo_mem (h.line (hb T hT)).ne))
          (hV _ (mem_filter.mp hU).1 (lo_mem (h.line (hb U hU)).ne)))
        (mem_filter.mp ht).2.2 (mem_filter.mp hu).2.2
    next hr => simp [bad,hr]
  have hh (T) (ht : T ∈ W.erase S) :
      k-s-1 ≤ (fine d s z T).card + if bad T then s else 0 := by
    have hT := (mem_erase.mp ht).2
    dsimp only [bad,fine]
    split
    · have := h.cropped (hb T hT)
      unfold length at this
      omega
    have := trim_size (h.line (hb T hT)) 1
    have := hm T hT
    omega
  have hv := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hv
  replace hv := hv.trans (Nat.add_le_add he hw)
  have hw' := card_sdiff_add_card_eq_card hu
  have := hm S hS
  have := h.long
  change W.card * _ + _ ≤ _
  rw [← card_erase_add_one hS,add_mul,one_mul]
  omega

def fanBound (k s d M : ℕ) :=
  min ((M-s*d)/(d*length k s)) ((M+pen s d*d)/(d*(k-s-1)))

theorem fan_rate (h : Batch n k s d Z G) (hi : i*n ≤ M*d) (hp : 0 < i) (x z : ℤ)
    (he : i = d) : (fans (column G d x) z).card ≤ fanBound k s i M := by
  subst i
  apply le_min (h.fan_rate hi hp x z)
  by_cases hn : (fans (column G d x) z).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  have hm := higher h (V:=stripe n d x) (fun _ => h.in_stripe) (column_sub ..)
    (stripe_grid ..) hn
  have hh := Nat.mul_le_mul_right d hm
  have hw : n ≤ M := Nat.le_of_mul_le_mul_left (hi.trans_eq (mul_comm ..)) h.step_pos
  have ha : 0 < k-s-1 := by have := h.long; omega
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  nlinarith only [hh,hw,stripe_bound n h.step_pos x]

end ShortBound.Basin

end
end Conjectures.Erdos272
