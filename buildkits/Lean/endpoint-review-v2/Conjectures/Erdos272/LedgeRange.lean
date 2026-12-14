module

public import Conjectures.Erdos272.LedgeJoint

/-! Shared contacts of a fixed fringe point are confined to a short interval. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


theorem behind (hd : Line P d) (hq : Line Q e) (hsub : Q ⊆ S)
    (hx : x ∈ P) (hx' : x ∈ Q) (hz : z ∈ S \ P) (hz' : z ∈ Q)
    (hs : (S \ P).card ≤ s) (he : e ∣ d) (hl : e < d) :
    x-(s:ℤ)*d < z := by
  by_contra! hn
  have h₁ : 0 < (d:ℤ) := by omega
  have h₂ := hq.pos
  have h₃ : (e:ℤ) ∣ d := Int.natCast_dvd_natCast.mpr he
  have hg : s ≤ ((S \ P).erase z).card := by
    rw [← card_range s]
    apply count_inj (fun i : ℕ => x-((i:ℤ)*d+e))
    · intro i hi
      have ht := mem_range.mp hi
      have hr := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ s by omega) h₁.le
      rw [add_mul,one_mul] at hr
      have hl' : 0 ≤ (i:ℤ)*d := by positivity
      refine mem_erase.mpr ⟨by omega,mem_sdiff.mpr ⟨hsub ((hq.mem_iff hx').mpr ⟨?_,?_,?_⟩),?_⟩⟩
      · have := lo_le hz'; omega
      · have := le_hi hx'; omega
      · rw [show x-((i:ℤ)*d+e)-x=-((i:ℤ)*d+e) by ring]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h₃ _) (dvd_refl _))
      intro hj
      have hu := hd.divides hx hj
      rw [show x-((i:ℤ)*d+e)-x=-((i:ℤ)*d+e) by ring] at hu
      have hw := (dvd_add_right (dvd_mul_left (d:ℤ) (i:ℤ))).mp (dvd_neg.mp hu)
      exact hl.not_ge (Nat.le_of_dvd h₂ (Int.natCast_dvd_natCast.mp hw))
    intro i _ j _ hi'
    have := mul_right_cancel₀ h₁.ne' (add_right_cancel (sub_right_inj.mp hi'))
    omega
  have := card_erase_add_one hz
  omega


def overlap (s d : ℕ) (z : ℤ) : Block :=
  if d=3 then Ioo (z-(s:ℤ)*(2*d)) (z+(s:ℤ)*(2*d)) else ∅

theorem Run.near (r : Run n k s d G) (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T)
    (hx : supports d x S) (hx' : supports d x T)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hc : pitch S=2*d) : z < x+(s:ℤ)*(2*d) ∧ x-(s:ℤ)*(2*d) < z := by
  have hp : Line (core S) (2*d) := hc ▸ r.line hs
  obtain ⟨e,he⟩ := r.good hs ht hne
  have h₀ : x ∈ S ∩ T := mem_inter.mpr ⟨core_sub _ hx.1,core_sub _ hx'.1⟩
  have h₁ : x-2*d ∈ S ∩ T := mem_inter.mpr ⟨core_sub _ hx.2,core_sub _ hx'.2⟩
  have h₂ : z ∈ S ∩ T := mem_inter.mpr ⟨(mem_sdiff.mp hz).1,(mem_sdiff.mp hz').1⟩
  have h₃ : e ∣ 2*d := Int.natCast_dvd_natCast.mp (by simpa using he.divides h₁ h₀)
  have hl : e < 2*d := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hp.pos h₃) ?_
    rintro rfl
    exact (mem_sdiff.mp hz).2 ((core_longest (r.ne hs)).no_extend hp he inter_subset_left hx.1 h₀ h₂)
  have hf := Atoll.ahead hp he inter_subset_left hx.1 h₀ hz h₂ (r.high hs) h₃ hl
  have hb := behind hp he inter_subset_left hx.1 h₀ hz h₂ (r.high hs) h₃ hl
  simpa using And.intro hf hb

theorem Run.locate (r : Run n k s d G) (hl : 3*s+2 ≤ k)
    (hs : S ∈ G) (ht : T ∈ G) (hne : S ≠ T)
    (hx : x ∈ cut S) (hx' : x ∈ cut T) (hz : z ∈ fringe S) (hz' : z ∈ fringe T) :
    x ∈ overlap s d z := by
  obtain ⟨hd,_,_,he⟩ := r.mixed hl hs ht hne hx hx' hz hz'
  have hm : z < x+(s:ℤ)*(2*d) ∧ x-(s:ℤ)*(2*d) < z := by
    rcases he with he|he
    · exact r.near hs ht hne (r.back hs hx) (r.back ht hx') hz hz' he
    exact r.near ht hs hne.symm (r.back ht hx') (r.back hs hx) hz' hz he
  rw [overlap,ite_eq_left hd,mem_Ioo]
  omega


theorem Run.sub (r : Run n k s d G) (hf : F ⊆ G) : Run n k s d F :=
  ⟨r.lane,r.good.sub hf,fun _ h => r.ne (hf h),fun _ h => r.line (hf h),
   fun _ h => r.tracks (hf h),fun _ h => r.size (hf h),fun _ h => r.big (hf h),
   r.inside.sub hf,fun _ h => r.low (hf h),fun _ h => r.high (hf h),fun _ h => r.width (hf h)⟩

def sideLoss (s d : ℕ) := 12*s*fine d

theorem overlap_size (s d : ℕ) (z : ℤ) : (overlap s d z).card ≤ sideLoss s d := by
  unfold overlap sideLoss fine
  by_cases h : d=3
  · subst d
    simp only [ite_true,Int.card_Ioo]
    omega
  simp [h]

theorem Run.wide (r : Run n k s d G) (hl : 3*s+2 ≤ k) (z : ℤ) :
    (fans G z).card*length k s ≤ n + sideLoss s d := by
  let F := fans G z
  have hs : F ⊆ G := filter_subset ..
  have hz {S} (h : S ∈ F) := (mem_filter.mp (show S ∈ fans G z from h)).2
  have h₁ (x : ℤ) (_ : x ∈ board n) : ∑ S ∈ F, (if x ∈ cut S then 1 else (0:ℕ)) ≤
      1 + if x ∈ overlap s d z then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    by_cases hx : x ∈ overlap s d z
    · rw [ite_eq_left hx]
      have hv : ∀ S ∈ F, ∃ w ∈ ({z} : Block), w ∈ fringe S :=
        fun _ h => ⟨z,mem_singleton_self _,hz h⟩
      have hq := (r.sub hs).at_cut hl hv x
      rw [card_singleton] at hq
      exact hq.trans (by unfold fine; split <;> omega)
    rw [ite_eq_right hx,add_zero]
    apply card_le_one.mpr
    intro S hS T hT
    obtain ⟨hS,hxS⟩ := mem_filter.mp hS
    obtain ⟨hT,hxT⟩ := mem_filter.mp hT
    by_contra hne
    exact hx (r.locate hl (hs hS) (hs hT) hne hxS hxT (hz hS) (hz hT))
  have hm := sum_le_sum h₁
  rw [sum_comm,sum_add_distrib,sum_const,card_board,smul_eq_mul,mul_one,sum_boole,Nat.cast_id] at hm
  have h₂ (S : Block) (hS : S ∈ F) : length k s ≤
      ∑ x ∈ board n, if x ∈ cut S then 1 else (0:ℕ) := by
    rw [sum_boole,Nat.cast_id]
    exact (r.width (hs hS)).trans (card_le_card (fun x hx => mem_filter.mpr
      ⟨r.inside (hs hS) (core_sub S (short_sub _ _ hx)),hx⟩))
  have he := sum_le_sum h₂
  rw [sum_const,smul_eq_mul] at he
  exact (he.trans hm).trans (Nat.add_le_add_left
    ((card_le_card (fun _ h => (mem_filter.mp h).2)).trans (overlap_size ..)) _)

end ShortBound.Ledge

end
end Conjectures.Erdos272
