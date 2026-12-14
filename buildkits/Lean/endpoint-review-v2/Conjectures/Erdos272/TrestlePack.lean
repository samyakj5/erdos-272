module

public import Conjectures.Erdos272.TrestleWindow

/-! Apply the interval projections column by column. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Trestle
open Holes CloseRows Atoll
open scoped Classical
set_option maxHeartbeats 1200000
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a b c r : ℤ} {A F G : Family} {S T Z V U P Q : Block}

variable {I J K : Block} {g : ℕ}

theorem range_count (hd : 0 < d) (x b c : ℤ) :
    (stripe n d x ∩ Icc b c).card*d ≤ (c+1-b).toNat+d := by
  rw [← Int.card_Icc]
  apply count_residue _ _ inter_subset_right hd
  · intro y z w hy hz hl hr
    exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1.trans hl,hr.trans (mem_Icc.mp hz).2⟩
  intro y z hy hz
  exact stripe_grid n d x (mem_inter.mp hy).1 (mem_inter.mp hz).1

theorem slab_count (h : Atlas n A a) (hw : Gates n A I J K U g) (hd : 0 < d)
    (x : ℤ) : (stripe n d x ∩ slab n d s k I J K U).card*d ≤
      g+1+(2*(k-s-1)+2*pen s d+5)*d := by
  let l := lo I+((pen s d:ℤ)+1)*d-1
  let r := hi U-((pen s d:ℤ)+1)*d+1
  let p := lo J-((k-s-1:ℕ):ℤ)*d
  let q := hi K+((k-s-1:ℕ):ℤ)*d
  have hl := range_count (n:=n) hd x 1 l
  have hm := range_count (n:=n) hd x p q
  have hr := range_count (n:=n) hd x r n
  have hx := card_union_le (stripe n d x ∩ Icc 1 l) (stripe n d x ∩ Icc p q)
  have hy := card_union_le (stripe n d x ∩ Icc 1 l ∪ stripe n d x ∩ Icc p q) (stripe n d x ∩ Icc r n)
  unfold slab middle
  rw [inter_union_distrib_left,inter_union_distrib_left]
  refine (Nat.mul_le_mul_right d (hy.trans (Nat.add_le_add_right hx _))).trans ?_
  rw [add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add hl hm) hr).trans ?_
  have h₁ := (mem_board.mp (h.inside hw.memI (lo_mem (h.line hw.memI).ne))).1
  have h₂ := (mem_board.mp (h.inside hw.memU (hi_mem (h.line hw.memU).ne))).2
  have h₃ := (lo_le (h.centre hw.memJ)).trans (le_hi (h.centre hw.memK))
  have h₄ := hw.size
  have hp : 0 ≤ ((k-s-1:ℕ):ℤ)*d := by positivity
  have hs : 0 ≤ (pen s d:ℤ)*d := by positivity
  dsimp [l,p,q,r]
  rw [add_mul (pen s d:ℤ),one_mul]
  zify
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  linarith only [h₄]


def fee (k s d M Δ α : ℕ) : ℕ :=
  if 4*Δ≤unit then
    min (fanBound k s d M)
      (2+(bill Δ α*M/unit+1+(3*pen s d+4)*d)/((k-s-1)*d))
  else fanBound k s d M

theorem fee_le (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hm : n ≤ M) (hn : 0 < n) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (ha : α*n ≤ (exterior n A).card*unit) (x z : ℤ) :
    (fans (column F d x) z).card ≤ fee k s d M Δ α := by
  have hi : d*n ≤ M*d := by rw [mul_comm]; exact Nat.mul_le_mul_right d hm
  have h₁ := fan_rate h hi h.step_pos x z rfl
  unfold fee
  split
  case isFalse => exact h₁
  next he =>
    refine le_min h₁ ?_
    by_cases hn' : (fans (column F d x) z).Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn']
    have hd : (n+1)^2*unit ≤ 4*A.card*unit+4*Δ*n^2 := by
      rw [← l.atlas.eq,add_mul]
      omega
    have hh : A.Nonempty := by
      by_contra! hh
      rw [hh,card_empty] at hd
      nlinarith only [hd,Nat.mul_le_mul_right (n^2) he,unit_pos,show 0 ≤ n*unit by omega]
    obtain ⟨I,J,K,U,g,hw,hg⟩ := gates l.atlas hh
    have hv : g ≤ bill Δ α*M/unit := (Nat.le_div_iff_mul_le unit_pos).mpr
      ((hg.bill_le hn ha hd).trans (Nat.mul_le_mul_left _ hm))
    let V := stripe n d x ∩ slab n d s k I J K U
    have hcut (S) (hs : S ∈ column F d x) : k-s ≤ (core S ∩ V).card := by
      unfold V
      rw [← inter_assoc,inter_eq_left.mpr (h.in_stripe hs)]
      exact use_slab l h hf (column_sub F d x hs) hw
    have hstripe (S) (hs : S ∈ column F d x) := h.in_stripe hs (lo_mem (h.line (column_sub F d x hs)).ne)
    have hp := higher h hcut (column_sub ..) (fun S hs T ht => stripe_grid n d x (hstripe S hs) (hstripe T ht)) hn'
    have hy := slab_count (k:=k) (s:=s) l.atlas hw h.step_pos x
    have ht := Nat.mul_le_mul_right d hp
    unfold V at ht
    have hk : 0 < k-s-1 := by have := h.long; omega
    rw [add_comm 2,← Nat.sub_le_iff_le_add]
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hk h.step_pos)).mpr
    by_cases hc : 2 ≤ (fans (column F d x) z).card
    · rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
      nlinarith only [ht,hy,hv]
    rw [Nat.sub_eq_zero_of_le (by omega)]
    simp

end ShortBound.Trestle
end
end Conjectures.Erdos272
