module

public import Conjectures.Erdos272.FanExtent
public import Conjectures.Erdos272.FanStripe

/-! Count levels of label multiplicity by the deficit of the ordinary intervals. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Probe

open Holes CloseRows
variable {a : ℤ} {j Q i Δ v : ℕ} {Z V : Block}

def multiplicity (F : Family) (V : Block) (j : ℕ) := V.filter fun z => j < (fans F z).card

theorem fan_layers (h : ∀ z, (fans F z).card ≤ v) (V : Block) :
    (touch F V).card ≤ ∑ j ∈ range v, (multiplicity F V j).card := by
  apply le_trans (count_cover (B:=V) (fans F) ?_) ?_
  · intro S hs
    obtain ⟨hs,z,hz,hi⟩ := mem_filter.mp hs
    exact ⟨z,hz,mem_filter.mpr ⟨hs,hi⟩⟩
  have hh (j : ℕ) : (multiplicity F V j).card = ∑ z ∈ V, if j < (fans F z).card then 1 else 0 := by
    simp [multiplicity]
  simp_rw [hh]
  rw [sum_comm (s:=range v)]
  apply sum_le_sum
  intro z _
  have he : (range v).filter (· < (fans F z).card) = range (fans F z).card := by
    ext i; have := h z; simp; omega
  simp only [sum_boole,Nat.cast_id,he,card_range,le_refl]

def labelAt (k s Δ Q i j : ℕ) :=
  label Δ (spanRate (extent k s j+3) 0 Q i)

theorem exposure (ha : Atlas n A a) (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (k s j : ℕ) :
    (Holes.allowed n A (extent k s j*d)).card * unit ≤ labelAt k s Δ Q i j * n := by
  have he := labels (k:=extent k s j+3) (s:=0) ha hn hq hi hu
  rw [show extent k s j+3-2*0-3 = extent k s j by omega] at he
  exact he

theorem mult_sub (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (x : ℤ) (V : Block) (j : ℕ) :
    multiplicity (column F d x) V j ⊆ Holes.allowed n A (extent k s j*d) := by
  intro z hz
  exact repeated (x:=x) hs l h hf (mem_filter.mp hz).2

theorem labels_all (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x : ℤ) :
    (column F d x).card * unit ≤ running (labelAt k s Δ Q i) v * n := by
  have hsub : column F d x ⊆ touch (column F d x) Z := by
    intro S hS
    have he := column_sub _ _ _ hS
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive he)
    exact mem_filter.mpr ⟨hS,z,h.labels he hz,hz⟩
  apply (Nat.mul_le_mul_right unit ((card_le_card hsub).trans (fan_layers (hv x) Z))).trans
  rw [running_eq,sum_mul,sum_mul]
  exact sum_le_sum (fun j _ => (Nat.mul_le_mul_right _ (card_le_card (mult_sub hs l h hf x Z j))).trans
    (exposure l.atlas hn hq hi hu _ _ _))

def wAt (k s Δ Q i j : ℕ) := labelAt k s Δ Q i j * Q/(i*unit) + 2

theorem labels_stripe (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 1500 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d) (hp : 0 < i)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Z ∩ stripe n d y)).card ≤ running (wAt k s Δ Q i) v := by
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  apply sum_le_sum
  intro j _
  apply le_trans _ (w_rate l.atlas hi hp h.step_pos (exposure l.atlas hn hq hi hu k s j) y (by omega))
  apply card_le_card
  exact subset_inter (mult_sub hs l h hf _ _ _) ((filter_subset ..).trans inter_subset_right)

end ShortBound.Probe
end
end Conjectures.Erdos272

