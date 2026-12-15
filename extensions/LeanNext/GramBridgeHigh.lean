module

public import LeanNext.GramBridgeExposure

/-!
Charge the high steps by columns. A sufficiently large column
forces all remaining rows to carry a label on that residue.
Otherwise a direct intersection count limits the whole batch.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset CloseRows ShortBound Holes
open Reach (fan_layers multiplicity)
open scoped BigOperators Classical

variable {n d k b D i o v g w : ℕ} {A G H : Family} {a : ℤ} {Z : Block}

def height (n k d : ℕ) := (n/d+2)/(k-3)
def frequency (n k b d : ℕ) := min (b*height n k d) (2*b)
def level (n k d D i o j : ℕ) := exposed n D i o (need n k d D o j)
def width (n k d D i o : ℕ) :=
  running (fun j => level n k d D i o j/d+2) (height n k d)
def price (n k d D i o : ℕ) :=
  running (level n k d D i o) (height n k d)

def high (n k b d D i o : ℕ) :=
  let q := width n k d D i o
  let v := height n k d
  max (5*(q+2*v)) (price n k d D i o+3*q) + 2*frequency n k b d

noncomputable section

private theorem occurrences (h : Batch n k 2 d Z H) (low : 9 ≤ k) (r y : ℤ) :
    (fans (column H d r) y).card ≤ height n k d := by
  by_cases ne : (fans (column H d r) y).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _
  have hd := h.step_pos
  have cap := Atoll.higher h (fun _ => h.in_stripe)
    (column_sub H d r) (stripe_grid n d r) ne
  have pen : Atoll.pen 2 d ≤ 2 := by unfold Atoll.pen; split <;> omega
  have stripe : (stripe n d r).card ≤ n/d+1 := by
    have width := stripe_bound n hd r
    have a : (stripe n d r).card-1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr
      (by rw [Nat.sub_mul,one_mul]; omega)
    omega
  unfold height
  apply (Nat.le_div_iff_mul_le (show 0 < k-3 by omega)).mpr
  rw [show k-2-1 = k-3 by omega] at cap
  omega

private theorem allOccurrences (h : Batch n k 2 d Z H) (base : Hit.Base H b) (low : 9 ≤ k)
    (y : ℤ) : (fans H y).card ≤ frequency n k b d := by
  have byColumn := Hit.column_fan h base (occurrences h low) y
  exact le_min (byColumn.trans (Nat.mul_le_mul_right _ (min_le_right ..)))
    (Hit.witness_fan h base y)

private theorem eligible (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (low : 9 ≤ k) (dd : deficit n A ≤ D) (oh : (exterior n A).card ≤ o)
    (x : ℤ) (V : Block) (j : ℕ) :
    multiplicity (column H d x) V j ⊆ Holes.allowed n A (need n k d D o j) :=
  fun _ hz => membership (r := x) l h sub low dd oh (mem_filter.mp hz).2

private theorem byStripe (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (low : 9 ≤ k) (dd : deficit n A ≤ D)
    (ol : i ≤ (exterior n A).card) (oh : (exterior n A).card ≤ o) (x y : ℤ) :
    (touch (column H d x) (Z ∩ stripe n d y)).card ≤ width n k d D i o := by
  rw [width,running_eq]
  refine (fan_layers (occurrences h low x) _).trans ?_
  apply sum_le_sum
  intro j _
  have hg := (stripe_grid n d y).sub (show multiplicity (column H d x)
      (Z ∩ stripe n d y) j ⊆ stripe n d y from (filter_subset ..).trans inter_subset_right)
  have bound := l.atlas.per_grid hg h.step_pos (eligible l h sub low dd oh x _ j)
  have pay := exposedBound l.atlas dd ol oh (need n k d D o j)
  have room : (multiplicity (column H d x) (Z ∩ stripe n d y) j).card - 2 ≤
      exposed n D i o (need n k d D o j) / d := by
    apply (Nat.le_div_iff_mul_le h.step_pos).mpr
    rw [Nat.sub_mul]
    omega
  unfold level
  omega

private theorem byColumn (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (low : 9 ≤ k) (dd : deficit n A ≤ D)
    (ol : i ≤ (exterior n A).card) (oh : (exterior n A).card ≤ o) (x : ℤ) :
    (column H d x).card ≤ price n k d D i o := by
  have all : column H d x ⊆ touch (column H d x) Z := by
    intro S hs
    have inc := column_sub _ _ _ hs
    obtain ⟨y,hy⟩ := card_pos.mp (h.positive inc)
    exact mem_filter.mpr ⟨hs,y,h.labels inc hy,hy⟩
  rw [price,running_eq]
  refine (card_le_card all).trans ((fan_layers (occurrences h low x) _).trans ?_)
  apply sum_le_sum
  intro j _
  exact (card_le_card (eligible l h sub low dd oh x Z j)).trans
    (exposedBound l.atlas dd ol oh _)

private theorem chooseColumn (h : Batch n k 2 d Z H)
    (hg : ∀ z, (fans H z).card ≤ g)
    (hv : ∀ x z, (fans (column H d x) z).card ≤ v)
    (hw : ∀ x y, (touch (column H d x) (Z ∩ stripe n d y)).card ≤ w)
    (hc : ∀ x, (column H d x).card ≤ b) :
    H.card ≤ max (5*(w+2*v)) (b+3*w) + 2*g := by
  by_cases small : ∀ x, (column H d x).card ≤ w+2*v
  · exact (h.small_columns hg small).trans (Nat.add_le_add_right (le_max_left ..) _)
  push Not at small
  obtain ⟨x,large⟩ := small
  have rem := h.fan_remainder hg hv hw large
  have total := card_sdiff_add_card_eq_card (column_sub H d x)
  have fixed := hc x
  omega

theorem high_step (l : Data n k A G a) (base : Hit.Base G b) (low : 9 ≤ k) (hd : 0 < d)
    (dd : deficit n A ≤ D) (ol : i ≤ (exterior n A).card) (oh : (exterior n A).card ≤ o) :
    (atStep G 2 d).card ≤ high n k b d D i o := by
  have h := l.make (by omega : 3*2+2 ≤ k) hd
  have sub : atStep G 2 d ⊆ G := (filter_subset ..).trans (filter_subset ..)
  exact chooseColumn h (allOccurrences h (base.sub sub) low) (occurrences h low)
    (byStripe l h sub low dd ol oh) (byColumn l h sub low dd ol oh)

end
end Conjectures.Erdos272.Middle.GramBridge
