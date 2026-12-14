module

public import Conjectures.Erdos272.SpurArch
public import Conjectures.Erdos272.SpurExtent

/-! Stripe bounds conditional on the exterior fraction. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

set_option maxRecDepth 5000
namespace ShortBound.SpurReach
open scoped Classical
open Holes CloseRows Reach Slope
variable {n N M i d k s t v lo hi Q Δ : ℕ} {A F G : Family} {a x y : ℤ} {Z : Block}

theorem tall_sub (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (x : ℤ) (V : Block) (j : ℕ) :
    multiplicity (column F d x) V j ⊆ Holes.allowed n A (Spur.extent k s j*d) :=
  fun _ hz => Spur.repeated (x:=x) hs l h hf (mem_filter.mp hz).2

def chargeAt (k s Δ Q i lo hi j : ℕ) :=
  min (Pine.chargeAt (Spur.extent k s j+3) 0 Δ Q i lo hi 0) (charge Δ lo hi (Spur.extent k s j*i*unit/Q))

def width (k s Δ Q i lo hi j : ℕ) := chargeAt k s Δ Q i lo hi j * Q/(i*unit) + 2

theorem exposed (ha : Atlas n A a) (hb : Pine.Band n A lo hi) (hn : 500 ≤ n) (hq : 0 < Q)
    (hi' : i*n ≤ Q*d) (hu : deficit n A * unit ≤ 4*Δ*n^2) (k s j : ℕ) :
    (Holes.allowed n A (Spur.extent k s j*d)).card * unit ≤ chargeAt k s Δ Q i lo hi j * n := by
  rw [chargeAt,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  have he := Pine.exposed ha hb (by omega) hq hi' hu (Spur.extent k s j+3) 0 0
  rw [show Reach.extent (Spur.extent k s j+3) 0 0 = Spur.extent k s j by simp [Reach.extent]] at he
  apply le_min he
  apply thin ha hn hb _ hu
  apply mul_cancel hq
  nlinarith only [Nat.mul_le_mul_right n (Nat.div_mul_le_self (Spur.extent k s j*i*unit) Q),
    Nat.mul_le_mul_left (Spur.extent k s j*unit) hi']

theorem labels_stripe (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 500 ≤ n) (hq : 0 < Q) (hi' : i*n ≤ Q*d) (hp : 0 < i)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Z ∩ stripe n d y)).card ≤ running (width k s Δ Q i lo hi) v := by
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  apply sum_le_sum
  intro j _
  apply le_trans _ (w_rate l.atlas hi' hp h.step_pos (exposed l.atlas hb hn hq hi' hu k s j) y (by omega))
  apply card_le_card
  exact subset_inter (tall_sub hs l h hf _ _ _) ((filter_subset ..).trans inter_subset_right)


theorem column_cap (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 500 ≤ n) (hq : 0 < Q) (hi' : i*n ≤ Q*d) (hp : 0 < i)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x : ℤ) :
    (column F d x).card*unit ≤ Z.card*unit +
      (if 1 < v then chargeAt k s Δ Q i lo hi 1 else 0)*n +
      (running (fun j => width k s Δ Q i lo hi (j+2)) (v-2)+s*v)*unit := by
  by_cases hv' : 2 ≤ v
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' hv'
    apply (Nat.mul_le_mul_right unit (Cedar.layers_col h hv x)).trans
    rw [ite_eq_left (by omega),Nat.add_sub_cancel,running_eq,add_mul,add_mul,add_mul,add_mul,← add_assoc]
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add
    · apply Nat.add_le_add le_rfl
      exact (Nat.mul_le_mul_right _ (card_le_card (tall_sub hs l h hf x Z 1))).trans
        (exposed l.atlas hb hn hq hi' hu _ _ _)
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro j _
    apply le_trans _ (w_rate l.atlas hi' hp h.step_pos (exposed l.atlas hb hn hq hi' hu k s (j+2)) x (by omega))
    apply card_le_card
    exact subset_inter (tall_sub hs l h hf _ _ _) ((filter_subset ..).trans inter_subset_right)
  have hh := tail_all hs l h hf (by omega) hq hi' hu hv x
  rw [show v-1=0 by omega,running_eq,sum_range_zero,zero_mul,add_zero] at hh
  exact hh.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))



theorem firstWidth (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a)
    (h : Batch n k s d (Holes.allowed n A ((k-2*s-3)*d)) F) (hf : F ⊆ G)
    (hn : 500 ≤ n) (hq : 0 < Q) (hi' : i*n ≤ Q*d) (hp : 0 < i)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Holes.allowed n A ((k-2*s-3)*d) ∩ stripe n d y)).card ≤
    (Holes.allowed n A ((k-2*s-3)*d)).card/d + 2 +
      running (fun j => width k s Δ Q i lo hi (j+1)) (v-1) := by
  let Z := Holes.allowed n A ((k-2*s-3)*d)
  let V := Z ∩ stripe n d y
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  cases v with
  | zero => simp
  | succ v =>
    rw [sum_range_succ',add_comm,Nat.succ_sub_one]
    apply Nat.add_le_add
    · apply (card_filter_le ..).trans
      have ht : V.card*d ≤ Z.card+2*d := l.atlas.per_grid
        ((stripe_grid n d y).sub inter_subset_right) h.step_pos inter_subset_left
      have hh : V.card-2 ≤ Z.card/d := (Nat.le_div_iff_mul_le h.step_pos).mpr
        (by rw [Nat.sub_mul]; omega)
      change V.card ≤ Z.card/d+2
      omega
    apply sum_le_sum
    intro j _
    apply le_trans _ (w_rate l.atlas hi' hp h.step_pos
      (exposed l.atlas hb hn hq hi' hu k s (j+1)) y (by omega))
    apply card_le_card
    exact subset_inter (tall_sub hs l h hf _ _ _) ((filter_subset ..).trans inter_subset_right)

end ShortBound.SpurReach
end
end Conjectures.Erdos272
