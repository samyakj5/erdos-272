module

public import Conjectures.Erdos272.AtollSecure

/-! Stripe bounds conditional on the exterior fraction. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

set_option maxRecDepth 5000
namespace ShortBound.AtollReach
open scoped Classical
open Holes CloseRows Reach Slope
variable {n N M u d k s t v lo hi Q Δ : ℕ} {A F G : Family} {a x y : ℤ} {Z : Block}

theorem tall_sub (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A lo hi) (hr : Atoll.Valid Δ lo hi u) (he : Z = Atoll.zone n k s d A a)
    (x : ℤ) (V : Block) (j : ℕ) :
    multiplicity (column F d x) V j ⊆ Holes.allowed n A (Atoll.extent N Q k s d hi u j*d) := by
  subst Z
  exact fun _ hz => Atoll.repeated (x:=x) l h hf hs hn hN hQ hu hb hr (mem_filter.mp hz).2

def chargeAt (N u k s Δ Q d lo hi j : ℕ) :=
  min (Pine.chargeAt (Atoll.extent N Q k s d hi u j+3) 0 Δ Q d lo hi 0) (charge Δ lo hi (Atoll.extent N Q k s d hi u j*d*unit/Q))

def width (N u k s Δ Q d lo hi j : ℕ) := chargeAt N u k s Δ Q d lo hi j * Q/(d*unit) + 2

theorem exposed (N u : ℕ) (ha : Atlas n A a) (hb : Pine.Band n A lo hi) (hn : 300 ≤ n) (hq : 0 < Q)
    (hi' : d*n ≤ Q*d) (hu : deficit n A * unit ≤ 4*Δ*n^2) (k s j : ℕ) :
    (Holes.allowed n A (Atoll.extent N Q k s d hi u j*d)).card * unit ≤ chargeAt N u k s Δ Q d lo hi j * n := by
  rw [chargeAt,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  have he := Pine.exposed ha hb (by omega) hq hi' hu (Atoll.extent N Q k s d hi u j+3) 0 0
  rw [show Reach.extent (Atoll.extent N Q k s d hi u j+3) 0 0 = Atoll.extent N Q k s d hi u j by simp [Reach.extent]] at he
  apply le_min he
  apply thin ha hn hb _ hu
  apply mul_cancel hq
  nlinarith only [Nat.mul_le_mul_right n (Nat.div_mul_le_self (Atoll.extent N Q k s d hi u j*d*unit) Q),
    Nat.mul_le_mul_left (Atoll.extent N Q k s d hi u j*unit) hi']

theorem labels_stripe (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (hq : 0 < Q) (hi' : d*n ≤ Q*d) (hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (he : Z = Atoll.zone n k s d A a) (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Z ∩ stripe n d y)).card ≤ running (width N u k s Δ Q d lo hi) v := by
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  apply sum_le_sum
  intro j _
  apply le_trans _ (w_rate l.atlas hi' hp h.step_pos (exposed N u l.atlas hb (hn.trans hN) hq hi' hu k s j) y (by omega))
  apply card_le_card
  exact subset_inter (tall_sub hs l h hf hn hN hQ hu hb hr he _ _ _) ((filter_subset ..).trans inter_subset_right)


theorem column_cap (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (hq : 0 < Q) (hi' : d*n ≤ Q*d) (hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (he : Z = Atoll.zone n k s d A a) (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x : ℤ) :
    (column F d x).card*unit ≤ Z.card*unit +
      (if 1 < v then chargeAt N u k s Δ Q d lo hi 1 else 0)*n +
      (running (fun j => width N u k s Δ Q d lo hi (j+2)) (v-2)+s*v)*unit := by
  by_cases hv' : 2 ≤ v
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le' hv'
    apply (Nat.mul_le_mul_right unit (Cedar.layers_col h hv x)).trans
    rw [ite_eq_left (by omega),Nat.add_sub_cancel,running_eq,add_mul,add_mul,add_mul,add_mul,← add_assoc]
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add
    · apply Nat.add_le_add le_rfl
      exact (Nat.mul_le_mul_right _ (card_le_card (tall_sub hs l h hf hn hN hQ hu hb hr he x Z 1))).trans
        (exposed N u l.atlas hb (hn.trans hN) hq hi' hu _ _ _)
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro j _
    apply le_trans _ (w_rate l.atlas hi' hp h.step_pos (exposed N u l.atlas hb (hn.trans hN) hq hi' hu k s (j+2)) x (by omega))
    apply card_le_card
    exact subset_inter (tall_sub hs l h hf hn hN hQ hu hb hr he _ _ _) ((filter_subset ..).trans inter_subset_right)
  have hh := tail_all hs l h hf (by omega) hq hi' hu hv x
  rw [show v-1=0 by omega,running_eq,sum_range_zero,zero_mul,add_zero] at hh
  exact hh.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))



theorem firstWidth (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a)
    (h : Batch n k s d (Atoll.zone n k s d A a) F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (hq : 0 < Q) (hi' : d*n ≤ Q*d) (hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Atoll.zone n k s d A a ∩ stripe n d y)).card ≤
    (Atoll.zone n k s d A a).card/d + 2 +
      running (fun j => width N u k s Δ Q d lo hi (j+1)) (v-1) := by
  let Z := Atoll.zone n k s d A a
  have he : Z = Atoll.zone n k s d A a := rfl
  let V := Z ∩ stripe n d y
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  cases v with
  | zero => simp
  | succ v =>
    rw [sum_range_succ',add_comm,Nat.succ_sub_one]
    apply Nat.add_le_add
    · apply (card_filter_le ..).trans
      have ht : V.card*d ≤ Z.card+2*d := Atoll.per_grid l.atlas
        ((stripe_grid n d y).sub inter_subset_right) h.step_pos inter_subset_left
      have hh : V.card-2 ≤ Z.card/d := (Nat.le_div_iff_mul_le h.step_pos).mpr
        (by rw [Nat.sub_mul]; omega)
      change V.card ≤ Z.card/d+2
      omega
    apply sum_le_sum
    intro j _
    apply le_trans _ (w_rate l.atlas hi' hp h.step_pos
      (exposed N u l.atlas hb (hn.trans hN) hq hi' hu k s (j+1)) y (by omega))
    apply card_le_card
    exact subset_inter (tall_sub hs l h hf hn hN hQ hu hb hr he _ _ _) ((filter_subset ..).trans inter_subset_right)

end ShortBound.AtollReach
end
end Conjectures.Erdos272
