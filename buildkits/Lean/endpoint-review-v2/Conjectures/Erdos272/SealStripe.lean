module

public import Conjectures.Erdos272.SealReady
public import Conjectures.Erdos272.GulfStripe
public import Conjectures.Erdos272.AtollArchStripe

/-! Stripe bounds conditional on the exterior fraction. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

set_option maxRecDepth 5000
namespace ShortBound.AtollReach.SealRate
open scoped Classical
open Holes CloseRows Reach Slope
variable {n N M u d k s t v lo hi Q Δ : ℕ} {A F G : Family} {a x y : ℤ} {Z : Block}

def cut (N u k s Δ Q d lo hi j : ℕ) : Prop :=
  0 < j ∧ SealGeometry.ready N Q k s d Δ lo u ∧ hi < GulfRate.chargeAt N u k s Δ Q d lo hi j

def chargeAt (N u k s Δ Q d lo hi j : ℕ) :=
  if cut N u k s Δ Q d lo hi j then hi else GulfRate.chargeAt N u k s Δ Q d lo hi j

def width (N u k s Δ Q d lo hi j : ℕ) := chargeAt N u k s Δ Q d lo hi j * Q/(d*unit) + 2

theorem zero : chargeAt N u k s Δ Q d lo hi 0 = GulfRate.chargeAt N u k s Δ Q d lo hi 0 := by
  rw [chargeAt,ite_eq_right (show ¬cut N u k s Δ Q d lo hi 0 from fun h => Nat.lt_irrefl _ h.1)]

theorem shield (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A lo hi) (hr : Atoll.Valid Δ lo hi u) (he : Z = Atoll.zone n k s d A a)
    (x : ℤ) (V : Block) (j : ℕ) :
    ∃ L, multiplicity (column F d x) V j ⊆ Holes.allowed n A L ∧
      (Holes.allowed n A L).card*unit ≤ chargeAt N u k s Δ Q d lo hi j*n := by
  have ht := tall_sub hs l h hf hn hN hQ hu hb hr he x V j
  unfold chargeAt
  split
  next hc =>
    refine ⟨n,?_,?_⟩
    · rw [SealGeometry.exposed_eq]
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_allowed.mp (ht hz)).1,?_⟩
      intro hh
      have hy := SealGeometry.one (c:=x) l h hf hb hr hc.2.1 hn hN hQ hu hh
      have hg := (mem_filter.mp hz).2
      have := hc.1
      omega
    rw [SealGeometry.exposed_eq]
    exact hb.high
  exact ⟨_,ht,GulfRate.exposed N u l.atlas hb (hn.trans hN) (by omega)
    ((Nat.mul_le_mul_left d hQ).trans_eq (mul_comm ..)) hu k s j⟩

theorem stripe_price (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A lo hi) (hr : Atoll.Valid Δ lo hi u) (he : Z = Atoll.zone n k s d A a)
    (x y : ℤ) (j : ℕ) :
    (multiplicity (column F d x) (Z ∩ stripe n d y) j).card ≤ width N u k s Δ Q d lo hi j := by
  obtain ⟨L,hL,hE⟩ := shield hs l h hf hn hN hQ hu hb hr he x (Z ∩ stripe n d y) j
  have hi' := (Nat.mul_le_mul_left d hQ).trans_eq (mul_comm ..)
  apply le_trans _ (w_rate l.atlas hi' h.step_pos h.step_pos hE y (by omega))
  exact card_le_card (subset_inter hL ((filter_subset ..).trans inter_subset_right))

theorem labels_stripe (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (_hq : 0 < Q) (_hi' : d*n ≤ Q*d) (_hp : 0 < d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (he : Z = Atoll.zone n k s d A a) (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x y : ℤ) :
    (touch (column F d x) (Z ∩ stripe n d y)).card ≤ running (width N u k s Δ Q d lo hi) v := by
  rw [running_eq]
  apply (fan_layers (hv x) _).trans
  apply sum_le_sum
  intro j _
  exact stripe_price hs l h hf hn hN hQ hu hb hr he x y j


theorem column_cap (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (hq : 0 < Q) (hi' : d*n ≤ Q*d) (_hp : 0 < d)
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
      obtain ⟨L,hL,hE⟩ := shield hs l h hf hn hN hQ hu hb hr he x Z 1
      exact (Nat.mul_le_mul_right _ (card_le_card hL)).trans hE
    apply Nat.mul_le_mul_right
    apply sum_le_sum
    intro j _
    exact stripe_price hs l h hf hn hN hQ hu hb hr he x x (j+2)
  have hh := tail_all hs l h hf (by omega) hq hi' hu hv x
  rw [show v-1=0 by omega,running_eq,sum_range_zero,zero_mul,add_zero] at hh
  exact hh.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))



theorem firstWidth (hb : Pine.Band n A lo hi) (hs : 0 < s) (l : Data n k A G a)
    (h : Batch n k s d (Atoll.zone n k s d A a) F) (hf : F ⊆ G)
    (hn : 300 ≤ N) (hN : N ≤ n) (hQ : n ≤ Q) (hr : Atoll.Valid Δ lo hi u)
    (_hq : 0 < Q) (_hi' : d*n ≤ Q*d) (_hp : 0 < d)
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
    exact stripe_price hs l h hf hn hN hQ hu hb hr he x y (j+1)

end ShortBound.AtollReach.SealRate
end
end Conjectures.Erdos272

