module

public import Conjectures.Erdos272.CloseStep

/-! The uniform bound for large crooked members, without a division into dyadic ranges. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℕ} {R : Block}
open scoped Classical

theorem layer_others (hf : Good F) (hb : Inside n F) (hn : Size n t) (hr : R ∈ layer F t d)
    (sub : G ⊆ layer F t d) (hh : ∀ S ∈ G, ∃ x ∈ R, x ∈ core S) :
    G.card*t^5 ≤ 4*n*(n/d) := by
  have h0 := layer_grid hr
  have h1 : t^39 ≤ n/d := (h0.step hn (hb (layer_sub _ _ _ hr))).2
  have h2 : 1 ≤ n/d := (Nat.one_le_pow _ _ hn.pos).trans h1
  have he : G.card*t^39 ≤ (board n).card*(2*(allowed n d R).card) := by
    apply weighted_cover (fun z => G.filter (fun S => z ∈ fringe S))
    · intro S hs
      obtain ⟨z,hz⟩ := (layer_grid (sub hs)).extra
      exact ⟨z,hb (layer_sub _ _ _ (sub hs)) (mem_sdiff.mp hz).1,mem_filter.mpr ⟨hs,hz⟩⟩
    intro z _
    apply layer_pack hf ((filter_subset ..).trans sub) (fun _ he => (mem_filter.mp he).2)
    · intro S hs
      have ha := (mem_filter.mp hs).1
      obtain ⟨x,hx,hx'⟩ := hh S ha
      exact allowed_of_meet (layer_grid (sub ha)) h0 (hb (layer_sub _ _ _ (sub ha))) hx hx'
    intro S hs
    have h := ((layer_grid (sub (mem_filter.mp hs).1)).half hn).2.1
    omega
  rw [card_board] at he
  have h3 := (allowed_count h0 n).trans
    (Nat.mul_le_mul_left (t^34) (show n/d+1 ≤ 2*(n/d) by omega))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn.pos 34)
  calc
    _ = G.card*t^39 := by rw [mul_assoc,← pow_add]
    _ ≤ n*(2*(t^34*(2*(n/d)))) := he.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3))
    _ = _ := by ring

theorem layer_count (hf : Good F) (hb : Inside n F) (hn : Size n t) (d : ℕ) :
    (layer F t d).card*t^5 ≤ 6*n*(n/d) := by
  by_cases hne : (layer F t d).Nonempty
  · obtain ⟨R,hr,hmin⟩ := exists_min_image (layer F t d) card hne
    let A := (layer F t d).filter (fun S => ∃ x ∈ R, x ∈ fringe S)
    let B := (layer F t d).filter (fun S => ∃ x ∈ R, x ∈ core S)
    have ha : A.card ≤ 2*n :=
      layer_near hf hb hn hr hmin (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    have hd := ((layer_grid hr).step hn (hb (layer_sub _ _ _ hr))).2
    have h5 := (Nat.pow_le_pow_right hn.pos (by decide : 5 ≤ 39)).trans hd
    have hu : B.card*t^5 ≤ 4*n*(n/d) :=
      layer_others hf hb hn hr (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
    have hs : (layer F t d).card ≤ A.card+B.card := by
      apply count_union
      intro S hs
      have hr' := layer_sub _ _ _ hr
      have hrn : R.Nonempty := card_pos.mp (Nat.zero_lt_of_lt (layer_grid hr).high)
      obtain ⟨x,hx,hx'⟩ := hf.hits hr' (layer_sub _ _ _ hs) hrn
      by_cases h : x ∈ core S
      · exact .inr (mem_filter.mpr ⟨hs,x,hx,h⟩)
      exact .inl (mem_filter.mpr ⟨hs,x,hx,mem_sdiff.mpr ⟨hx',h⟩⟩)
    apply (Nat.mul_le_mul_right _ hs).trans
    rw [add_mul]
    exact (Nat.add_le_add (Nat.mul_le_mul ha h5) hu).trans (le_of_eq (by ring))
  simp [not_nonempty_iff_eq_empty.mp hne]

theorem close_count (hf : Good F) (hb : Inside n F) (hn : Size n t) :
    t^4*(close F t).card ≤ 6*n^2 := by
  have h0 : (close F t).card*t^5 ≤ ∑ d ∈ Icc 1 n, 6*n*(n/d) := by
    have hc : (close F t).card ≤ ∑ d ∈ Icc 1 n, (layer F t d).card := by
      apply count_cover
      intro S hs
      have h : S ∈ layer F t (step (core S)) := mem_layer.mpr ⟨hs,rfl⟩
      exact ⟨_,((layer_grid h).step hn (hb (close_sub _ _ hs))).1,h⟩
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [sum_mul]
    exact sum_le_sum (fun d _ => layer_count hf hb hn d)
  rw [← mul_sum] at h0
  have hh := h0.trans (Nat.mul_le_mul_left (6*n) hn.harmonic)
  apply Nat.le_of_mul_le_mul_right _ hn.pos
  convert hh using 1 <;> ring

theorem heavy_count (hf : Good F) (hb : Inside n F) (hn : Size n t) :
    t^4*(heavy F t).card ≤ 7*n^2 := by
  have hu : (heavy F t).card ≤ (far F t).card + (close F t).card := by
    apply count_union
    intro S hs
    rcases le_or_gt (t^34) (fringe S).card with h|h
    · exact .inl (mem_far.mpr ⟨hs,h⟩)
    exact .inr (mem_close.mpr ⟨hs,h⟩)
  have hd := (Nat.mul_le_mul_right (far F t).card
    (Nat.pow_le_pow_right hn.pos (by decide : 4 ≤ 6))).trans (far_count hf hb hn)
  apply (Nat.mul_le_mul_left _ hu).trans
  rw [mul_add]
  exact (Nat.add_le_add hd (close_count hf hb hn)).trans (le_of_eq (by ring))

end
end Conjectures.Erdos272
