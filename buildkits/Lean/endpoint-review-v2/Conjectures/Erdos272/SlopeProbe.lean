module

public import Conjectures.Erdos272.ExposureSum

/-! Scaled bound for long cores. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Slope

open CloseRows Holes Reach
variable {E : ℕ} {Z : Block}
private theorem scaled {M B C B' C' U : ℕ} (hm : 4*M^2 ≤ 4*C*M+(s-1)*B^2)
    (hb : B*unit ≤ B'*n) (hc : C*unit ≤ U+C'*n) :
    4*(M*unit)^2 ≤ 4*(U+C'*n)*(M*unit)+(s-1)*(B'*n)^2 := by
  have hp := Nat.mul_le_mul_left (s-1) (Nat.pow_le_pow_left hb 2)
  have hq := Nat.mul_le_mul_right (4*M*unit) hc
  nlinarith only [hp,hq,Nat.mul_le_mul_right (unit^2) hm]

private theorem bound_quadratic {M B C U : ℕ}
    (hm : 4*M^2 ≤ 4*(U+C*n)*M + (s-1)*(B*n)^2) (hc : 0 < C) :
    M ≤ U+(C + up ((s-1)*(B*B)) (4*C))*n := by
  let u := up ((s-1)*(B*B)) (4*C)
  have hh : (s-1)*(B*B) ≤ u*(4*C) := up_ge (by omega)
  change M ≤ U+(C+u)*n
  by_contra! ht
  have h1 : C*n < M := by nlinarith only [ht,Nat.zero_le (u*n),Nat.zero_le U]
  have h2 := Nat.mul_lt_mul_of_pos_right ht (show 0 < M by omega)
  nlinarith only [hm,h2,Nat.mul_le_mul_right (n^2) hh,Nat.mul_le_mul_right (u*n) h1.le]

def residual (s E g : ℕ) : ℕ :=
  let C := 4*E+5*g
  let B := 2*E+(3*s+5)*g
  C + up ((s-1)*(B*B)) (4*C)

theorem first_residual (h : Batch n k s d Z G) (hs : 0 < s) (he : Z.card*unit ≤ E*n)
    (hk : 4*s+2 ≤ k) :
    G.card*unit ≤ Z.card*unit + residual s E (up unit (length k s))*n := by
  let a := length k s
  let g := up unit a
  have ha : 0 < a := by unfold a length; have := h.long; omega
  have hg : n/a*unit ≤ g*n := normalize_g ha n
  have hg' : 0 < g := by
    have hj : unit ≤ g*a := up_ge ha
    exact Nat.pos_of_mul_pos_right (unit_pos.trans_le hj)
  have hb : (2*Z.card+(3*s+5)*(n/a))*unit ≤ (2*E+(3*s+5)*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left (3*s+5) hg]
  have hc : (5*Z.card+5*(n/a))*unit ≤ Z.card*unit + (4*E+5*g)*n := by
    nlinarith only [he,Nat.mul_le_mul_left 5 hg]
  exact bound_quadratic (scaled (h.probe_quadratic (batch_g h) hs hk) hb hc) (by positivity)


variable {a : ℤ} {j Q i Δ v : ℕ}
theorem tail_all (hs : 0 < s) (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hn : 150 ≤ n) (hq : 0 < Q) (hi : i*n ≤ Q*d)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hv : ∀ x z, (fans (column F d x) z).card ≤ v) (x : ℤ) :
    (column F d x).card * unit ≤ Z.card * unit + running (fun j => labelAt k s Δ Q i (j+1)) (v-1) * n := by
  have hsub : column F d x ⊆ touch (column F d x) Z := by
    intro S hS
    have he := column_sub _ _ _ hS
    obtain ⟨z,hz⟩ := card_pos.mp (h.positive he)
    exact mem_filter.mpr ⟨hS,z,h.labels he hz,hz⟩
  apply (Nat.mul_le_mul_right unit ((card_le_card hsub).trans (fan_layers (hv x) Z))).trans
  cases v with
  | zero => simp
  | succ v =>
    rw [running_eq, sum_range_succ',add_mul,add_comm,sum_mul,sum_mul,Nat.succ_sub_one]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ (card_filter_le ..))
    exact sum_le_sum (fun j _ => (Nat.mul_le_mul_right _ (card_le_card (mult_sub hs l h hf x Z (j+1)))).trans
      (exposure l.atlas hn hq hi hu _ _ _))

end ShortBound.Slope
end
end Conjectures.Erdos272
