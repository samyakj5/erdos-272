module

public import Conjectures.Erdos272.ShortCertificate

/-! Soundness of each short-avoider certificate by multiplying the linear and quadratic bounds. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound
open Holes
variable {a : ℤ} {H r Δ X low : ℕ}

private theorem cube_bound {P L C M : ℕ} (hp : 0 < P)
    (h₁ : M ≤ L*n) (h₂ : 4*P^2*M^2 ≤ C*n^5)
    (h₃ : L*C ≤ 4*P*P*X*X*X) : M ≤ X*n^2 := by
  have hc : 4*P^2*M^3 ≤ 4*P^2*(X*n^2)^3 := by
    nlinarith only [Nat.mul_le_mul h₁ h₂,Nat.mul_le_mul_right (n^6) h₃]
  have := Nat.le_of_mul_le_mul_left hc (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp this

private theorem from_hit {M V : ℕ} (hk : t+1 < k) (hh : k ≤ h)
    (h₁ : 2*(h-1-t)*M ≤ h*V*n^2)
    (h₂ : k*V ≤ 2*(k-1-t)*X) : M ≤ X*n^2 := by
  have he : h*(k-1-t) ≤ k*(h-1-t) := by
    have ha : k-1-t+(t+1) = k := by omega
    have hb : h-1-t+(t+1) = h := by omega
    nlinarith only [congrArg (fun b : ℕ => h*b) ha,congrArg (fun b : ℕ => k*b) hb,
      Nat.mul_le_mul_right (t+1) hh]
  have hp : 0 < k := by omega
  have hq : 0 < h-1-t := by omega
  apply mul_cancel (show 0 < 2*k*(h-1-t) by positivity)
  nlinarith only [Nat.mul_le_mul_left k h₁,Nat.mul_le_mul_right (h*n^2) h₂,
    Nat.mul_le_mul_right (2*X*n^2) he]

theorem Limits.checked (l : Limits n h A G a) (hn : 5000 ≤ n)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : k ≤ h) (hh : upper h H)
    (he : options k H Δ t X = true) : massSum G t * unit ≤ X*n^2 := by
  unfold options at he
  simp only [Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨hp,hw⟩|⟨hp,hw⟩
  · have hq := l.pair (hh.resolve_right hp) t
    rw [sq H] at hq
    rcases hw with hw|⟨ht,hw⟩
    · apply hq.trans
      nlinarith only [Nat.mul_le_mul_right n hw,Nat.mul_le_mul_right (X*n) hn]
    exact cube_bound (by omega) hq (l.moment hn hu hk (by omega)) hw
  exact from_hit hp hk (l.hitting hn (by omega)) hw

theorem Limits.one_row (l : Limits n h A G a) (hn : 5000 ≤ n)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (hk : k ≤ h) (hh : upper h H)
    (he : rowOK k H Δ low t r = true) :
    G.card*unit ≤ target H low*n^2 := by
  unfold rowOK at he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ht,hr,hk',hp⟩,ho⟩ := he
  have ht' : Data n k A G a :=
    { l.toData with big := fun _ hs => hk.trans (l.big hs) }
  have hm := l.checked hn hu hk hh ho
  have hc := ht'.full_count hn hr hu hk'
  have hs := Nat.sub_add_cancel hp
  apply mul_cancel ht
  unfold massSum at hm
  nlinarith only [hc,hm,congrArg (fun b : ℕ => b*n^2) hs]

theorem root_le (H : ℕ) : rootRate H ≤ 40000 := by
  unfold rootRate
  split
  · exact le_rfl
  exact min_le_left ..

theorem root_bound (hn : 5000 ≤ n) (hh : upper h H) (hs : 25*h ≤ n) :
    h*unit ≤ rootRate H*n := by
  have h₁ : h*unit ≤ 40000*n := by unfold unit; omega
  unfold rootRate
  split
  · exact h₁
  next hu =>
    have h₂ := Nat.mul_le_mul_right unit (hh.resolve_right hu)
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min h₁ (h₂.trans ((up_ge (by decide)).trans (Nat.mul_le_mul_left _ hn)))

end ShortBound

end
end Conjectures.Erdos272
