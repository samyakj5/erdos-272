module

public import LeanNext.SmallHeightFive
public import LeanNext.SmallHeightJoint

/-! Union of the uniform estimates. Only the numerical comparisons
at five and six use Gram.split, with both possibilities closed. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint
noncomputable section

variable {F : Family} {n t L : ℕ} {B Y : Block} {c u : ℤ}

def scanPair (p q : ℕ → Bool) (L : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (p (L+j) && q (L+j)) && scanPair p q L j

theorem scanPair_sound {p q : ℕ → Bool}
    (pass : scanPair p q L t = true) (lo : L ≤ n) (hi : n < L+t) :
    p n = true ∧ q n = true := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [scanPair,Bool.and_eq_true] at pass
    by_cases he : n = L+j
    · subst n
      exact pass.1
    exact ih pass.2 (by omega)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem four150 : sufficient 150 4 4 = true := by decide +kernel
theorem near55 : scanPair (fun n => wideFive n 5) (fun n => sparseFive n 5) 218 16 =
    true := by decide +kernel
theorem near56 : scanPair (fun n => wideFive n 6) (fun n => sparseFive n 6) 228 2 =
    true := by decide +kernel
theorem near66 : scanPair (fun n => wideTest n 6) (fun n => sparseTest n 6) 284 16 =
    true := by decide +kernel
theorem near67 : scanPair (fun n => wideTest n 7) (fun n => sparseTest n 7) 294 6 =
    true := by decide +kernel
end

def completeRange (n k h : ℕ) : Prop :=
  covered n k h ∨ (k = 4 ∧ h = 4 ∧ n = 150) ∨
  (k = 5 ∧ ((h = 5 ∧ 218 ≤ n) ∨ (h = 6 ∧ 228 ≤ n))) ∨
  (k = 6 ∧ ((h = 6 ∧ 284 ≤ n) ∨ (h = 7 ∧ 294 ≤ n)))

theorem close (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (lo : 150 ≤ n) (hi : n ≤ 299) (ok : completeRange n Y.card B.card) :
    F.card ≤ szabo n := by
  rcases ok with ok | ⟨four,he,hn⟩ | ⟨five,hs⟩ | ⟨six,hs⟩
  · exact final_bound w r hk lo hi ok
  · apply of_fits w r hk (by omega) he.le
    rw [four,hn]
    exact sufficient_sound four150
  · rcases hs with ⟨he,hn⟩ | ⟨he,hn⟩
    · by_cases mid : n < 234
      · obtain ⟨p,q⟩ := scanPair_sound near55 hn (by omega)
        rw [← he] at p q
        exact first_five w r hk five (by omega) (by omega) p q
      apply final_bound w r hk lo hi
      exact .inl (.inr (.inl ⟨five,by omega,by unfold ceiling5; split_ifs <;> omega⟩))
    by_cases mid : n < 230
    · obtain ⟨p,q⟩ := scanPair_sound near56 hn (by omega)
      rw [← he] at p q
      exact first_five w r hk five (by omega) (by omega) p q
    apply final_bound w r hk lo hi
    rw [five,he]
    exact .inl (.inr (.inr ⟨by decide,by decide,by decide,by decide,by decide,
      show 230 ≤ n by omega⟩))
  rcases hs with ⟨he,hn⟩ | ⟨he,hn⟩
  · obtain ⟨p,q⟩ := scanPair_sound near66 hn (by omega)
    rw [← he] at p q
    exact first_six w r hk six (by omega) (by omega) p q
  obtain ⟨p,q⟩ := scanPair_sound near67 hn (by omega)
  rw [← he] at p q
  exact first_six w r hk six (by omega) (by omega) p q

set_option maxHeartbeats 3000000 in
theorem upper_two (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (lo : 298 ≤ n) (hi : n ≤ 299) (min : 4 ≤ Y.card) (max : Y.card ≤ 6)
    (height : B.card ≤ 15) : F.card ≤ szabo n := by
  apply close w r hk (by omega) hi
  generalize Y.card = k at hk min max ⊢
  generalize B.card = h at hk height ⊢
  interval_cases k
  · have cap : ceiling4 n = 15 := by unfold ceiling4; split_ifs <;> omega
    exact .inl (.inl (.inl ⟨rfl,by omega,by omega⟩))
  · by_cases eq : h = 5
    · exact .inr (.inr (.inl ⟨rfl,.inl ⟨eq,by omega⟩⟩))
    have hs : start 5 h ≤ 298 := by
      have low : 6 ≤ h := by omega
      interval_cases h <;> decide
    exact .inl (.inl (.inr (.inr ⟨by decide,by decide,by omega,by omega,height,by omega⟩)))
  by_cases low : h ≤ 7
  · exact .inr (.inr (.inr ⟨rfl,by omega⟩))
  by_cases high : h = 15
  · exact .inl (.inr ⟨rfl,.inr (.inr ⟨high,lo⟩)⟩)
  have hs : start 6 h ≤ 298 := by
    have left : 8 ≤ h := by omega
    have right : h ≤ 14 := by omega
    interval_cases h <;> decide
  exact .inl (.inl (.inr (.inr ⟨by decide,by decide,by omega,by omega,height,by omega⟩)))

end
end Conjectures.Erdos272.Middle.SmallHeight
