module

public import Conjectures.Erdos272.ShortSound
public import Conjectures.Erdos272.ShortBands
public import Conjectures.Erdos272.Centre

/-! The complete short-avoider estimate for every board starting at 5,000. -/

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

theorem rows_cover {rows : List Row} (he : validates k H Δ rows = true)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) :
    ∃ m low t r, rowOK k H m low t r = true ∧
      deficit n A * unit ≤ 4*m*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit := by
  induction rows generalizing Δ with
  | nil => simp [validates] at he
  | cons row rs ih =>
    rcases row with ⟨j,t,r⟩
    simp only [validates,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
    by_cases h : 4*j*n^2 ≤ deficit n A*unit
    · exact ⟨Δ,j,t,r,he.1,hu,h⟩
    exact ih (he.2.resolve_left (by rintro rfl; simp at h)) (le_of_not_ge h)

theorem ceiling_delta (hn : 5000 ≤ n) (A : Family) :
    deficit n A*unit ≤ 4*251000*n^2 := by
  apply (Nat.mul_le_mul_right unit (show deficit n A ≤ (n+1)^2 from Nat.sub_le ..)).trans
  unfold unit
  nlinarith only [hn,Nat.mul_le_mul_right n hn]

theorem Limits.band (l : Limits n h A G a) (hn : 5000 ≤ n) (hs : 25*h ≤ n)
    (hk : k ≤ h) (hh : upper h H) {rows : List Row} (he : validates k H 251000 rows = true) :
    4*(h*n+G.card)*unit ≤ 4*cap*n^2 + deficit n A*unit := by
  obtain ⟨m,j,t,r,ho,hu,hl⟩ := rows_cover he (ceiling_delta hn A)
  have hg := l.one_row hn hu hk hh ho
  have hr := root_bound hn hh hs
  have he' : target H j + rootRate H = cap + j :=
    Nat.sub_add_cancel (by unfold cap; have := root_le H; omega)
  nlinarith only [hg,Nat.mul_le_mul_right n hr,hl,congrArg (fun b : ℕ => b*n^2) he']

theorem Limits.covered (l : Limits n h A G a) (hn : 5000 ≤ n) (hs : 25*h ≤ n) (hh : 2 ≤ h) :
    4*(h*n+G.card)*unit ≤ 4*cap*n^2 + deficit n A*unit := by
  by_cases h2 : h ≤ 19
  · obtain ⟨v,hv⟩ := band2
    exact l.band hn hs (by omega) (Or.inl h2) hv
  by_cases h20 : h ≤ 25
  · obtain ⟨v,hv⟩ := band20
    exact l.band hn hs (by omega) (Or.inl h20) hv
  by_cases h26 : h ≤ 29
  · obtain ⟨v,hv⟩ := band26
    exact l.band hn hs (by omega) (Or.inl h26) hv
  by_cases h30 : h ≤ 32
  · obtain ⟨v,hv⟩ := band30
    exact l.band hn hs (by omega) (Or.inl h30) hv
  by_cases h33 : h ≤ 35
  · obtain ⟨v,hv⟩ := band33
    exact l.band hn hs (by omega) (Or.inl h33) hv
  by_cases h36 : h ≤ 37
  · obtain ⟨v,hv⟩ := band36
    exact l.band hn hs (by omega) (Or.inl h36) hv
  by_cases h38 : h ≤ 39
  · obtain ⟨v,hv⟩ := band38
    exact l.band hn hs (by omega) (Or.inl h38) hv
  by_cases h40 : h ≤ 41
  · obtain ⟨v,hv⟩ := band40
    exact l.band hn hs (by omega) (Or.inl h40) hv
  by_cases h42 : h ≤ 43
  · obtain ⟨v,hv⟩ := band42
    exact l.band hn hs (by omega) (Or.inl h42) hv
  by_cases h44 : h ≤ 46
  · obtain ⟨v,hv⟩ := band44
    exact l.band hn hs (by omega) (Or.inl h44) hv
  by_cases h47 : h ≤ 50
  · obtain ⟨v,hv⟩ := band47
    exact l.band hn hs (by omega) (Or.inl h47) hv
  by_cases h51 : h ≤ 55
  · obtain ⟨v,hv⟩ := band51
    exact l.band hn hs (by omega) (Or.inl h51) hv
  by_cases h56 : h ≤ 63
  · obtain ⟨v,hv⟩ := band56
    exact l.band hn hs (by omega) (Or.inl h56) hv
  by_cases h64 : h ≤ 74
  · obtain ⟨v,hv⟩ := band64
    exact l.band hn hs (by omega) (Or.inl h64) hv
  by_cases h75 : h ≤ 89
  · obtain ⟨v,hv⟩ := band75
    exact l.band hn hs (by omega) (Or.inl h75) hv
  by_cases h90 : h ≤ 111
  · obtain ⟨v,hv⟩ := band90
    exact l.band hn hs (by omega) (Or.inl h90) hv
  by_cases h112 : h ≤ 144
  · obtain ⟨v,hv⟩ := band112
    exact l.band hn hs (by omega) (Or.inl h112) hv
  by_cases h145 : h ≤ 179
  · obtain ⟨v,hv⟩ := band145
    exact l.band hn hs (by omega) (Or.inl h145) hv
  by_cases h180 : h ≤ 219
  · obtain ⟨v,hv⟩ := band180
    exact l.band hn hs (by omega) (Or.inl h180) hv
  obtain ⟨v,hv⟩ := band220
  exact l.band hn hs (by omega) (Or.inr rfl) hv

theorem Limits.small (l : Limits n h A G a) (hn : 5000 ≤ n) (hs : 25*h ≤ n) (hh : 2 ≤ h)
    (ha : 4000*m+1000*deficit n A ≤ 1650*n^2) :
    2*n + m + h*n + G.card ≤ n.choose 2 + 1 + (n-1)/4 := by
  have hc := l.covered hn hs hh
  unfold cap unit at hc
  have he := sq_base n
  unfold base at he
  have ht := Nat.mul_le_mul_right n hn
  rw [← sq] at ht
  omega

end ShortBound

end
end Conjectures.Erdos272
