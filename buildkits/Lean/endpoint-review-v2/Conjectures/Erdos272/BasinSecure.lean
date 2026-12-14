module

public import Conjectures.Erdos272.BasinZone
public import Conjectures.Erdos272.BasinRoom
public import Conjectures.Erdos272.BasinArch

/-! Turn a numerical expansion estimate into a certificate for the longer visibility threshold. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Basin
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


abbrev Valid (Δ α β u : ℕ) : Prop :=
  u=0 ∨ α ≤ β ∧ β+2500 ≤ u ∧ u ≤ unit ∧
    4*Δ*unit < (u-2500)^2+2*(unit-(u-2500))*α

abbrev suitable (N u s d : ℕ) := 0 < u ∧ 2*(s+1)*d*unit ≤ (unit-u)*N

abbrev eligible (N k s d u : ℕ) := 3*s+3 ≤ k ∧ suitable N u s d

abbrev secured (N M k s d β u : ℕ) :=
  eligible N k s d u ∧ β*M < (k-2*s-2)*d*unit

theorem gap (h : Atlas n A a) (haveN : 400 ≤ N) (hn : N ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A α β) (hr : Valid Δ α β u) (hw : suitable N u s d) :
    ∃ r, (s+1)*d ≤ r ∧ n*unit ≤ u*n + 2*r*unit ∧ Pine.Gap A r := by
  have ho : Room Δ α β u := hr.resolve_left hw.1.ne'
  obtain ⟨r,_,hr,hg'⟩ := push h (haveN.trans hn) hu hb ho
  have hrd : (s+1)*d ≤ r := by
    have hstep := hw.2.trans (Nat.mul_le_mul_left _ hn)
    have hs' := Nat.sub_add_cancel ho.2.2.1
    apply mul_cancel (show 0 < 2*unit by decide)
    nlinarith only [hr,hstep,congrArg (fun v => v*n) hs']
  exact ⟨r,hrd,hr,hg'⟩

theorem budget (h : Atlas n A a) (haveN : 400 ≤ N) (hn : N ≤ n) (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A α β) (hr : Valid Δ α β u) (hw : eligible N k s d u) :
    Budget k s d A a := by
  obtain ⟨r,hrd,_,hg⟩ := gap h haveN hn hu hb hr hw.2
  exact ⟨hw.1,Wide.of_gap h hg hrd⟩

theorem safe (h : Atlas n A a) (haveN : 400 ≤ N) (hn : N ≤ n) (hm : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2)
    (hb : Pine.Band n A α β) (hr : Valid Δ α β u) (hw : secured N M k s d β u) :
    Safe n k s d A a :=
  ⟨(budget h haveN hn hu hb hr hw.1).2,hw.1.1,
    Nat.lt_of_mul_lt_mul_right ((hb.high.trans (Nat.mul_le_mul_left _ hm)).trans_lt hw.2)⟩

def extent (N M k s d β u j : ℕ) :=
  if secured N M k s d β u then
    if j = 0 then k-s-2
    else max (Spur.extent k s j) (min (N/d) ((j+1)*(k-s-1)-2))
  else Spur.extent k s j

theorem improved (l : Data n k A G a) (h : Batch n k s d Z F) (hf : F ⊆ G)
    (hsafe : Safe n k s d A a) (hr : z ∈ region A)
    (hm : j < (fans (column F d x) z).card) :
    ((j+1)*(k-s-1)-2)*d ≤ (away n A z).card := by
  have he := (Nat.mul_le_mul_right (k-s-1) hm).trans (area l h hf hsafe hr x)
  have h₁ := uncovered_tails ((stripe_grid n d x).sub inter_subset_left) h.step_pos
    (inter_subset_right (s₁:=stripe n d x) (s₂:=away n A z)) (fun _ hi => l.atlas.line hi)
  have hh := (Nat.mul_le_mul_right d he).trans h₁
  rw [Nat.sub_mul]
  exact Nat.sub_le_iff_le_add.mpr hh

theorem repeated (l : Data n k A G a) (h : Batch n k s d (zone n k s d A a) F)
    (hf : F ⊆ G) (hs : 0 < s) (haveN : 400 ≤ N) (hn : N ≤ n) (hM : n ≤ M)
    (hu : deficit n A*unit ≤ 4*Δ*n^2) (hb : Pine.Band n A α β) (hr : Valid Δ α β u)
    (hm : j < (fans (column F d x) z).card) :
    z ∈ Holes.allowed n A (extent N M k s d β u j*d) := by
  have hold := Spur.repeated (x:=x) hs l h hf hm
  unfold extent
  split
  case isFalse => exact hold
  next hw =>
    have hs' := safe l.atlas haveN hn hM hu hb hr hw
    split
    next =>
      obtain ⟨S,hS⟩ := card_pos.mp (Nat.zero_lt_of_lt hm)
      exact safe_sub hs' (h.labels (column_sub _ _ _ (mem_filter.mp hS).1) (mem_filter.mp hS).2)
    obtain ⟨hz,ho⟩ := mem_allowed.mp hold
    refine mem_allowed.mpr ⟨hz,?_⟩
    rw [max_mul_of_nonneg _ _ (Nat.zero_le _),min_mul_of_nonneg _ _ (Nat.zero_le _)]
    apply max_le ho
    by_cases hz' : z ∈ region A
    · exact (min_le_right ..).trans (improved l h hf hs' hz' hm)
    exact (min_le_left ..).trans (((Nat.div_mul_le_self N d).trans hn).trans
      (all_hidden (mem_sdiff.mpr ⟨hz,hz'⟩)))

end ShortBound.Basin

end
end Conjectures.Erdos272
