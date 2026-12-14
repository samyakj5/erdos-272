module

public import Conjectures.Erdos272.LedgeRange

/-! A witness point sees both core steps. Only one exceptional start per parity is needed. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Ledge
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Hit (Base)
open Atoll (nearHead)

theorem Run.side_batch (r : Run n k s d G) (hl : 3*s+2 ≤ k) (hp : 0 < e) :
    Batch n k s e (board n) (side G e) :=
  r.batch hl hp (filter_subset ..) (fun _ hh => (mem_filter.mp hh).2)

theorem Run.two_fan (r : Run n k s d G) (hl : 3*s+2 ≤ k) (hb : Base G H) (z : ℤ) :
    (fans G z).card ≤ 4*H := by
  have hm (e) (hp : 0 < e) : (fans (side G e) z).card ≤ 2*H :=
    Hit.witness_fan (r.side_batch hl hp) (hb.sub (filter_subset ..)) z
  rw [show 4*H=2*H+2*H by omega]
  apply le_trans _ (Nat.add_le_add (hm d r.pos) (hm (2*d) (by have := r.pos; omega)))
  apply count_union
  intro S hs
  obtain ⟨hs,hz⟩ := mem_filter.mp hs
  rcases r.tracks hs with h|h
  · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h⟩,hz⟩)
  exact .inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,h⟩,hz⟩)

def unusual (s : ℕ) (z : ℤ) (S : Block) :=
  pitch S = 2 ∧ nearHead 2 s z S

theorem Run.few (r : Run n k s 1 G) (hl : 3*s+2 ≤ k) (z : ℤ) :
    ((fans G z).filter (unusual s z)).card ≤ 2 := by
  have b := r.side_batch hl (by decide : 0 < 2)
  rw [show 2=(Ico (0:ℤ) 2).card by decide]
  apply count_inj (fun S => lo (core S) % 2)
  · exact fun _ _ => mem_Ico.mpr (by omega)
  intro S hs T ht he
  obtain ⟨hs,hs',hz⟩ := mem_filter.mp hs
  obtain ⟨hs,h₁⟩ := mem_filter.mp hs
  obtain ⟨ht,ht',hz'⟩ := mem_filter.mp ht
  obtain ⟨ht,h₂⟩ := mem_filter.mp ht
  exact Atoll.head_unique b (mem_filter.mpr ⟨hs,hs'⟩) (mem_filter.mpr ⟨ht,ht'⟩)
    h₁ h₂ (by omega) hz hz'

theorem Run.regular (r : Run n k s 1 G) (hl : 3*s+2 ≤ k)
    (hs : S ∈ G) (ht : T ∈ G) (hx : supports 1 x S) (hx' : supports 1 x T)
    (hz : z ∈ fringe S) (hz' : z ∈ fringe T)
    (hs' : ¬unusual s z S) (ht' : ¬unusual s z T) : S=T := by
  by_contra hne
  obtain h|h := r.conflict hs ht hne hx hx' hz hz'
  case inr => omega
  have b := r.side_batch hl (by decide : 0 < 2)
  have hs₀ : S ∈ side G 2 := mem_filter.mpr ⟨hs,h.1⟩
  have ht₀ : T ∈ side G 2 := mem_filter.mpr ⟨ht,h.2.1⟩
  have small {P} (hP : P ∈ side G 2) (hx : supports 1 x P) (hn : ¬unusual s z P) :
      x ∈ Atoll.fine 2 s z P := by
    have hn' : ¬nearHead 2 s z P := fun h => hn ⟨(mem_filter.mp hP).2,h⟩
    rw [Atoll.fine,ite_eq_right (fun hh => hn' hh.2)]
    exact mem_trim.mpr ⟨hx.1,by have := lo_le hx.2; omega⟩
  rcases le_total (lo (core S)) (lo (core T)) with he|he
  · exact hne (Atoll.preserve b hs₀ ht₀ hz hz' he hx.1 (small ht₀ hx' ht'))
  exact Ne.symm hne (Atoll.preserve b ht₀ hs₀ hz' hz he hx'.1 (small hs₀ hx hs'))

theorem Run.orient (r : Run n k s 1 G) (hs : S ∈ G) (hx : x ∈ core S) :
    supports 1 x S ∨ supports 1 (x+2) S := by
  have h := r.line hs
  have hh := h.width
  have hw := mul_le_mul_of_nonneg_right
    (show (3:ℤ) ≤ ((core S).card:ℤ)-1 by have := r.size hs; omega)
    (Int.natCast_nonneg (pitch S))
  have hp := lo_le hx
  have hq := le_hi hx
  simp only [supports,h.mem_iff hx]
  rcases r.tracks hs with he|he <;> rw [he] at hh hw ⊢ <;> norm_num <;> omega


theorem Run.strong_fan (r : Run n k s 1 G) (hl : 3*s+2 ≤ k) (hb : Base G H) (z : ℤ) :
    (fans G z).card ≤ 2*H+2 := by
  let F := (fans G z).filter fun S => ¬unusual s z S
  have h₁ (x : ℤ) : (touchAt F 1 x).card ≤ 1 := by
    apply card_le_one.mpr
    intro S hs T ht
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    obtain ⟨hs,hz⟩ := mem_filter.mp hs
    obtain ⟨ht,hx'⟩ := mem_filter.mp ht
    obtain ⟨ht,hn'⟩ := mem_filter.mp ht
    obtain ⟨ht,hz'⟩ := mem_filter.mp ht
    exact r.regular hl hs ht hx hx' hz hz' hn hn'
  have h₂ (x : ℤ) : (here F core x).card ≤ 2 := by
    apply le_trans _ (Nat.add_le_add (h₁ x) (h₁ (x+2)))
    apply count_union
    intro S hs
    obtain ⟨hs,hx⟩ := mem_filter.mp hs
    rcases r.orient (mem_filter.mp (mem_filter.mp hs).1).1 hx with hl|hl
    · exact .inl (mem_filter.mpr ⟨hs,hl⟩)
    exact .inr (mem_filter.mpr ⟨hs,hl⟩)
  obtain ⟨D,hd,hh⟩ := hb
  have hm : F.card ≤ 2*H := by
    rw [mul_comm]
    apply le_trans _ (Nat.mul_le_mul_right 2 hd)
    apply count_cover_le (here F core) _ 2 (fun x _ => h₂ x)
    intro S hs
    obtain ⟨x,hx,hx'⟩ := hh S (mem_filter.mp (mem_filter.mp hs).1).1
    exact ⟨x,hx,mem_filter.mpr ⟨hs,hx'⟩⟩
  have h₃ := card_filter_add_card_filter_not (s:=fans G z) (p:=unusual s z)
  change _ + F.card = _ at h₃
  have := r.few hl z
  omega

def base (d H : ℕ) := if d=1 then 2*H+2 else 4*H

theorem Run.base_fan (r : Run n k s d G) (hl : 3*s+2 ≤ k) (hb : Base G H) (z : ℤ) :
    (fans G z).card ≤ base d H := by
  unfold base
  split
  next h => subst d; exact r.strong_fan hl hb z
  exact r.two_fan hl hb z

end ShortBound.Ledge

end
end Conjectures.Erdos272
