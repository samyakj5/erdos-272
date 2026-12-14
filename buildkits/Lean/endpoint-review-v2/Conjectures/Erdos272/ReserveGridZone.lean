module

public import Conjectures.Erdos272.ReserveGridTable

/-! Counting one residue class about the centre. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {B : Finset ℕ} {n i j k : ℕ} {c : ℤ}

def zone (n : ℕ) (c : ℤ) (d : ℕ) : Block :=
  ((board n).erase c).filter fun x => (d:ℤ) ∣ x-c

theorem leg_eq (n : ℕ) (c : ℤ) (h : Nat.Coprime i j) :
    leg n c i j = zone n c (i*j) := by
  ext x
  simp only [leg,zone,mem_filter,Int.natCast_dvd]
  exact and_congr_right fun _ =>
    ⟨fun e => h.mul_dvd_of_dvd_of_dvd e.1 e.2,
      fun e => ⟨dvd_of_mul_right_dvd e,dvd_of_mul_left_dvd e⟩⟩

theorem zone_size (hc : c ∈ board n) (hd : 0 < d) :
    (zone n c d).card = (c-1).toNat/d + ((n:ℤ)-c).toNat/d := by
  let l := (c-1).toNat
  let r := ((n:ℤ)-c).toNat
  have hc' := mem_board.mp hc
  have hl : (l:ℤ) = c-1 := by unfold l; omega
  have hr : (r:ℤ) = n-c := by unfold r; omega
  change (zone n c d).card = l/d + r/d
  apply le_antisymm
  · refine le_trans ?_ (mults_le hd)
    apply count_inj (fun x => x-c)
    · intro x hx
      obtain ⟨hx,hdiv⟩ := mem_filter.mp hx
      obtain ⟨hn,hx⟩ := mem_erase.mp hx
      have := mem_board.mp hx
      exact mem_filter.mpr ⟨mem_marks.mpr (by omega),hdiv⟩
    exact fun _ _ _ _ he => sub_left_inj.mp he
  rw [← marks_card]
  apply count_inj (pix c d)
  · intro y hy
    obtain ⟨hn,yl,yr⟩ := mem_marks.mp hy
    have he : pix c d y ≠ c := by
      exact fun h => hn (pix_inj _ hd (h.trans (pix_zero c d).symm))
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨he,mem_board.mpr ?_⟩,?_⟩
    · have hl' : (d:ℤ)*((l/d : ℕ):ℤ) ≤ l := by exact_mod_cast Nat.mul_div_le l d
      have hr' : (d:ℤ)*((r/d : ℕ):ℤ) ≤ r := by exact_mod_cast Nat.mul_div_le r d
      unfold pix
      constructor <;> nlinarith
    · unfold pix
      simp
  exact fun _ _ _ _ he => pix_inj _ hd he

theorem zone_raw (hc : c ∈ board n) (hd : 0 < d) :
    d * (zone n c d).card ≤ n-1 ∧ n-1 ≤ d * ((zone n c d).card + 2) := by
  rw [zone_size hc hd]
  let l := (c-1).toNat
  let r := ((n:ℤ)-c).toNat
  have he : n-1 = l+r := by
    have := mem_board.mp hc
    unfold l r
    omega
  rw [he]
  constructor
  · rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le ..) (Nat.mul_div_le ..)
  · have h := Nat.add_le_add (Nat.lt_mul_div_succ l hd).le (Nat.lt_mul_div_succ r hd).le
    rw [← Nat.mul_add, show l/d+1+(r/d+1) = l/d+r/d+2 by omega] at h
    exact h

theorem scale_bounds {N w : ℕ} (hf : d ∣ denom)
    (h : d*w ≤ N ∧ N ≤ d*(w+2)) :
    denom*w ≤ unit d*N ∧ unit d*N ≤ denom*(w+2) := by
  have h1 := Nat.mul_le_mul_left (unit d) h.1
  have h2 := Nat.mul_le_mul_left (unit d) h.2
  rw [← Nat.mul_assoc,unit_mul hf] at h1 h2
  exact ⟨h1,h2⟩

theorem zone_bounds (hc : c ∈ board n) (hd : d ∣ denom) :
    denom*(zone n c d).card ≤ unit d*(n-1) ∧
    unit d*(n-1) ≤ denom*((zone n c d).card+2) :=
  scale_bounds hd (zone_raw hc (Nat.pos_of_dvd_of_pos hd (by decide)))

theorem Allowed.leg_bound (h : Allowed B) (hc : c ∈ board n) (hi : i ∈ B)
    (hj : j ∈ B) (hne : i ≠ j) :
    denom*(leg n c i j).card ≤ unit (i*j)*(n-1) := by
  have co := h.coprime i hi j hj hne
  rw [leg_eq n c co]
  exact (zone_bounds hc (co.mul_dvd_of_dvd_of_dvd (choice_factor _ (h.small hi))
    (choice_factor _ (h.small hj)))).1

end ReserveGrid

end
end Conjectures.Erdos272
