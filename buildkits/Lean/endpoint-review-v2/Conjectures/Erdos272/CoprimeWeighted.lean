module

public import Conjectures.Erdos272.CoprimeApply
public import Conjectures.Erdos272.CoprimeChecked
public import Conjectures.Erdos272.OnceBalance
public import Conjectures.Erdos272.ReduceDominantWeighted

/-! The weighted reserve estimate below 575 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {l r m : ℕ} {V : Pool}

theorem mixedPlane (hu : n ≤ 574) (hd : 1 ≤ d) : MixedEstimate n d 1350 := by
  intro V G α p q β l r hg hw h hb hp
  have hf : Frame V G α p q β l r := ⟨h,hg,hp⟩
  have h1 := (Nat.le_div_iff_mul_le hd).mpr hw.le
  have h2 : β ≤ ↑(n/d) := by
    have := h.pos
    have := h.lower
    have := h.middle
    have := h.upper
    have h3 : (β.toNat * d) ≤ n := by
      have hh : β = (β.toNat : ℤ) := by omega
      rw [hh] at hb
      exact_mod_cast hb.le
    have h4 := (Nat.le_div_iff_mul_le hd).mpr h3
    omega
  have hd' := Nat.div_le_self n d
  exact Plane.extreme_payment hf Plane.checked Plane.elig21 (by omega) (by omega) (by norm_num)

variable {F : Family} {c : ℤ} {b k : ℕ}

def planeTotal (k : ℕ) := ∑ _d ∈ Icc 1 k, 1350

theorem planeTotal_eq (k : ℕ) : planeTotal k = 1350*k := by
  simp [planeTotal,Nat.card_Icc,mul_comm]

theorem weightedPlane (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hn : 244 ≤ n) (hu : n ≤ 574) (ht : k ≤ 12) (hL : Limited F c k) :
    20*(crooked (through F c)).card + 21*(regular F).card ≤
      20*(n-1).choose 2 + 11*n + planeTotal k := by
  obtain ⟨u,hpure,hs⟩ := exists_pure_tight (n:=n)
  have h1 := allocate_both (fee := fun _ => 1350) hf hb hc ht (by omega)
    hL hpure
    (fun _ hd => mixedPlane hu (mem_Icc.mp hd).1)
    (fun _ _ hf' hb' hc' => Once.balance hf' hb' hc' (by omega) ht)
  unfold source at h1
  unfold planeTotal
  omega

end ReserveGrid

end
end Conjectures.Erdos272

