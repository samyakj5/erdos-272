module

public import Conjectures.Erdos272.DescentExact
public import Conjectures.Erdos272.DescentArmPair

/-! Kernel arithmetic for the occupied-ray charge. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.DescentArm
open scoped Classical

variable {x y z : ℤ} {d e g r p q u v t n m i j : ℕ} {S T B A W : Block} {F G : Family} {b : Bool}

variable {M L L' : ℕ}

def tally (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tally w j + (if w.gcd (j+1) = 1 then 0 else 1)

theorem tally_eq (w t : ℕ) : tally w t = debt t w := by
  have hm (j : ℕ) : tally w j = ∑ i ∈ Icc 1 j, if ¬w.Coprime i then 1 else 0 := by
    induction j with
    | zero => simp [tally]
    | succ j ih =>
      rw [sum_Icc_succ_top (by omega),tally,ih]
      simp [Nat.Coprime]
  rw [hm,sum_boole]
  rfl

def pay (t L g d p : ℕ) :=
  let r := d*p
  if pick r = p then min (SharpClip.limit t p L d) (2*tally (g/r) t)
  else SharpClip.limit t p L d

def bill (t L g u : ℕ) := weigh (pay t L g (g/u)) (profile u)
def benefit (t L g u : ℕ) :=
  if u%2=0 then phi (profile (u/2)) - bill t L g (u/2) else 0
def amount (t L g u : ℕ) :=
  max (missingFee t (weigh (fun _ => 1) (profile u)) - benefit t L g u)
    (bill t L g u - phi (profile u))

def estimate (M t g : ℕ) := addDivs (amount t (M-g) g) (profile g) 1

theorem bill_eq (hu : 0 < u) : bill t L g u = cost t L g u := by
  rw [bill,(exact_profile hu).weigh_eq,cost]
  apply sum_congr rfl
  intro p _
  simp only [pay,price,tally_eq]

theorem amount_eq (hu : 0 < u) : amount t L g u = charge t L g u := by
  have hc : benefit t L g u = credit t L g u := by
    simp only [benefit,credit,Nat.dvd_iff_mod_eq_zero]
    split
    · have hp : 0 < u/2 := by omega
      rw [spare,(exact_profile hp).phi_eq,bill_eq hp]
    rfl
  rw [amount,charge,(exact_profile hu).wt_eq,hc,bill_eq hu,(exact_profile hu).phi_eq]

theorem cost_mono (hl : L ≤ L') (t g u : ℕ) : cost t L g u ≤ cost t L' g u := by
  apply sum_le_sum
  intro p _
  have ht : SharpClip.limit t p L (g/u) ≤ SharpClip.limit t p L' (g/u) :=
    min_le_min le_rfl (Nat.div_le_div_right hl)
  unfold price
  dsimp only
  split
  · exact min_le_min ht le_rfl
  exact ht

theorem charge_mono (hl : L ≤ L') (t g u : ℕ) : charge t L g u ≤ charge t L' g u := by
  have hc : credit t L' g u ≤ credit t L g u := by
    unfold credit
    split
    · exact Nat.sub_le_sub_left (cost_mono hl t g (u/2)) _
    exact le_rfl
  exact max_le_max (Nat.sub_le_sub_left hc _) (Nat.sub_le_sub_right (cost_mono hl t g u) _)

theorem estimate_bound (hg : 0 < g) (hn : n ≤ M) : total t (n-g) g ≤ estimate M t g := by
  apply le_trans _ ((exact_profile hg).sum_le (amount t (M-g) g) 1)
  apply sum_le_sum
  intro u hu
  rw [one_mul,amount_eq (Nat.pos_of_mem_divisors hu)]
  exact charge_mono (Nat.sub_le_sub_right hn _) _ _ _

end PairRay.DescentArm
end
end Conjectures.Erdos272
