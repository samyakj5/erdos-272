module

public import Conjectures.Erdos272.GulfBridgePer


/-! Selecting a simultaneous or separate bound for the innermost columns. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.GulfBridgeCode
open Spark
variable {n N M k H s d j u Δ lo hi L C P Q v t r g w X Y b q A B a code : ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " <ₙ " => Nat.blt
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def exactPair (N M k H s Δ d lo hi u v C y a : ℕ) :=
  let w := width N u k s Δ M d lo hi
  jointly N d s y (sm w y) (sm (fun j => w (j+ₙ1)) (y-ₙ1)) (fee N k s H d v)
    (C+ₙcolumn N M k s Δ d lo hi u v) (disc N k s d lo) a
def exactSingle (N M k H s Δ d lo hi u v P : ℕ) :=
  let w := width N u k s Δ M d lo hi
  let E := bif 1 <ₙ v then label N u k s Δ M d lo hi 1 else 0
  P+ₙacross N d s E (fee N k s H d v) v (sm w v)
    (sm (fun j => w (j+ₙ1)) (v-ₙ1)) (sm (fun j => w (j+ₙ2)) (v-ₙ2))


variable {pr : ℕ × ℕ}

theorem joint_hi (hp : P ≤ Q) :
    jointly N d s v b q g P L a ≤ jointly N d s v b q g Q L a := by
  simp only [jointly, high_eq]
  exact max_le_max le_rfl (Nat.add_le_add_right hp _)

theorem exact_hi (hp : P ≤ Q) :
    exactPair N M k H s Δ d lo hi u v P j a ≤
      exactPair N M k H s Δ d lo hi u v Q j a :=
  joint_hi (Nat.add_le_add_right hp _)

theorem first (hv : rateV k s d M Δ lo ≤ 14) (hp : pr.2 ≤ C) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      exactPair N M k H s Δ d lo hi u (rateV k s d M Δ lo) C (rateV k s d M Δ lo) 0 := by
  refine (joined hv).trans (le_trans ?_ (exact_hi hp))
  simp only [together, Spark.choose, low_eq]
  split
  · exact le_rfl
  exact Nat.min_le_left ..

theorem second (hv : rateV k s d M Δ lo ≤ 14) (hv' : 2 < rateV k s d M Δ lo) (hp : pr.2 ≤ C) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      exactPair N M k H s Δ d lo hi u (rateV k s d M Δ lo) C (low (rateV k s d M Δ lo) 2) 1 := by
  refine (joined hv).trans (le_trans ?_ (exact_hi hp))
  simp only [together, Spark.choose, Nat.ble_eq, ite_eq_right (not_le.mpr hv'), low_eq, exactPair]
  exact Nat.min_le_right ..

theorem single (hv : rateV k s d M Δ lo ≤ 14) (hd : 0 < d) (hp : pr.1 ≤ P) :
    (payStep N M k H s Δ d lo hi u pr).1 ≤
      exactSingle N M k H s Δ d lo hi u (rateV k s d M Δ lo) P := by
  refine local_basic.trans (Nat.add_le_add hp ?_)
  simp only [basic, Spark.choose, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, low_eq,
    ite_eq_right (show ¬ (d=0 ∨ 14 < rateV k s d M Δ lo) by omega)]
  exact Nat.min_le_right ..

end ShortBound.GulfBridgeCode
end
end Conjectures.Erdos272

