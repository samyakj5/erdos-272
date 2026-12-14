module

public import Conjectures.Erdos272.ChannelPrice317T3
public import Conjectures.Erdos272.ChannelPrice317T4
public import Conjectures.Erdos272.LagoonFees

/-! Combined partner prices on boards up to 317. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}

def base317 : ℕ → ℕ
  | 2 => 3
  | 3 => 8
  | 4 => 16
  | 5 => 26
  | 6 => 33
  | 7 => 41
  | 8 => 48
  | _ => 0

def excess317 : ℕ → ℕ
  | 2 => 24
  | 3 => 48
  | 4 => 56
  | 5 => 116
  | 6 => 144
  | 7 => 142
  | 8 => 162
  | _ => 0

theorem channel317 {n t : ℕ} (hM : n ≤ 317) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (base317 t) (excess317 t) := by
  interval_cases t
  · exact fees368t2bound (by omega)
  · exact fees317t3bound hM
  · exact fees317t4bound hM
  · exact fees368t5bound (by omega)
  · exact fees368t6bound (by omega)
  · exact fees368t7bound (by omega)
  · exact fees368t8bound (by omega)

noncomputable def rates317 {n t : ℕ} (hM : n ≤ 317) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Ridge.Price n t (base317 t) (excess317 t) where
  fee := fee n t
  pair := fun {_ _ _ _ _} hf hb hs hx hy he hd => hitPair hf hb hs hx hy he hd
  sum := channel317 hM ht ht'

end PairRay.Channel

end
end Conjectures.Erdos272
