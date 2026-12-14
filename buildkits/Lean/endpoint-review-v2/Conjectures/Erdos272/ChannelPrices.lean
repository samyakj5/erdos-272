module

public import Conjectures.Erdos272.ChannelPrice368T2
public import Conjectures.Erdos272.ChannelPrice368T3
public import Conjectures.Erdos272.ChannelPrice368T4
public import Conjectures.Erdos272.ChannelPrice368T5
public import Conjectures.Erdos272.ChannelPrice368T6
public import Conjectures.Erdos272.ChannelPrice368T7
public import Conjectures.Erdos272.ChannelPrice368T8

/-! Combined partner prices on boards up to 368. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}

def channelBase : ℕ → ℕ
  | 2 => 3
  | 3 => 11
  | 4 => 19
  | 5 => 26
  | 6 => 33
  | 7 => 41
  | 8 => 48
  | _ => 0

def channelExcess : ℕ → ℕ
  | 2 => 24
  | 3 => 34
  | 4 => 62
  | 5 => 116
  | 6 => 144
  | 7 => 142
  | 8 => 162
  | _ => 0

theorem channel368 {n t : ℕ} (hM : n ≤ 368) (ht : 2 ≤ t) (ht' : t ≤ 8) :
    Discount n t (channelBase t) (channelExcess t) := by
  interval_cases t
  · exact fees368t2bound hM
  · exact fees368t3bound hM
  · exact fees368t4bound hM
  · exact fees368t5bound hM
  · exact fees368t6bound hM
  · exact fees368t7bound hM
  · exact fees368t8bound hM

end PairRay.Channel

end
end Conjectures.Erdos272
