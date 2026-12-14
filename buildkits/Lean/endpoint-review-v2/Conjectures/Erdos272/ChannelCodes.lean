module

public import Conjectures.Erdos272.ChannelScale

/-! Sparse rational multipliers for the finite slot inequalities. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace PairRay.Channel
open scoped Classical
open ShortBound
variable {x y z : ℤ} {n m t d u v p q g r : ℕ} {S T W : Block} {F G : Family} {b : Bool}


structure Entry where
  u : ℕ
  p : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def value (entries : List Entry) (i : Slot) (read : Entry → ℕ) : ℕ :=
  match entries with
  | [] => 0
  | e::es => if i.1=e.u ∧ i.2=e.p then read e else value es i read

def book (k : ℕ) (entries : List Entry) (cuts : List Cut) : Plan :=
  ⟨k,fun i => value entries i Entry.a,fun i => value entries i Entry.b,
   fun i => value entries i Entry.c,cuts⟩

def strip (w : ℕ) (L : List Slot) (R : List ℕ) : Cut :=
  ⟨w,L.toFinset,R.toFinset⟩

end PairRay.Channel

end
end Conjectures.Erdos272
