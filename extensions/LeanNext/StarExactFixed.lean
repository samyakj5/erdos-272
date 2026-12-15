module

public import LeanNext.StarExactSpan
public import LeanNext.FixedBlocked

/-!
paper/tex/pairs.tex, Proposition pairs-pre and (eq:pairs-budget).
Keep the actual list of obstruction moduli through the fixed charge.
The generator checks the divisibility of the product and coprimality
at every extension. Omitting the prime-power condition only enlarges
the list of cases. Each blocked divisor is still charged just once.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExactFixed
open Finset ReserveGrid PairBlockers StarLeaves
open StarNegative (low upper)
open FixedNumbers (upto upto_ok)
open FixedBlocked (overlaps triples filter_last)
open scoped BigOperators Classical
noncomputable section

variable {n m g A u i j k : ℕ} {B : Finset ℕ} {L : List ℕ} {f : List ℕ → Bool}

def value (quota overlap zones : ℕ) : ℤ :=
  100*(quota : ℤ) + 50*((overlap : ℤ) - zones)

/-- Signed upper bound for 100 times quota minus the reserved pool.
The functions low and upper return twice the respective pair counts. -/
def net (n : ℕ) : List ℕ → ℤ
  | [i] => value 0 0 (low n i)
  | [i,j] => value 0 (upper n (i*j)) (low n i + low n j)
  | [i,j,k] => value ((n-1)/(i*k) * ((n-1)/(j*k)))
      (upper n (i*j) + upper n (i*k) + upper n (j*k)) (low n i + low n j + low n k)
  | _ => value 0 0 0

def fee (n m g A u : ℕ) (L : List ℕ) : ℤ :=
  net n L + (u:ℤ) * StarExactSpan.amount n m g A L

private def pool (n : ℕ) (B : Finset ℕ) :=
  value (triples n B) (overlaps n B) (∑ i ∈ B, low n i)

private theorem fixed (dom : StarLow.Domain n m g A B)
    (eq : L.toFinset = B) (cost : net n L = pool n B) :
    StarLow.Fixed n m g A u B (fee n m g A u L) := by
  intro c x y z h len _
  have lower := FixedBlocked.pair_cost h.point dom.candidates
  have quota := FixedBlocked.triple_cost h.point dom.candidates
  have marked := StarExactSpan.marked_bound h len L z
  rw [eq] at marked
  have cost' := Int.ofNat_le.mpr (Nat.mul_le_mul_left u
    ((min_le_right (PairBlockers.blockedCap n m B) (markedCost n m g x y z B)).trans marked))
  rw [Nat.cast_mul,Nat.cast_mul] at cost'
  rw [fee,cost,pool,value,markedOverhead]
  omega

def checkK (g : ℕ) (f : List ℕ → Bool) (i j k : ℕ) : Bool :=
  if i*j*k ∣ g ∧ Nat.gcd i k = 1 ∧ Nat.gcd j k = 1 then f [i,j,k] else true

def checkJ (t g : ℕ) (f : List ℕ → Bool) (i j : ℕ) : Bool :=
  if i*j ∣ g ∧ Nat.gcd i j = 1 then
    f [i,j] && upto (checkK g f i j) (j+1) t
  else true

def checkI (t g : ℕ) (f : List ℕ → Bool) (i : ℕ) : Bool :=
  if i ∣ g then f [i] && upto (checkJ t g f i) (i+1) t else true

def entries (n m g : ℕ) (f : List ℕ → Bool) : Bool :=
  f [] && upto (checkI (limit n m) g f) 2 (limit n m)

private theorem one (pass : entries n m g f = true)
    (hi : 2 ≤ i ∧ i ≤ limit n m) (div : i ∣ g) :
    f [i] = true ∧ upto (checkJ (limit n m) g f i) (i+1) (limit n m) = true := by
  rw [entries,Bool.and_eq_true] at pass
  have row := upto_ok pass.2 hi.1 hi.2
  rwa [checkI,ite_eq_left div,Bool.and_eq_true] at row

private theorem two (pass : entries n m g f = true)
    (hi : 2 ≤ i ∧ i ≤ limit n m) (ij : i < j) (hj : j ≤ limit n m)
    (div : i*j ∣ g) (cop : Nat.Coprime i j) :
    f [i,j] = true ∧ upto (checkK g f i j) (j+1) (limit n m) = true := by
  have first := one pass hi (dvd_trans (dvd_mul_right i j) div)
  have row := upto_ok first.2 (show i+1 ≤ j from ij) hj
  rwa [checkJ,ite_eq_left (show i*j ∣ g ∧ Nat.gcd i j = 1 from ⟨div,cop⟩),
    Bool.and_eq_true] at row

private theorem three (pass : entries n m g f = true)
    (hi : 2 ≤ i ∧ i ≤ limit n m) (ij : i < j) (jk : j < k) (hk : k ≤ limit n m)
    (div : i*j*k ∣ g) (cij : Nat.Coprime i j)
    (cik : Nat.Coprime i k) (cjk : Nat.Coprime j k) : f [i,j,k] = true := by
  have second := two pass hi ij (jk.le.trans hk) (dvd_trans (dvd_mul_right (i*j) k) div) cij
  have row := upto_ok second.2 (show j+1 ≤ k from jk) hk
  rwa [checkK,ite_eq_left (show i*j*k ∣ g ∧ Nat.gcd i k = 1 ∧ Nat.gcd j k = 1
    from ⟨div,cik,cjk⟩)] at row

set_option maxHeartbeats 1200000 in
/-- Choose one listed tuple for the given blockers and retain it at
every multiplier. The fixed cost can be negative. -/
theorem covered (hu : n ≤ 39) (dom : StarLow.Domain n m g A B)
    (f : List ℕ → Bool) (pass : entries n m g f = true) :
    ∃ L : List ℕ, L.toFinset = B ∧ f L = true ∧
      ∀ u, StarLow.Fixed n m g A u B (fee n m g A u L) := by
  have cand := dom.candidates
  have size := dom.size
  have pos := dom.step
  have small : (∏ i ∈ B, i) ≤ n-1 :=
    (Nat.le_of_dvd (by omega : 0 < g) dom.product).trans
      ((Nat.le_mul_of_pos_right g (by omega : 0 < A-1)).trans dom.span)
  suffices witness : ∃ L : List ℕ, L.toFinset = B ∧ f L = true ∧ net n L = pool n B by
    obtain ⟨L,eq,valid,cost⟩ := witness
    exact ⟨L,eq,valid,fun _ => fixed dom eq cost⟩
  rcases FixedBlocked.lists (by omega : n ≤ 99) small cand with
    rfl | ⟨i,rfl⟩ | ⟨i,j,rfl,ij⟩ | ⟨i,j,k,rfl,ij,jk⟩
  · rw [entries,Bool.and_eq_true] at pass
    exact ⟨[],by simp,pass.1,by simp [net,pool,overlaps,triples]⟩
  · have div : i ∣ g := by simpa using dom.product
    have ok := one pass (cand.range i (mem_singleton_self _)) div
    exact ⟨[i],by simp,ok.1,by simp [net,pool,overlaps,triples,before,filter_last]⟩
  · have hi := cand.range i (mem_insert_self ..)
    have hj := cand.range j (by simp)
    have div : i*j ∣ g := by simpa [ij.ne] using dom.product
    have ok := two pass hi ij hj.2 div (cand.coprime i (by simp) j (by simp) ij.ne)
    refine ⟨[i,j],by simp,ok.1,?_⟩
    simp [net,pool,overlaps,triples,before,filter_insert,filter_last,ij.ne,ij,not_lt.mpr ij.le]
  have ik := ij.trans jk
  have ci : i ∈ ({i,j,k} : Finset ℕ) := by simp
  have cj : j ∈ ({i,j,k} : Finset ℕ) := by simp
  have ck : k ∈ ({i,j,k} : Finset ℕ) := by simp
  have div : i*j*k ∣ g := by simpa [ij.ne,ik.ne,jk.ne,Nat.mul_assoc] using dom.product
  have ok := three pass (cand.range i ci) ij jk (cand.range k ck).2 div
    (cand.coprime i ci j cj ij.ne) (cand.coprime i ci k ck ik.ne)
    (cand.coprime j cj k ck jk.ne)
  refine ⟨[i,j,k],by simp,ok,?_⟩
  simp [net,pool,overlaps,triples,before,filter_insert,filter_last,ij.ne,ik.ne,jk.ne,
    ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,Nat.add_assoc]

end
end Conjectures.Erdos272.Middle.StarExactFixed
