module

public import Conjectures.Erdos272.DescentHitRest
public import Conjectures.Erdos272.ReachBudget
public import Conjectures.Erdos272.SlopeLoss
public import Conjectures.Erdos272.Cedar
public import Conjectures.Erdos272.DescentPrimeToll

/-! An optional fee for cores meeting a common witness, with rank-restricted moments. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.CoveCheck
open Holes
open Mid (Policy Step)
open Cedar (loss full_weighted full_count)
def reserveRoot (b : Policy) (H : ℕ) :=
  if b.lone then min 60000 (up (H*unit) b.N) else 0
def room (b : Policy) (H low : ℕ) := b.cap + low - reserveRoot b H
variable {a : ℤ} {H r Δ X low τ : ℕ} {C : ℕ → ℕ} {b₀ : Policy}

/-- The cutoff for the larger height divided by the smaller one is ep/high. -/
def width (b : Policy) (i : ℕ) := (i*b.high-1)/b.ep-1

def price (b : Policy) (i t : ℕ) :=
  PairRay.DescentArm.discounted1319 b.N i t (Reach.fee b t)

def slotsPrice (b : Policy) (k H t : ℕ) :=
  if b.lone then (width b H)^2*price b (width b k) t
  else min ((H^2+1)*price b k t)
    (((H-1)^2+H*b.ep/b.high)*price b (k-1) t)

theorem width_mono (b : Policy) (hk : k ≤ H) : width b k ≤ width b H :=
  Nat.sub_le_sub_right (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hk) _)) _

theorem slotsPrice_mono (b : Policy) (hh : h ≤ H) :
    slotsPrice b k h t ≤ slotsPrice b k H t := by
  unfold slotsPrice
  split
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (width_mono b hh) _)
  exact min_le_min (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.pow_le_pow_left hh _) _))
    (Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.sub_le_sub_right hh _) _)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ hh))))

def hitPrice (b : Policy) (k H t : ℕ) :=
  ((H-1)^2+H*b.ep/b.high)*PairRay.Descent.scaled b.N (k-1)
    (PairRay.DescentArm.base1319 t) (PairRay.DescentArm.excess1319 t)

def lonePrice (b : Policy) (k H t : ℕ) :=
  (width b H)^2*PairRay.Descent.scaled b.N (width b k)
    (PairRay.DescentArm.base1319 t) (PairRay.DescentArm.excess1319 t)

structure Inputs (b : Policy) (n h : ℕ) (A G : Family) (a : ℤ) : Prop extends Data n h A G a where
  start : 150 ≤ b.N
  boardLo : b.N ≤ n
  boardHi : n ≤ b.M
  sum_pair : ∀ t k, k ≤ h → massSum G t*unit ≤ slotsPrice b k h t*n
  sum_hit : b.lone = false → ∀ k H t Δ, k ≤ h → h ≤ H → 2 ≤ t → t ≤ 8 → 3*t ≤ k+1 →
    deficit n A*unit ≤ 4*Δ*n^2 → G.card*unit*t ≤
      hitPrice b k H t*n + Cedar.cost b.N b.M k H t Δ*n^2
  sum_lone : b.lone = true → ∀ k H t Δ, k ≤ h → h ≤ H → 0 < width b k → 2 ≤ t → t ≤ 8 →
    3*t ≤ k+1 → deficit n A*unit ≤ 4*Δ*n^2 → G.card*unit*t ≤
      lonePrice b k H t*n + Cedar.cost b.N b.M k (width b H) t Δ*n^2
  budget : ∀ k ≤ h, PairRay.RankPrime.total n k*unit ≤ b.pt*n^2

theorem ceiling (hn : 150 ≤ n) (A : Family) :
    deficit n A*unit ≤ 4*254000*n^2 := by
  apply (Nat.mul_le_mul_right unit (show deficit n A ≤ (n+1)^2 from Nat.sub_le ..)).trans
  unfold unit
  nlinarith only [hn,Nat.mul_le_mul_right n hn]

def fits (b : Policy) (k H Δ t X : ℕ) : Bool :=
  let L := slotsPrice b k H t
  let P := k-1-t
  let Q := Mill.square Δ b.pt t
  decide (L ≤ b.N*X ∨ (t+1 < k ∧
    (L*Q ≤ 4*P*P*X*X*X ∨ b.M*Q ≤ 4*P*P*X*X)))

private theorem cube_bound {P L C M : ℕ} (hp : 0 < P)
    (h₁ : M ≤ L*n) (h₂ : 4*P^2*M^2 ≤ C*n^5)
    (h₃ : L*C ≤ 4*P*P*X*X*X) : M ≤ X*n^2 := by
  have hc : 4*P^2*M^3 ≤ 4*P^2*(X*n^2)^3 := by
    nlinarith only [Nat.mul_le_mul h₁ h₂,Nat.mul_le_mul_right (n^6) h₃]
  have := Nat.le_of_mul_le_mul_left hc (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp this


private theorem square_bound {P M Y : ℕ} (hp : 0 < P)
    (h₁ : 4*P^2*Y^2 ≤ M*n^5)
    (h₂ : n*M ≤ 4*P*P*X*X) : Y ≤ X*n^2 := by
  have hc : 4*P^2*Y^2 ≤ 4*P^2*(X*n^2)^2 := by
    nlinarith only [h₁,Nat.mul_le_mul_right (n^4) h₂]
  have := Nat.le_of_mul_le_mul_left hc (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp this

theorem checked (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : fits b₀ k H Δ t X = true) :
    massSum G t * unit ≤ X*n^2 := by
  have h₁ := (l.sum_pair t k hk).trans (Nat.mul_le_mul_right n (slotsPrice_mono b₀ hh))
  unfold fits at he
  simp only [decide_eq_true_eq] at he
  rcases he with hp|⟨hp,hw⟩
  · apply h₁.trans
    nlinarith only [Nat.mul_le_mul_right n hp,Nat.mul_le_mul_right (X*n) l.boardLo]
  have h₂ := RankPrime.scaled_moment (t:=t) l.toData (l.budget k hk) hu hk (by omega)
  rcases hw with hw|hw
  · exact cube_bound (by omega) h₁ h₂ hw
  exact square_bound (by omega) h₂ ((Nat.mul_le_mul_right _ l.boardHi).trans hw)

def ordinaryEntry (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  let P := Cedar.normalCost b.N b.M k t Δ r
  let Z := room b H low*t
  decide (0 < t ∧ 0 < r ∧ 3*t ≤ k+1 ∧ P ≤ Z) && fits b k H Δ t (Z-P)

def weightEntry (b : Policy) (k H Δ low t : ℕ) : Bool :=
  let P := loss b.N b.M k t Δ
  let Z := room b H low * (t*(k-1-t))
  decide (0 < t ∧ t+1 < k ∧ 3*t ≤ k+1 ∧ P ≤ Z ∧
    b.M*Mill.square Δ b.pt t ≤ 4*(Z-P)*(Z-P))

def hitEntry (b : Policy) (k H Δ low t : ℕ) : Bool :=
  let P := Cedar.cost b.N b.M k H t Δ
  let Z := room b H low*t
  decide (b.lone = false ∧ 2 ≤ t ∧ t ≤ 8 ∧ 3*t ≤ k+1 ∧
    hitPrice b k H t + P*b.N ≤ Z*b.N)

def loneEntry (b : Policy) (k H Δ low t : ℕ) : Bool :=
  let P := Cedar.cost b.N b.M k (width b H) t Δ
  let Z := room b H low*t
  decide (b.lone = true ∧ 0 < width b k ∧ 2 ≤ t ∧ t ≤ 8 ∧ 3*t ≤ k+1 ∧
    lonePrice b k H t + P*b.N ≤ Z*b.N)

def entry (b : Policy) (k H Δ low t r : ℕ) : Bool :=
  if r=0 then weightEntry b k H Δ low t else
  if r=999 then hitEntry b k H Δ low t else
  if r=998 then loneEntry b k H Δ low t else ordinaryEntry b k H Δ low t r

def valid (b : Policy) (k H : ℕ) : ℕ → List Step → Bool
  | _, [] => false
  | Δ, (low,t,r)::rs =>
    entry b k H Δ low t r && (decide (low = 0) || valid b k H low rs)


theorem one (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) (he : entry b₀ k H Δ low t r = true) :
    G.card*unit ≤ room b₀ H low*n^2 := by
  have ht' : Data n k A G a :=
    { l.toData with big := fun _ hs => hk.trans (l.big hs) }
  unfold entry at he
  split at he
  · unfold weightEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨ht,hpos,hk',hp,ho⟩ := he
    have hm := RankPrime.weighted_moment ht' (l.budget k hk) hu (by omega : t < k)
      ((Nat.mul_le_mul_right _ l.boardHi).trans ho)
    have hw := full_weighted ht' l.start l.boardLo l.boardHi hu hk' ht
    have hs := Nat.sub_add_cancel hp
    apply mul_cancel (Nat.mul_pos ht (by omega : 0 < k-1-t))
    nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hs]
  split at he
  · unfold hitEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hb,ht,ht',hk',hp⟩ := he
    have hm := l.sum_hit hb k H t Δ hk hh ht ht' hk' hu
    have hN : 0 < b₀.N := by have := l.start; omega
    have ha : Cedar.cost b₀.N b₀.M k H t Δ ≤ room b₀ H low*t :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left ..).trans hp) hN
    have hh' := Nat.mul_le_mul_left (n-b₀.N) ha
    have ht'' : hitPrice b₀ k H t + Cedar.cost b₀.N b₀.M k H t Δ*n ≤ room b₀ H low*t*n := by
      nlinarith only [hp,hh',congrArg (fun i => i*Cedar.cost b₀.N b₀.M k H t Δ)
        (Nat.sub_add_cancel l.boardLo),congrArg (fun i => i*(room b₀ H low*t))
        (Nat.sub_add_cancel l.boardLo)]
    apply mul_cancel (show 0 < t by omega)
    nlinarith only [hm,Nat.mul_le_mul_right n ht'']
  split at he
  · unfold loneEntry at he
    simp only [decide_eq_true_eq] at he
    obtain ⟨hb,hwi,ht,ht',hk',hp⟩ := he
    have hm := l.sum_lone hb k H t Δ hk hh hwi ht ht' hk' hu
    have hN : 0 < b₀.N := by have := l.start; omega
    have ha : Cedar.cost b₀.N b₀.M k (width b₀ H) t Δ ≤ room b₀ H low*t :=
      Nat.le_of_mul_le_mul_right ((Nat.le_add_left ..).trans hp) hN
    have hh' := Nat.mul_le_mul_left (n-b₀.N) ha
    have ht'' : lonePrice b₀ k H t + Cedar.cost b₀.N b₀.M k (width b₀ H) t Δ*n ≤ room b₀ H low*t*n := by
      nlinarith only [hp,hh',congrArg (fun i => i*Cedar.cost b₀.N b₀.M k (width b₀ H) t Δ)
        (Nat.sub_add_cancel l.boardLo),congrArg (fun i => i*(room b₀ H low*t))
        (Nat.sub_add_cancel l.boardLo)]
    apply mul_cancel (show 0 < t by omega)
    nlinarith only [hm,Nat.mul_le_mul_right n ht'']
  unfold ordinaryEntry at he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨ht,hr,hk',hp⟩,ho⟩ := he
  have hm := checked l hu hk hh ho
  have hc := full_count ht' l.start l.boardLo l.boardHi hr hu hk'
  have hs := Nat.sub_add_cancel hp
  apply mul_cancel ht
  unfold massSum at hm
  nlinarith only [hc,hm,congrArg (fun b : ℕ => b*n^2) hs]

theorem rows (l : Inputs b₀ n h A G a) (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hk : k ≤ h) (hh : h ≤ H) {rows : List Step} (he : valid b₀ k H Δ rows = true) :
    ∃ low, G.card*unit ≤ room b₀ H low*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit := by
  induction rows generalizing Δ with
  | nil => simp [valid] at he
  | cons row rs ih =>
    rcases row with ⟨j,t,r⟩
    simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
    by_cases h : 4*j*n^2 ≤ deficit n A*unit
    · exact ⟨j,one l hu hk hh he.1,h⟩
    exact ih (le_of_not_ge h) (he.2.resolve_left (by rintro rfl; simp at h))


def Covers (b : Policy) (k H : ℕ) := ∃ rows : List Step, valid b k H 254000 rows = true


def Table (b : Policy) (lo hi : ℕ) := ∀ h : ℕ, lo ≤ h → h ≤ hi → ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b k H

theorem finish (l : Inputs b₀ n h A G a) (ht : ∃ k H, k ≤ h ∧ h ≤ H ∧ Covers b₀ k H)
    (ho : b₀.lone = false) :
    4*G.card*unit ≤ 4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,rr,hr⟩ := ht
  obtain ⟨j,hj,hj'⟩ := rows l (ceiling (l.start.trans l.boardLo) A) hk hH hr
  simp only [room,reserveRoot,ho,Bool.false_eq_true,ite_false,Nat.sub_zero] at hj
  nlinarith only [hj,hj']


theorem lone_finish (l : Inputs b₀ n h A G a) (ht : Table b₀ 2 ((3*b₀.M)/50))
    (hs : 50*h ≤ 3*n) (hh : 2 ≤ h) (hp : 60000 ≤ b₀.cap) :
    4*G.card*unit + 4*(if b₀.lone then h*n else 0)*unit ≤
      4*b₀.cap*n^2 + deficit n A*unit := by
  obtain ⟨k,H,hk,hH,hc⟩ := ht h hh (by have := hs.trans (Nat.mul_le_mul_left 3 l.boardHi); omega)
  obtain ⟨rs,hr⟩ := hc
  obtain ⟨j,hj,hj'⟩ := rows l (ceiling (l.start.trans l.boardLo) A) hk hH hr
  have h₁ : reserveRoot b₀ H ≤ 60000 := by
    unfold reserveRoot
    split
    · exact min_le_left ..
    omega
  have hn : 0 < b₀.N := by have := l.start; omega
  have h₂ : (if b₀.lone then h*n else 0)*unit ≤ reserveRoot b₀ H*n^2 := by
    unfold reserveRoot
    split
    · have h0 : h*unit ≤ 60000*n := by unfold unit; omega
      have hv := (Nat.mul_le_mul_right unit hH).trans
        ((up_ge hn).trans (Nat.mul_le_mul_left _ l.boardLo))
      have hw : h*unit ≤ min 60000 (up (H*unit) b₀.N)*n := by
        rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
        exact le_min h0 hv
      nlinarith only [Nat.mul_le_mul_right n hw]
    simp
  have h₃ : room b₀ H j + reserveRoot b₀ H = b₀.cap + j := by unfold room; omega
  nlinarith only [hj,hj',h₂,congrArg (fun m => m*n^2) h₃]


end ShortBound.CoveCheck

end
end Conjectures.Erdos272

