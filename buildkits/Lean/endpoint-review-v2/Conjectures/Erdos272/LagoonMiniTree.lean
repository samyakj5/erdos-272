module

public import Conjectures.Erdos272.LagoonMini
public import Conjectures.Erdos272.LagoonApply

/-! A short witness and a distinct, substantially larger avoider. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ShortBound.Lagoon
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
open Holes CloseRows
open scoped Classical
variable {n d e s k t q i j N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open PairRay PairRay.DescentArm WorstPoint
variable {X B Y : Block} {p r m v L R b : ℕ}

open HitCheck (ceiling)
open GramCheck (level)
variable {mid low : ℕ}

def miniWeight (lift : Bool) (b : Mid.Policy) (k H Δ low t α β σ X : ℕ) : Bool :=
  let P := Surf.loss b.N b.M (level lift k) t Δ α β σ
  let Z := HitCheck.room b H low * (t*(level lift k-1-t))
  let L := ShortBound.Lagoon.limit b.N b.M (level lift k) H t
  decide (2 ≤ t ∧ t ≤ 8 ∧ H ≤ b.N ∧ t+1 < level lift k ∧ 6 ≤ level lift k ∧ 3*t ≤ level lift k+1 ∧ P ≤ Z ∧
    b.M*ShortBound.Crest.square b.N Δ b.pt t L α β X ≤ 4*(Z-P)*(Z-P))

def entry (N M m p L k H v Δ low t q u α β : ℕ) : Bool :=
  let b := min β (Maple.exteriorCost Δ)
  if 9 ≤ q then decide (Atoll.Valid Δ α b u) &&
    miniWeight false ⟨N,M,m,k,p,L,false⟩ k H Δ low t α b u (q-9)
  else decide (Atoll.Valid Δ α b u ∧ 6 ≤ k ∧ 2 ≤ H ∧ H < v ∧ 6 ≤ v ∧
    3*t ≤ k+1 ∧ 1 ≤ t ∧ t ≤ 8 ∧ 3*q ≤ v+1 ∧ 2 ≤ q ∧ q ≤ 8 ∧
    bridge N M m k H v t q Δ α b u ≤ L+low)

structure Inputs (n N M m p k H v : ℕ) (A G : Family) (a : ℤ) : Prop extends Data n k A G a where
  boardLo : 300 ≤ n
  largeN : 300 ≤ N
  boardN : N ≤ n
  boardM : n ≤ M
  budget : PairRay.RankPrime.total n k * unit ≤ p*n^2
  point : ∀ t, H ≤ N → 2 ≤ t → t ≤ 8 →
    ∃ c : ℤ, ∀ x ∈ board n, x ≠ c → 2*mass G (rowWeight k t) x*unit ≤
      ShortBound.Lagoon.limit N M k H t*n^2
  bound : ∀ t q u Δ α β, Atoll.Valid Δ α β u → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 → 6 ≤ k → 2 ≤ H → H < v → 6 ≤ v →
    3*t ≤ k+1 → 1 ≤ t → t ≤ 8 → 3*q ≤ v+1 → 2 ≤ q → q ≤ 8 →
    G.card*unit ≤ bridge N M m k H v t q Δ α β u*n^2

theorem one (hb : Pine.Band n A α β) (l : Inputs n N M m p k H v A G a)
    (hu : deficit n A * unit ≤ 4*Δ*n^2) (he : entry N M m p L k H v Δ low t q u α β = true) :
    G.card*unit ≤ (L+low)*n^2 := by
  have hh : Pine.Band n A α (min β (Maple.exteriorCost Δ)) := by
    refine ⟨hb.low,?_⟩
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min hb.high (Maple.outer l.atlas hu)
  unfold entry at he
  dsimp only at he
  split at he
  · obtain ⟨hcR,he⟩ := (Bool.and_eq_true _ _ |>.mp he)
    have hv := of_decide_eq_true hcR
    unfold miniWeight at he
    simp only [decide_eq_true_eq,HitCheck.room,HitCheck.reserveRoot,Nat.sub_zero,level,Bool.false_eq_true,ite_false] at he
    obtain ⟨ht₀,ht₁,hK,hpos,hk₆,hk',hp,ho⟩ := he
    have ht : 0 < t := by omega
    obtain ⟨c,hc⟩ := l.point t hK ht₀ ht₁
    have hp₀ : 0 < N := by have := l.largeN; omega
    have hm := ShortBound.Crest.weighted (X:=q-9) l.toData hh hp₀ l.boardN hu
      l.budget (by omega : t < k) hc ((Nat.mul_le_mul_right _ l.boardM).trans ho)
    have hw := ShortBound.Surf.full_weighted hv l.largeN hh l.toData hk₆ l.boardN l.boardM hu hk'
    have hs := Nat.sub_add_cancel hp
    apply mul_cancel (Nat.mul_pos ht (by omega : 0 < k-1-t))
    nlinarith only [hw,hm,congrArg (fun b : ℕ => b*n^2) hs]
  simp only [decide_eq_true_eq] at he
  obtain ⟨hr,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := he
  exact (l.bound t q u Δ _ _ hr hh hu h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀).trans
    (Nat.mul_le_mul_right _ h₁₁)

def ChainAt (N M m p L k H v Δ α β : ℕ) :=
  ∀ {n A G a}, Inputs n N M m p k H v A G a → Pine.Band n A α β →
    deficit n A*unit ≤ 4*Δ*n^2 →
      ∃ low, G.card*unit ≤ (L+low)*n^2 ∧ 4*low*n^2 ≤ deficit n A*unit

theorem ChainAt.cons (he : entry N M m p L k H v Δ low t q u α β = true)
    (next : ChainAt N M m p L k H v low α β) : ChainAt N M m p L k H v Δ α β := by
  intro n A G a l hb hu
  by_cases h₀ : 4*low*n^2 ≤ deficit n A*unit
  · exact ⟨low,one hb l hu he,h₀⟩
  exact next l hb (le_of_not_ge h₀)

theorem ChainAt.endAt (he : entry N M m p L k H v Δ 0 t q u α β = true) :
    ChainAt N M m p L k H v Δ α β := by
  intro n A G a l hb hu
  exact ⟨0,one hb l hu he,by simp⟩

theorem ChainAt.close (he : min β (Maple.exteriorCost Δ) < α) :
    ChainAt N M m p L k H v Δ α β := by
  intro n A G a l hb hu
  have hne := l.boardLo
  have hi := Maple.outer l.atlas hu
  have hx : α*n ≤ min β (Maple.exteriorCost Δ)*n := by
    rw [min_mul_of_nonneg _ _ (Nat.zero_le _)]
    exact hb.low.trans (le_min hb.high hi)
  exact ((Nat.mul_lt_mul_of_pos_right he (by omega : 0 < n)).not_ge hx).elim

theorem ChainAt.split (left : ChainAt N M m p L k H v Δ α mid) (right : ChainAt N M m p L k H v Δ mid β) :
    ChainAt N M m p L k H v Δ α β := by
  intro n A G a l hb hu
  by_cases he : (exterior n A).card*unit ≤ mid*n
  · exact left l ⟨hb.low,he⟩ hu
  exact right l ⟨le_of_not_ge he,hb.high⟩ hu



def Covers (N M m p L k H v : ℕ) := ChainAt N M m p L k H v 254000 0 unit

theorem finish (h : Witness F n c B) (z : Second F c x Y)
    (hN : 300 ≤ N) (hn : N ≤ n) (hM : n ≤ M) (hM' : M ≤ 368) (hk : Y.card ≤ B.card)
    (hm : m ≤ 52) (hs : B.card ≤ m) (hv : v ≤ B.card) (h₁ : k ≤ Y.card) (h₂ : Y.card ≤ H)
    (htoll : PairRay.CrestPrime.toll N M k M ≤ p*N)
    {P : ℕ} (hk₀ : 4 ≤ k) (hgain : Gram.checkGain false k P N (M+1-N) = true)
    (hsmall : 4*L*N+5200000 ≤ 344000*N+P*1000)
    (hlarge : 4*L*M+5200000 ≤ 344000*M+P*1000)
    (hr : Covers N M m p L k H v) : F.card ≤ szabo n := by
  obtain ⟨a,l⟩ := h.main_data (k:=Y.card)
  have hg : mainRows F Y.card ⊆ F := (filter_subset ..).trans (filter_subset ..)
  have l' : Data n k (ordinary F) (mainRows F Y.card) a :=
    {l with big := fun _ hS => h₁.trans (l.big hS)}
  have hi : Inputs n N M m p k H v (ordinary F) (mainRows F Y.card) a := by
    refine ⟨l',by omega,hN,hn,hM,?_,?_,?_⟩
    · exact PairRay.CrestPrime.budget (by omega) hn hM (le_refl _) htoll
    · intro t hK ht ht'
      exact ⟨c,fun _ hx he => ShortBound.Lagoon.limit_point h z hg hx he
        (fun _ hs => l.crooked hs) ht ht' h₂ hK (by omega) hn hM (by omega)⟩
    intro t q u Δ α β hR hb hu hK hH hh hV ht ht₀ ht₁ hq hq₀ hq₁
    exact bridge_bound hR hb h z hg l' hu hN hn hM hM' hm hs hv hh h₂ hH hK ht ht₀ ht₁ hV hq hq₀ hq₁
  have hb : Pine.Band n (ordinary F) 0 unit := by
    refine ⟨by simp,?_⟩
    have he : (exterior n (ordinary F)).card ≤ n := by have := l.atlas.cut; omega
    exact (Nat.mul_le_mul_right _ he).trans_eq (mul_comm ..)
  obtain ⟨j,hj,hj'⟩ := hr hi hb (ceiling (by omega) (ordinary F))
  have hw : 4*(mainRows F Y.card).card*unit ≤ 4*L*n^2+deficit n (ordinary F)*unit := by
    nlinarith only [hj,hj']
  have hd := z.short h hk
  have he := sq_base n
  unfold unit at hw
  unfold szabo
  have ht := z.hit_pair_tiny h hk (by omega)
  have ha := z.regular_cap h (show 2 ≤ k by omega) h₁ hk
  have hv := Gram.gain_sound hgain hn (show n < N+(M+1-N) by omega)
  simp only [Bool.false_eq_true,ite_false] at hv
  have hc : 4*L*n+5200000 ≤ 344000*n+P*1000 := by
    by_cases hz : 344000 ≤ 4*L
    · nlinarith only [hlarge,Nat.mul_le_mul_left (4*L-344000) hM,
        congrArg (fun x => x*n) (Nat.sub_add_cancel hz),congrArg (fun x => x*M) (Nat.sub_add_cancel hz)]
    have hz' : 4*L ≤ 344000 := by omega
    nlinarith only [hsmall,Nat.mul_le_mul_left (344000-4*L) hn,
      congrArg (fun x => x*n) (Nat.sub_add_cancel hz'),congrArg (fun x => x*N) (Nat.sub_add_cancel hz')]
  have hq := Nat.mul_le_mul_right n hc
  rw [add_mul,add_mul,mul_assoc (4*L),mul_assoc 344000,← sq,mul_right_comm P] at hq
  omega

end ShortBound.Lagoon

end
end Conjectures.Erdos272
