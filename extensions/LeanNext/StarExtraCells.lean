module

public import LeanNext.StarLow

/-!
paper/tex/pairs.tex, the short correction after (eq:pairs-window).
On a live step d dividing g, a short cell with inner gcd t > 1
cannot receive a credit when gcd(t,g/d)=1, except at (3,5). A blocker
of d*t would then divide g and d*t, hence d. This version needs no
enumeration of blocker lists. With no blockers use every such cell.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarExtraCells
open Finset ReserveGrid PairCells PairAggregate
open scoped Classical BigOperators
noncomputable section

variable {m n g A d : ℕ} {p q : ℤ} {B : Finset ℕ} {clear : ℕ → Bool}

def free (e t : ℕ) := decide (Nat.gcd t e = 1)

theorem free_ok (dom : StarLow.Domain n m g A B) (hd : d ∈ live n B) (dg : d ∣ g) :
    ∀ t, free (g/d) t = true → ¬ Blocked B (d*t) := by
  intro t ht hb
  obtain ⟨i,hi,dv⟩ := hb
  have ip : i ∣ ∏ j ∈ B, j := by
    rw [← mul_prod_erase B (fun j => j) hi]
    exact dvd_mul_right _ _
  have ig : i ∣ d * (g/d) := by
    rw [mul_comm,Nat.div_mul_cancel dg]
    exact dvd_trans ip dom.product
  have one : Nat.gcd t (g/d) = 1 := of_decide_eq_true ht
  have step := Nat.dvd_gcd dv ig
  rw [Nat.gcd_mul_left,one,mul_one] at step
  exact (mem_filter.mp hd).2 ⟨i,hi,step⟩

theorem empty_ok (d : ℕ) : ∀ t, free 1 t = true → ¬ Blocked ∅ (d*t) := by
  rintro t _ ⟨i,hi,_⟩
  exact notMem_empty i hi

def lost (clear : ℕ → Bool) (a z : ℕ) : Bool :=
  let t := Nat.gcd (a-1) (z+1)
  decide (t ≠ 1 ∧ (a ≠ 3 ∨ z ≠ 5)) && clear t

def prefixCount (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount f k + f k

theorem prefix_eq (f : ℕ → ℕ) (k : ℕ) :
    prefixCount f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [prefixCount]
  | succ k ih => rw [prefixCount,ih,sum_range_succ]

/-- The short cell (p-i,q+j) has i+j < p+m-1-q. -/
def count (clear : ℕ → Bool) (m p q : ℕ) :=
  let k := p+m-1-q
  prefixCount (fun i => prefixCount (fun j =>
    if lost clear (p-i) (q+j) then 1 else 0) (k-i)) k

def offsets (clear : ℕ → Bool) (m p q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  let k := p+m-1-q
  (range k).sigma fun i => (range (k-i)).filter fun j => lost clear (p-i) (q+j) = true

theorem offsets_card (clear : ℕ → Bool) (m p q : ℕ) :
    (offsets clear m p q).card = count clear m p q := by
  simp only [offsets,count,card_sigma,prefix_eq,sum_boole,Nat.cast_id]

theorem discarded (hp : 1 ≤ p) (hm : (m:ℤ) ≤ q)
    (safe : ∀ t, clear t = true → ¬ Blocked B (d*t)) :
    (offsets clear m p.toNat q.toNat).card ≤
      (shortCells p q m \ creditsAt p q m B d).card := by
  apply count_inj (fun e : (Σ _ : ℕ, ℕ) => (p-(e.1:ℤ),q+(e.2:ℤ)))
  · rintro ⟨i,j⟩ he
    change (⟨i,j⟩ : Σ _ : ℕ, ℕ) ∈ (range (p.toNat+m-1-q.toNat)).sigma
      (fun i => (range (p.toNat+m-1-q.toNat-i)).filter fun j =>
        lost clear (p.toNat-i) (q.toNat+j) = true) at he
    simp only [mem_sigma,mem_range,mem_filter,lost,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨_,hj,⟨skip,other⟩,good⟩ := he
    change (p-(i:ℤ),q+(j:ℤ)) ∈ shortCells p q m \ creditsAt p q m B d
    refine mem_sdiff.mpr ⟨mem_short.mpr ⟨by omega,by omega,by omega,by omega⟩,?_⟩
    intro paid
    have credit := (mem_filter.mp paid).2
    have gcd : Int.gcd (p-(i:ℤ)-1) (q+(j:ℤ)+1) =
        Nat.gcd (p.toNat-i-1) (q.toNat+j+1) := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs,show (p-(i:ℤ)-1).natAbs = p.toNat-i-1 by omega,
        show (q+(j:ℤ)+1).natAbs = q.toNat+j+1 by omega]
    simp only [Credit,gcd] at credit
    rcases credit with unit|blocked|special
    · exact skip unit
    · exact safe _ good blocked
    obtain ⟨hx,hy⟩ := Prod.mk.inj special
    omega
  rintro ⟨i,j⟩ _ ⟨a,z⟩ _ he
  change (p-(i:ℤ),q+(j:ℤ)) = (p-(a:ℤ),q+(z:ℤ)) at he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  rw [show i = a by omega,show j = z by omega]

theorem count_ok (hp : 1 ≤ p) (hm : (m:ℤ) ≤ q)
    (safe : ∀ t, clear t = true → ¬ Blocked B (d*t)) :
    count clear m p.toNat q.toNat + (creditsAt p q m B d).card ≤ StarLow.shorts m p q := by
  have sub : creditsAt p q m B d ⊆ shortCells p q m := filter_subset ..
  rw [← offsets_card,← StarLow.short_count,← card_sdiff_add_card_eq_card sub]
  exact Nat.add_le_add_right (discarded hp hm safe) _

end
end Conjectures.Erdos272.Middle.StarExtraCells
