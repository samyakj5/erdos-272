module

public import Conjectures.Erdos272.Obstruction

/-! Separated end segments of a progression and a uniform prime-sieve estimate. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {P L R : Block} {q p m t : ℕ}

theorem Line.ends (hp : Line P d) (hq : 0 < q) (hm : 8*q ≤ P.card) :
    ∃ L R : Block, L ⊆ P ∧ R ⊆ P ∧ Line L d ∧ Line R d ∧ L.card = q ∧ R.card = q ∧
      ∀ x ∈ L, ∀ y ∈ R, x < y ∧ hi P - lo P < 2*(y-x) := by
  let r := hi P - ((q:ℤ)-1)*d
  let L := seqAP (lo P) d q
  let R := seqAP r d q
  have hd := hp.pos
  have hw := hp.width
  have hh := mul_le_mul_of_nonneg_right (show 8*(q:ℤ) ≤ P.card by omega)
    (show (0:ℤ) ≤ d by omega)
  have lh : ∀ x ∈ L, x ∈ P ∧ x ≤ lo P + ((q:ℤ)-1)*d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hx
    have ht := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ (q:ℤ)-1 by omega) (Int.natCast_nonneg d)
    have h0 : 0 ≤ (i:ℤ)*d := by positivity
    have h1 : 0 ≤ (q:ℤ)*d := by positivity
    exact ⟨(hp.mem_iff (lo_mem hp.ne)).mpr ⟨by omega,by linarith,by simp⟩,by omega⟩
  have rh : ∀ y ∈ R, y ∈ P ∧ r ≤ y := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hy
    have ht := mul_le_mul_of_nonneg_right (show (i:ℤ) ≤ (q:ℤ)-1 by omega) (Int.natCast_nonneg d)
    have h0 : 0 ≤ (i:ℤ)*d := by positivity
    have h1 : 0 ≤ (q:ℤ)*d := by positivity
    dsimp [r]
    refine ⟨(hp.mem_iff (hi_mem hp.ne)).mpr ⟨by linarith,by linarith,?_⟩,by omega⟩
    exact ⟨(i:ℤ)-q+1,by ring⟩
  refine ⟨L,R,fun x hx => (lh x hx).1,fun y hy => (rh y hy).1,
    seqAP_line _ hd hq,seqAP_line _ hd hq,seqAP_card _ hd,seqAP_card _ hd,?_⟩
  intro x hx y hy
  have hl := (lh x hx).2
  have hr := (rh y hy).2
  dsimp [r] at hr
  have h1 : 0 ≤ (q:ℤ)*d := by positivity
  constructor <;> linarith

def hits (P : Block) (d : ℕ) (z : ℤ) (L : Block) (p : ℕ) :=
  L.filter (hitPrime P d z p)

theorem hits_count (hp : Line P d) (hl : Line L d) (hs : L ⊆ P)
    (hz : 0 < p) (z : ℤ) :
    (hits P d z L p).card ≤ L.card/p+1 := by
  let A := hits P d z L p
  have he : ∀ x ∈ A, ∀ y ∈ A, ((d*p:ℕ):ℤ) ∣ y-x := by
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    exact hit_separation hp (hs hx) (hs hy) h1 h2
  have h := residue_width (a := lo L) (b := hi L) (Nat.mul_pos hp.pos hz) he
    (fun _ hx => ⟨lo_le (mem_filter.mp hx).1, le_hi (mem_filter.mp hx).1⟩) (lo_le (hi_mem hl.ne))
  rw [hl.width,Nat.cast_mul,mul_comm (d:ℤ),← mul_assoc] at h
  have h' := (mul_le_mul_iff_left₀ (show (0:ℤ) < d by have := hp.pos; omega)).mp h
  by_cases h0 : 1 ≤ A.card
  · have h1 : (A.card-1)*p ≤ L.card := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul,Nat.cast_sub h0,Nat.cast_one]
      omega
    have := (Nat.le_div_iff_mul_le hz).mpr h1
    exact (show A.card ≤ L.card/p+1 by omega)
  exact (show A.card ≤ 1 by omega).trans (Nat.succ_pos _)

theorem sieve_floor (m q : ℕ) :
    50 * (∑ p ∈ sieve m, (q/p)^2) ≤ 23 * q^2 := by
  have hm : ∑ p ∈ sieve m, (q/p)^2 ≤ ∑ p ∈ sieve (max q m), (q/p)^2 :=
    sum_le_sum_of_subset (fun _ h => mem_sieve.mpr
      ⟨(mem_sieve.mp h).1.trans (le_max_right ..),(mem_sieve.mp h).2⟩)
  have he : ∑ p ∈ sieve q, (q/p)^2 = ∑ p ∈ sieve (max q m), (q/p)^2 := by
    refine sum_subset (fun _ h => mem_sieve.mpr
      ⟨(mem_sieve.mp h).1.trans (le_max_left ..),(mem_sieve.mp h).2⟩) ?_
    intro p hp hn
    have hlt : q < p := by
      by_contra! h
      exact hn (mem_sieve.mpr ⟨h,(mem_sieve.mp hp).2⟩)
    simp [Nat.div_eq_of_lt hlt]
  rw [← he] at hm
  exact (Nat.mul_le_mul_left 50 hm).trans
    (sq_mass (fun p => q/p) (fun _ _ => Nat.div_mul_le_self ..))

theorem sieve_cross (m q : ℕ) :
    50 * (∑ p ∈ sieve m, (q/p+1)^2) ≤ 46*q^2 + 100*(m+1) := by
  have he : ∑ p ∈ sieve m, (q/p+1)^2 ≤ ∑ p ∈ sieve m, (2*(q/p)^2+2) := by
    apply sum_le_sum
    intro p _
    generalize q/p = u
    nlinarith [sq_nonneg ((u:ℤ)-1)]
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at he
  have h := sieve_floor m q
  have hk : (sieve m).card ≤ m+1 := (card_filter_le ..).trans (le_of_eq (card_range _))
  omega

end
end Conjectures.Erdos272
