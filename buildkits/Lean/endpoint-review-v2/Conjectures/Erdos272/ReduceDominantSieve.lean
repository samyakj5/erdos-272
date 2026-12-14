module

public import Conjectures.Erdos272.ReserveGridDensity

/-! A rebate for overcounting pairs divisible by both two and three. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

theorem rebate_cover (hn : 3 ≤ n)
    (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) :
    (G \ sift G).card + (lost G 6).card ≤ ∑ d ∈ sieve n, (lost G d).card := by
  let U (d : ℕ) := if d = 3 then lost G d \ lost G 6 else lost G d
  have hh : (G \ sift G).card ≤ ∑ d ∈ sieve n, (U d).card := by
    apply count_cover
    intro e he
    obtain ⟨he,hn'⟩ := mem_sdiff.mp he
    by_cases h6 : e ∈ lost G 6
    · have h2 : 2 ∈ sieve n := mem_sieve.mpr ⟨by omega,by decide⟩
      refine ⟨2,h2,?_⟩
      obtain ⟨_,hx,hy⟩ := mem_filter.mp h6
      unfold U
      rw [ite_eq_right (by decide : (2 : ℕ) ≠ 3)]
      exact mem_filter.mpr ⟨he,dvd_trans (by decide : (2:ℤ) ∣ 6) hx,
        dvd_trans (by decide : (2:ℤ) ∣ 6) hy⟩
    have hne : Int.gcd e.1 e.2 ≠ 1 := fun hg => hn' (mem_sift.mpr ⟨he,hg⟩)
    obtain ⟨d,hd,hdiv⟩ := Nat.exists_prime_and_dvd hne
    rw [Int.gcd_eq_natAbs_gcd_natAbs] at hdiv
    have hx := dvd_trans hdiv (Nat.gcd_dvd_left _ _)
    have hy := dvd_trans hdiv (Nat.gcd_dvd_right _ _)
    obtain ⟨h1,h2⟩ := h e he
    have hle := (Nat.le_of_dvd (show 0 < e.1.natAbs by omega) hx).trans h2
    have hu : e ∈ lost G d := mem_filter.mpr ⟨he,Int.natCast_dvd.mpr hx,Int.natCast_dvd.mpr hy⟩
    refine ⟨d,prime_sieve hd hle,?_⟩
    unfold U
    split
    · exact mem_sdiff.mpr ⟨hu,h6⟩
    exact hu
  have hs : lost G 6 ⊆ lost G 3 := by
    intro e he
    obtain ⟨he,hx,hy⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,dvd_trans (by decide : (3:ℤ) ∣ 6) hx,
      dvd_trans (by decide : (3:ℤ) ∣ 6) hy⟩
  have he (d : ℕ) : (lost G d).card =
      (U d).card + if d=3 then (lost G 6).card else 0 := by
    unfold U
    split_ifs with h
    · subst d
      exact (card_sdiff_add_card_eq_card hs).symm
    omega
  have hw := sum_congr (s₁:=sieve n) rfl (fun d _ => he d)
  rw [hw,sum_add_distrib,sum_ite_eq',ite_eq_left (show 3 ∈ sieve n from mem_sieve.mpr ⟨hn,by decide⟩)]
  omega

theorem rebate_sift {B L C : ℚ}
    (hn : 3 ≤ n) (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) (hb : 0 ≤ B)
    (hcost : ∀ d ∈ sieve n, ((lost G d).card:ℚ) ≤ B*wt d + L*(1/(d:ℚ)) + C) :
    (G.card:ℚ) + (lost G 6).card - (23/50*B + L*mass n + (sieve n).card*C) ≤
      (sift G).card := by
  have h1 : ((G \ sift G).card:ℚ) + (lost G 6).card ≤ ∑ d ∈ sieve n, ((lost G d).card:ℚ) := by
    exact_mod_cast rebate_cover hn h
  have h2 := sum_le_sum hcost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (sieve_sum n) hb
  have h4 : ((G \ sift G).card:ℚ) + (sift G).card = (G.card:ℚ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (show sift G ⊆ G from filter_subset ..)
  unfold mass
  linarith only [h1,h2,h3,h4]

def DenseSix (S : Block) : Prop := S.card ≤ 6*(divisible S 6).card + 12

theorem ico_six (α p : ℤ) : DenseSix (Ico α p) := by
  have hi : (Ioc ((α-1)/6) ((p-1)/6)).card ≤ (divisible (Ico α p) 6).card := by
    apply count_inj (fun x => 6*x)
    · intro x hx
      rw [mem_Ioc] at hx
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),⟨x,rfl⟩⟩
    intro x _ y _ he
    omega
  unfold DenseSix
  rw [Int.card_Ioc] at hi
  rw [Int.card_Ico]
  omega

theorem ioc_six (α p : ℤ) : DenseSix (Ioc α p) := by
  have hi : Ioc α p = Ico (α+1) (p+1) := by ext; simp; omega
  rw [hi]
  exact ico_six .. 

theorem marks_six (l r : ℕ) : DenseSix (marks l r) := by
  have hi : (marks (l/6) (r/6)).card ≤ (divisible (marks l r) 6).card := by
    apply count_inj (fun x => 6*x)
    · intro x hx
      rw [mem_marks] at hx
      exact mem_filter.mpr ⟨mem_marks.mpr (by omega),⟨x,rfl⟩⟩
    intro x _ y _ he
    omega
  unfold DenseSix
  rw [marks_card] at hi ⊢
  omega

theorem six_rebate (h : DenseSix T) (hs : T ⊆ S) :
    (T.card:ℚ)^2/72 - 5/12*T.card ≤ (lost (touching S T) 6).card := by
  let V := divisible T 6
  have hsub : pairs V ⊆ lost (touching S T) 6 := by
    intro e he
    obtain ⟨hx,hy,hxy⟩ := mem_pairs.mp he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_touching.mpr ⟨mem_pairs.mpr ⟨hs hx,hs hy,hxy⟩,.inl hx⟩,hx',hy'⟩
  have h1 : T.card^2 ≤ 72*(pairs V).card + 30*T.card := by
    by_cases hh : T.card ≤ 30
    · nlinarith only [Nat.mul_le_mul_left T.card hh,Nat.zero_le (pairs V).card]
    have hr : T.card ≤ 6*V.card+12 := h
    have hu : (6*V.card+12-T.card)*(6*V.card+T.card-18) ≥ 0 := Nat.zero_le _
    have hx := Nat.sub_add_cancel hr
    have hy := Nat.sub_add_cancel (show 18 ≤ 6*V.card+T.card by omega)
    generalize 6*V.card+12-T.card = a at hu hx
    generalize 6*V.card+T.card-18 = b at hu hy
    nlinarith [pairs_card V]
  have h2 : T.card^2 ≤ 72*(lost (touching S T) 6).card + 30*T.card := by
    have := card_le_card hsub
    omega
  have h3 : (T.card:ℚ)^2 ≤ 72*(lost (touching S T) 6).card + 30*T.card := by
    exact_mod_cast h2
  linarith only [h3]

theorem rebate_touch (hn : 3 ≤ n) (h6 : DenseSix T) (hS : Thin n S) (hT : Thin n T) (hs : T ⊆ S) :
    27/50*area S.card T.card + (T.card:ℚ)^2/72 - 11/12*T.card -
      ((S.card:ℚ)-(T.card:ℚ)/2)*mass n - (sieve n).card/8 ≤
      (sift (touching S T)).card := by
  have ht : (T.card:ℚ) ≤ S.card := by exact_mod_cast card_le_card hs
  have h1 : ∀ d ∈ sieve n, ((lost (touching S T) d).card:ℚ) ≤
      area S.card T.card*wt d + ((S.card:ℚ)-(T.card:ℚ)/2)*(1/d) + 1/8 := by
    intro d hd
    have hp : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (sieve_lb hd)
    have sub : divisible T d ⊆ divisible S d := filter_subset_filter _ hs
    rw [lost_touch,touching_count sub]
    apply (area_round (hS.bound d hp) (hT.bound d hp) (Nat.cast_nonneg _)
      (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))).trans
    unfold wt area
    simp only [div_eq_mul_inv, ← inv_pow]
    exact le_of_eq (by ring)
  have h := rebate_sift hn (fun e he => hS.range e.1 (mem_pairs.mp (mem_touching.mp he).1).1)
    (area_nonneg (Nat.cast_nonneg _) ht) h1
  rw [touching_count hs] at h
  linarith only [h,six_rebate h6 hs]

theorem rebate_all (hn : 3 ≤ n) (h6 : DenseSix S) (hS : Thin n S) :
    27/100*(S.card:ℚ)^2 + (S.card:ℚ)^2/72 - 11/12*S.card -
      (S.card:ℚ)/2*mass n - (sieve n).card/8 ≤ (sift (pairs S)).card := by
  have h := rebate_touch hn h6 hS hS Subset.rfl
  rw [show touching S S = pairs S by ext e; simp only [mem_touching,mem_pairs]; tauto] at h
  unfold area at h
  linarith only [h]

end ReserveGrid


end
end Conjectures.Erdos272
