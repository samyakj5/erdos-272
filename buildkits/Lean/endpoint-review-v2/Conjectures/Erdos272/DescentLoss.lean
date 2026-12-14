module

public import Conjectures.Erdos272.DescentTriad
public import Conjectures.Erdos272.DescentFineCover

/-! Counting nonprimitive pairs with a correction at divisor six. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined
variable {M A R X : Block} {d n : ℕ}

def bill (M A R X : Block) :=
  form M.card ((A.card:ℚ)+R.card) X.card

def count (M A R X : Block) (d : ℕ) :=
  bill (divisible M d) (divisible A d) (divisible R d) (divisible X d)

theorem bill_eq (hs : X ⊆ R) :
    bill M A R X = ((pairs M).card:ℚ) + (A ×ˢ X).card + (touching R X).card := by
  rw [touching_count hs,card_product,Nat.cast_mul]
  unfold bill form area
  linarith only [pair_rational M]

theorem count_eq (hs : X ⊆ R) :
    count M A R X d = ((lost (pairs M) d).card:ℚ) +
      (lost (A ×ˢ X) d).card + (lost (touching R X) d).card := by
  have hM : lost (pairs M) d = pairs (divisible M d) := by
    ext e
    simp only [lost,mem_filter,mem_pairs,divisible]
    tauto
  rw [hM,lost_product,lost_touch]
  exact bill_eq (filter_subset_filter _ hs)

theorem charged (hn : 3 ≤ n) (hs : X ⊆ R) (hM : Thin n M) (hA : Thin n A) (hR : Thin n R) :
    bill M A R X + count M A R X 6 ≤ (supply M A R X:ℚ) + ∑ d ∈ fine n, count M A R X d := by
  have h1 := cover' (G := pairs M) hn (fun _ he => hM.range _ (mem_pairs.mp he).1)
  have h2 := cover' (G := A ×ˢ X) hn (fun _ he => hA.range _ (mem_product.mp he).1)
  have h3 := cover' (G := touching R X) hn (fun _ he =>
    hR.range _ (mem_pairs.mp (mem_touching.mp he).1).1)
  simp only [bill_eq hs,count_eq hs,sum_add_distrib,supply,Nat.cast_add]
  linarith only [h1,h2,h3]

theorem span (hs : X ⊆ R) (A : Block) : (X.card:ℚ) ≤ (A.card:ℚ)+R.card := by
  have h := card_le_card hs
  exact_mod_cast (show X.card ≤ A.card+R.card by omega)

theorem lower_six (hm : DenseSix M) (ha : Six A) (hr : Six R) (hx : Six X)
    (hX : Thin n X) (hs : X ⊆ R) :
    quad M.card ((A.card:ℚ)+R.card) X.card/36 - 5/12*((M.card:ℚ)+X.card) -
      ((A.card:ℚ)+R.card-X.card)/6 - 4 ≤ count M A R X 6 := by
  apply lower (Nat.cast_nonneg _) (Nat.cast_nonneg _) (span hs A)
  · exact_mod_cast (show M.card ≤ 6*(divisible M 6).card+12 from hm)
  · unfold Six at ha hr
    exact_mod_cast (show A.card+R.card ≤ 6*((divisible A 6).card+(divisible R 6).card)+12 by omega)
  · exact_mod_cast (show X.card ≤ 6*(divisible X 6).card+6 from hx)
  · exact_mod_cast hX.bound 6 (by decide)

theorem Shifted.cast {S : Block} (h : Shifted S) (hd : 2 ≤ d) :
    ((divisible S d).card:ℚ) ≤ 1+((S.card:ℚ)-1)*(1/(d:ℚ)) := by
  simpa [div_eq_mul_inv,add_comm] using h d hd

theorem upper_one (hd : 2 ≤ d) (hm : Shifted M) (ha : Shifted A) (hr : Shifted R)
    (hx : Shifted X) (hs : X ⊆ R) :
    count M A R X d ≤ cost M.card ((A.card:ℚ)+R.card) X.card * wt d +
      edge M.card ((A.card:ℚ)+R.card) X.card * (1/(d:ℚ)) + 1 := by
  have h2 : (2:ℚ) ≤ d := by exact_mod_cast hd
  have hv : 1/(d:ℚ) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : (0:ℚ) < d)]
    linarith only [h2]
  rw [show wt d = (1/(d:ℚ))^2 by rw [div_pow,one_pow,wt]]
  apply upper (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (span hs A) (div_nonneg zero_le_one (Nat.cast_nonneg _)) hv (hm.cast hd) _ (hx.cast hd)
  linarith only [ha.cast hd,hr.cast hd]

theorem upper_sum (hu : n ≤ 999) (hm : Shifted M) (ha : Shifted A) (hr : Shifted R)
    (hx : Shifted X) (hs : X ⊆ R) (hw : A.card + R.card ≤ M.card + X.card) :
    ∑ d ∈ fine n, count M A R X d ≤
      cost M.card ((A.card:ℚ)+R.card) X.card * (453/1000) +
      edge M.card ((A.card:ℚ)+R.card) X.card * H n + (fine n).card := by
  have h1 := sum_le_sum (s := fine n) fun _ hd => upper_one (lb hd) hm ha hr hx hs
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (wt_bound hu)
    (cost_nonneg (Nat.cast_nonneg _) (span hs A) (by exact_mod_cast hw : (A.card:ℚ)+R.card ≤
      (M.card:ℚ)+X.card))
  exact h1.trans (add_le_add_left (add_le_add_left h2 _) _)

end ReserveGrid.Refined
end
end Conjectures.Erdos272
