module

public import Conjectures.Erdos272.DescentFine

/-! The loss from rounding a count in any interval is at most 1 − 1/d. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ReserveGrid.Refined
variable {l r d : ℕ} {α p : ℤ} {S : Block}

def Shifted (S : Block) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ((divisible S d).card:ℚ) ≤ ((S.card:ℚ)-1)/d + 1

theorem shifted_segment (h : Segment S) : Shifted S := by
  intro d hd
  have hp : 0 < d := by omega
  have h1 : (((divisible S d).card:ℤ)-1)*d ≤ (S.card:ℤ)-1 := by
    by_cases he : S.Nonempty
    · have hw := residue_width (S := divisible S d) (a := lo S) (b := hi S) hp
        (fun _ hx _ hy => dvd_sub (mem_filter.mp hy).2 (mem_filter.mp hx).2)
        (fun _ hx => ⟨lo_le (mem_filter.mp hx).1,le_hi (mem_filter.mp hx).1⟩)
        (lo_le (hi_mem he))
      rw [(h he).width,Nat.cast_one,mul_one] at hw
      exact hw
    rw [not_nonempty_iff_eq_empty.mp he]
    simp only [divisible,filter_empty,card_empty,Nat.cast_zero,zero_sub,neg_mul,one_mul]
    omega
  rw [← sub_le_iff_le_add,le_div_iff₀ (show (0:ℚ) < d by exact_mod_cast hp)]
  exact_mod_cast h1

theorem marks_shifted (l r : ℕ) : Shifted (marks l r) := by
  intro d hd
  have hp : 0 < d := by omega
  rw [marks_card]
  have h1 : ((divisible (marks l r) d).card:ℚ) ≤ ((l+r)/d : ℕ) := by
    exact_mod_cast (mults_le' (l:=l) (r:=r) hp)
  refine h1.trans ((div_floor _ hp).1.trans ?_)
  rw [sub_div]
  have h2 : (1:ℚ)/d ≤ 1 := by
    rw [div_le_iff₀ (show (0:ℚ) < d by exact_mod_cast hp),one_mul]
    exact_mod_cast hp
  linarith only [h2]

theorem ico_shifted (α p : ℤ) : Shifted (Ico α p) := by
  apply shifted_segment
  intro he
  refine ⟨by decide,he,fun _ _ => by simp,?_⟩
  intro x y z hx hy h1 h2 _
  rw [mem_Ico] at hx hy ⊢
  omega

theorem ioc_shifted (α p : ℤ) : Shifted (Ioc α p) := by
  have hi : Ioc α p = Ico (α+1) (p+1) := by ext; simp; omega
  rw [hi]
  exact ico_shifted _ _

def Six (S : Block) : Prop := S.card ≤ 6*(divisible S 6).card + 6

theorem ico_six (α p : ℤ) : Six (Ico α p) := by
  have hi : (Ioc ((α-1)/6) ((p-1)/6)).card ≤ (divisible (Ico α p) 6).card := by
    apply count_inj (fun x => 6*x)
    · intro x hx
      rw [mem_Ioc] at hx
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),⟨x,rfl⟩⟩
    intro x _ y _ he
    omega
  unfold Six
  rw [Int.card_Ioc] at hi
  rw [Int.card_Ico]
  omega

theorem ioc_six (α p : ℤ) : Six (Ioc α p) := by
  have hi : Ioc α p = Ico (α+1) (p+1) := by ext; simp; omega
  rw [hi]
  exact ico_six .. 


end ReserveGrid.Refined
end
end Conjectures.Erdos272
