module

public import Conjectures.Erdos272.ReserveGridRates
public import Conjectures.Erdos272.BadPairs

/-! A sieve for primitive pairs in arbitrary collections of index pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n l r : ℕ} {e : Pair}

def sift (G : Pool) : Pool := G.filter fun e => Int.gcd e.1 e.2 = 1
def lost (G : Pool) (d : ℕ) : Pool :=
  G.filter fun e => (d:ℤ) ∣ e.1 ∧ (d:ℤ) ∣ e.2
def mass (n : ℕ) : ℚ := ∑ d ∈ sieve n, (1:ℚ)/d
def divisible (S : Block) (d : ℕ) : Block := S.filter fun x => (d:ℤ) ∣ x

structure Thin (n : ℕ) (S : Block) : Prop where
  range : ∀ x ∈ S, x ≠ 0 ∧ x.natAbs ≤ n
  bound : ∀ d : ℕ, 0 < d → ((divisible S d).card:ℚ) ≤ (S.card:ℚ)/d + 1

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem sieve_count (n : ℕ) : 3*(sieve n).card ≤ n+9 := by
  have h : (sieve n).card ≤ (range (n/3+3)).card := by
    apply count_inj (fun d => if d < 4 then d-2 else d/3+2)
    · intro d hd
      rw [mem_sieve,possiblePrime] at hd
      rw [mem_range]
      split <;> omega
    · intro i hi j hj he
      rw [mem_sieve,possiblePrime] at hi hj
      split_ifs at he <;> omega
  rw [card_range] at h
  omega

@[simp] theorem mem_sift : e ∈ sift G ↔ e ∈ G ∧ Int.gcd e.1 e.2 = 1 :=
  mem_filter

theorem lost_cover (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) :
    (G \ sift G).card ≤ ∑ d ∈ sieve n, (lost G d).card := by
  apply count_cover
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  have hne : Int.gcd e.1 e.2 ≠ 1 := fun hg => hn (mem_sift.mpr ⟨he,hg⟩)
  obtain ⟨d,hd,hdiv⟩ := Nat.exists_prime_and_dvd hne
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at hdiv
  have hx := dvd_trans hdiv (Nat.gcd_dvd_left _ _)
  have hy := dvd_trans hdiv (Nat.gcd_dvd_right _ _)
  obtain ⟨h1,h2⟩ := h e he
  have hle := (Nat.le_of_dvd (show 0 < e.1.natAbs by omega) hx).trans h2
  exact ⟨d,prime_sieve hd hle,
    mem_filter.mpr ⟨he,Int.natCast_dvd.mpr hx,Int.natCast_dvd.mpr hy⟩⟩

theorem sift_bound {B L C : ℚ}
    (h : ∀ e ∈ G, e.1 ≠ 0 ∧ e.1.natAbs ≤ n) (hb : 0 ≤ B)
    (hcost : ∀ d ∈ sieve n, ((lost G d).card:ℚ) ≤ B*wt d + L*(1/(d:ℚ)) + C) :
    (G.card:ℚ) - (23/50*B + L*mass n + (sieve n).card*C) ≤ (sift G).card := by
  have h1 : ((G \ sift G).card:ℚ) ≤ ∑ d ∈ sieve n, ((lost G d).card:ℚ) := by
    exact_mod_cast lost_cover h
  have h2 := sum_le_sum hcost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (sieve_sum n) hb
  have h4 : ((G \ sift G).card:ℚ) + (sift G).card = (G.card:ℚ) := by
    exact_mod_cast card_sdiff_add_card_eq_card (show sift G ⊆ G from filter_subset ..)
  unfold mass
  linarith only [h1,h2,h3,h4]

theorem marks_thin (h : l+r ≤ n) : Thin n (marks l r) := by
  constructor
  · intro x hx
    exact ⟨(mem_marks.mp hx).1, (marks_bounds hx).2.trans h⟩
  intro d hd
  rw [marks_card]
  have h1 : ((divisible (marks l r) d).card:ℚ) ≤ ((l+r)/d : ℕ) := by
    exact_mod_cast (mults_le' (l:=l) (r:=r) hd)
  exact h1.trans (((div_floor _ hd).1).trans (le_add_of_nonneg_right zero_le_one))

theorem segment_thin (hl : ∀ x ∈ S, x ≠ 0 ∧ x.natAbs ≤ n)
    (hs : Segment S) : Thin n S := by
  refine ⟨hl,?_⟩
  intro d hd
  have sub : S ⊆ marks n n := by
    intro x hx
    have := hl x hx
    exact mem_marks.mpr (by omega)
  have h : divisible S d = S ∩ mults n n d := by
    ext x
    simp only [divisible,mults,mem_inter,mem_filter]
    exact ⟨fun hx => ⟨hx.1,sub hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [h]
  have h1 : ((S ∩ mults n n d).card:ℚ) ≤ ((S.card/d:ℕ):ℚ)+1 := by
    exact_mod_cast segment_mults hs hd n n
  exact h1.trans (add_le_add (div_floor _ hd).1 le_rfl)

theorem ico_thin (ha : 0 < α) (hp : p ≤ n) : Thin n (Ico α p) := by
  apply segment_thin
  · intro x hx
    rw [mem_Ico] at hx
    omega
  intro he
  refine ⟨by decide,he,fun _ _ => by simp,?_⟩
  intro x y z hx hy h1 h2 _
  rw [mem_Ico] at hx hy ⊢
  omega

theorem ioc_thin (ha : 0 < α) (hp : p ≤ n) : Thin n (Ioc α p) := by
  apply segment_thin
  · intro x hx
    rw [mem_Ioc] at hx
    omega
  intro he
  refine ⟨by decide,he,fun _ _ => by simp,?_⟩
  intro x y z hx hy h1 h2 _
  rw [mem_Ioc] at hx hy ⊢
  omega

end ReserveGrid

end
end Conjectures.Erdos272
