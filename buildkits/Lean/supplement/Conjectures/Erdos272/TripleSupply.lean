module
public import Conjectures.Erdos272.TriplePrice

/-! Counting the nonprogression triples on [1,n]. -/
@[expose] public section
namespace Conjectures.Erdos272.TriplePrice
open Finset
open scoped Classical
noncomputable section

def progressions (n : ℕ) : Family :=
  (powersetCard 3 (board n)).filter AP

def steps (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range ((n - 1) / 2)).sigma fun j => range (n - 2 * (j + 1))

def build (u : Σ _ : ℕ, ℕ) : Block := seqAP (↑u.2 + 1) (u.1 + 1) 3

private theorem sum_steps (n k : ℕ) (h : (n - 1) / 2 = k) :
    (∑ j ∈ range k, (n - 2 * (j + 1))) = (n - 1)^2 / 4 := by
  have e : (∑ j ∈ range k, (n - 2 * (j + 1))) +
      (∑ j ∈ range k, (j * 2 + 2)) = k * n := by
    rw [← sum_add_distrib, ← card_range k, ← smul_eq_mul, ← sum_const]
    simp only [card_range]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    omega
  simp only [mul_two,sum_add_distrib, sum_const, card_range, smul_eq_mul] at e
  have hu := sum_range_id_mul_two k
  have hk : (∑ x ∈ range k, x) + ∑ x ∈ range k, x = k*(k-1) := by omega
  rw [hk] at e
  by_cases hz : k = 0
  · rw [hz]
    have hb : n - 1 = 0 ∨ n - 1 = 1 := by omega
    rcases hb with h0 | h0 <;> simp [h0]
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  rw [hl] at e ⊢
  have h1 : n = 2 * (l + 1) + 1 ∨ n = 2 * (l + 1) + 2 := by omega
  rw [Nat.succ_sub_one] at e
  simp only [Nat.succ_eq_add_one] at e ⊢
  rcases h1 with he | he
  · have ht : n - 1 = 2 * (l+1) := by omega
    rw [ht]
    subst n
    ring_nf at e ⊢
    omega
  · have ht : n - 1 = 2 * (l+1) + 1 := by omega
    rw [ht]
    subst n
    ring_nf at e ⊢
    omega

theorem card_steps (n : ℕ) : (steps n).card = (n - 1)^2 / 4 := by
  rw [steps, card_sigma]
  simp only [card_range]
  exact sum_steps n _ rfl

private theorem build_mem {n : ℕ} {u : Σ _ : ℕ, ℕ} (hu : u ∈ steps n) :
    build u ∈ progressions n := by
  have he := mem_range.mp (mem_sigma.mp hu).2
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,seqAP_card _ (Nat.succ_pos _)⟩,
    (seqAP_line _ (Nat.succ_pos _) (by decide : 0 < 3)).ap⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hx
  apply mem_board.mpr
  interval_cases i <;> norm_num <;> omega

private theorem build_inj : Function.Injective build := by
  rintro ⟨d,x⟩ ⟨e,y⟩ h
  change seqAP (↑x + 1) (d+1) 3 = seqAP (↑y + 1) (e+1) 3 at h
  have a : (x:ℤ)+1 ∈ seqAP (↑y + 1) (e+1) 3 := by
    rw [← h]
    exact mem_seqAP.mpr ⟨0,by decide,by simp⟩
  have b : (y:ℤ)+1 ∈ seqAP (↑x + 1) (d+1) 3 := by
    rw [h]
    exact mem_seqAP.mpr ⟨0,by decide,by simp⟩
  obtain ⟨i,_,hi⟩ := mem_seqAP.mp a
  obtain ⟨j,_,hj⟩ := mem_seqAP.mp b
  have heq : x = y := by
    have h1 : 0 ≤ (i:ℤ) * (↑(e+1:ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (i*(e+1))
    have h2 : 0 ≤ (j:ℤ) * (↑(d+1:ℕ) : ℤ) := by exact_mod_cast Nat.zero_le (j*(d+1))
    omega
  subst y
  have ha := (seqAP_line (↑x + 1) (Nat.succ_pos d) (by decide : 0 < 3)).width
  have hb := (seqAP_line (↑x + 1) (Nat.succ_pos e) (by decide : 0 < 3)).width
  rw [seqAP_card _ (Nat.succ_pos d),h] at ha
  rw [seqAP_card _ (Nat.succ_pos e)] at hb
  have : d = e := by norm_num at ha hb; omega
  subst e
  rfl

theorem card_pool_le (n : ℕ) : (pool (board n)).card + (n - 1)^2 / 4 ≤ n.choose 3 := by
  have h : (steps n).card ≤ (progressions n).card :=
    card_le_card_of_injOn build (fun _ h => build_mem h) build_inj.injOn
  have hs := card_filter_add_card_filter_not (s := powersetCard 3 (board n)) AP
  rw [card_powersetCard,card_board] at hs
  rw [← card_steps]
  rw [Nat.add_comm]
  refine le_trans (Nat.add_le_add_right h _) ?_
  unfold progressions pool
  refine le_of_eq (Eq.trans ?_ hs)
  congr 2

theorem numeric_bound {n B q : ℕ} {F G : Family} (hf : Good F) (hb : Inside n F)
    (hg : G ⊆ F)
    (cert : n.choose 3 + q * G.card + ∑ X ∈ F \ G, excess q X <
      q * (B + 1) + (covered G).card + (n - 1)^2 / 4) : F.card ≤ B := by
  apply bound (G := G) (q := q) hf hb hg
  have := card_pool_le n
  omega

end
end Conjectures.Erdos272.TriplePrice
