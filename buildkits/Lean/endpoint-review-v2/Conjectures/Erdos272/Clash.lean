module

public import Conjectures.Erdos272.Corners

/-! The two extreme intervals leave almost disjoint sets of forbidden pairs. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


theorem common_miss {q : ℕ} (hf : Good F) (hs : S ∈ intervals F c) (ht : T ∈ intervals F c)
    (hl : lo S ≤ (q:ℤ)) (hr : (n:ℤ)-q ≤ hi T) :
    (miss n c S ∩ miss n c T).card ≤ 2*q := by
  obtain ⟨a,ha,hb⟩ := hf.hits (interval_sub _ _ hs) (interval_sub _ _ ht) (interval_line hs).ne
  have h : miss n c S ∩ miss n c T ⊆ board q ∪ Icc ((n:ℤ)-q+1) n := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    obtain ⟨hx',_,hs'⟩ := mem_miss.mp h1
    have ht' := (mem_miss.mp h2).2.2
    rw [mem_board] at hx'
    rw [mem_union,mem_board,mem_Icc]
    by_contra! hno
    rcases le_total x a with he|he
    · exact hs' ((interval_line hs).fills (lo_mem (interval_line hs).ne) ha
        (by omega) he (by simp))
    exact ht' ((interval_line ht).fills hb (hi_mem (interval_line ht).ne)
      he (by omega) (by simp))
  refine (card_le_card h).trans ((card_union_le ..).trans ?_)
  rw [card_board,Int.card_Icc]
  omega

theorem difference_tri {N b s q : ℚ} (hn : 0 ≤ N) (hb : 0 ≤ b) (hl : b ≤ s)
    (hu : s ≤ b + 2*q) : tri N b ≤ tri N s + 2*q*N := by
  unfold tri
  linarith only [sq_nonneg (s-b),mul_nonneg hb (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_right hu hn]

theorem Scene.corner_data (h : Scene F n t c p B) (hs : S ∈ intervals F c)
    (he : edgeCode (extent B) S ∈ endsBlock x (margin n)) :
    lo S ≤ x+margin n ∧ x+margin n+extent B ≤ hi S ∧
    tri n (extent B) ≤ tri n (extent S) + 2*(margin n:ℚ)*n := by
  have h1 := (interval_line hs).span
  rw [Nat.cast_one,mul_one] at h1
  simp only [endsBlock,edgeCode,mem_product,mem_Icc] at he
  refine ⟨by omega,by omega,difference_tri (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ ?_⟩
  · exact_mod_cast h.shortest (mem_byStep.mp hs).1
  · exact_mod_cast (show extent S ≤ extent B + 2*margin n by omega)

theorem Scene.clash (h : Scene F n t c p B) (hh : 250*extent B ≤ 249*n) : False := by
  have hn := h.stability hh
  have hm := h.size.margin_size
  obtain ⟨S,hs,he⟩ := h.corner hn (x:=0) le_rfl (by omega)
  obtain ⟨T,ht,hd⟩ := h.corner hn (x:=(n:ℤ)-extent B+1-2*margin n) (by omega) (by omega)
  obtain ⟨hs1,_,hs2⟩ := h.corner_data hs he
  obtain ⟨_,ht1,ht2⟩ := h.corner_data ht hd
  have hc : ((miss n c S ∩ miss n c T).card:ℚ) ≤ 2*(margin n:ℚ) := by
    exact_mod_cast common_miss (n:=n) (q:=margin n) h.good hs ht (by omega) (by omega)
  have h1 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*(n:ℚ) by positivity)
  have h2 := h.toRooted.double (interval_misses hs) (interval_misses ht)
  have h3 : tri n (extent B) ≤ 10*(margin n:ℚ)*n + 3000001*noise n + n := by
    linarith only [hs2,ht2,h1,h2,h.regular_near hn,h.interval_le]
  have h4 : 250*(extent B:ℚ) ≤ 249*n := by exact_mod_cast hh
  have h5 : 100000000*(margin n:ℚ) ≤ n := by exact_mod_cast hm.2
  have h6 := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg n) (by norm_num) : 0 ≤ (n:ℚ)/250)
    (show (n:ℚ)/250 ≤ (n:ℚ)-extent B by linarith only [h4]) 2
  have h7 := h.size.low_noise
  unfold tri noise at h3
  unfold noise at h7
  linarith only [h3,h6,h7,mul_le_mul_of_nonneg_right h5 h.size.ratpos.le,
    sq_pos_of_pos h.size.ratpos]

theorem Scene.bound (h : Scene F n t c p B) : F.card ≤ base n := by
  rcases le_total (249*n) (250*extent B) with hl|hl
  · exact h.close_out h.is_long hl
  exact (h.clash hl).elim

end
end Conjectures.Erdos272
