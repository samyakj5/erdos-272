module

public import Conjectures.Erdos272.Area

/-! Orienting a shortest progression that misses the point shared by the small sets. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def lam (c p : ℕ) : ℚ := (c:ℚ)/p

theorem ap_reflected (S : Block) (n : ℕ) : AP (reflected n S) ↔ AP S := by
  refine ⟨fun h => ?_,fun h => (h.line.reverse n).ap⟩
  simpa using (h.line.reverse n).ap

theorem regular_reflect (F : Family) (n : ℕ) :
    regular (reflect n F) = reflect n (regular F) := by
  ext S
  simp only [mem_regular,mem_reflect,ap_reflected,reflected_card]

theorem Pivot.reverse (h : Pivot (regular F) x) (n : ℕ) :
    Pivot (regular (reflect n F)) (mirror n x) := by
  rw [regular_reflect]
  intro S hs
  have ht := mem_reflect.mp hs
  have hp := h ht
  have hn := (mem_regular.mp ht).2.1.ne
  have h1 := le_hi (mem_reflected.mp (lo_mem hn))
  have h2 := lo_le (mem_reflected.mp (hi_mem hn))
  unfold mirror at *
  omega

theorem Rooted.pivot (h : Rooted F n t x) (hne : (regular F).Nonempty) :
    ∃ y ∈ board n, Pivot (regular F) y := by
  obtain ⟨S,hs,hp⟩ := (h.good.sub (regular_sub F)).pivot hne
    (fun _ he => (mem_regular.mp he).2.1.ne)
  obtain ⟨hs',ha,_⟩ := mem_regular.mp hs
  exact ⟨_,h.inside hs' (lo_mem ha.ne),hp⟩

structure Scene (F : Family) (n t c p : ℕ) (B : Block) : Prop extends Rooted F n t c where
  cut : c ≤ p
  top : p ≤ n
  pivot : Pivot (regular F) p
  member : B ∈ avoids (regular F) c
  shortest : ∀ ⦃S⦄, S ∈ avoids (regular F) c → extent B ≤ extent S

theorem scene_exists (h : Rooted F n t x) (hy : y ∈ board n)
    (hp : Pivot (regular F) y) (hle : x ≤ y) (hne : (avoids (regular F) x).Nonempty) :
    ∃ B, Scene F n t x.toNat y.toNat B := by
  have hx := mem_board.mp h.mem
  rw [mem_board] at hy
  obtain ⟨B,hb,hmin⟩ := exists_min_image _ extent hne
  refine ⟨B,?_,by omega,by omega,?_,?_,?_⟩
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x)]
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ y)]
  · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ x)]
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ x)]; exact fun _ => hmin _

theorem Scene.bot (h : Scene F n t c p B) : 1 ≤ c := by
  have := mem_board.mp h.mem; omega

theorem Scene.pivot_mem (h : Scene F n t c p B) : 1 ≤ p := h.bot.trans h.cut

theorem Scene.ex (h : Scene F n t c p B) : B ∈ avoids F c :=
  mem_avoids.mpr ⟨regular_sub _ (mem_avoids.mp h.member).1,(mem_avoids.mp h.member).2⟩

theorem Scene.reg (h : Scene F n t c p B) : B ∈ regular F :=
  (mem_avoids.mp h.member).1

theorem Scene.line (h : Scene F n t c p B) : Line B (step B) :=
  (mem_regular.mp h.reg).2.1.line

theorem Scene.sub (h : Scene F n t c p B) : B ⊆ board n :=
  h.inside (regular_sub F h.reg)

theorem Scene.span (h : Scene F n t c p B) : extent B * step B < n :=
  (h.line.bounds h.sub).2.2

theorem Scene.width (h : Scene F n t c p B) : extent B < n :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h.line.pos) h.span

theorem Scene.lower (h : Scene F n t c p B) : n ≤ 12 * extent B :=
  h.toRooted.avoid_lb h.ex

theorem Scene.weight (h : Scene F n t c p B) :
    0 ≤ lam c p ∧ lam c p ≤ 1 ∧ lam c p * p = (c:ℚ) ∧ (1-lam c p)*p = ((p-c:ℕ):ℚ) := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p from h.pivot_mem)
  have hc : (c:ℚ) ≤ p := by exact_mod_cast h.cut
  unfold Conjectures.Erdos272.lam
  have he := div_mul_cancel₀ (c:ℚ) hp.ne'
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_iff₀ hp).mpr (by simpa only [one_mul] using hc),he,?_⟩
  rw [Nat.cast_sub h.cut,sub_mul,he,one_mul]

theorem Scene.right_of (h : Scene F n t c p B) (hS : S ∈ avoids (regular F) c)
    (hc : (step S:ℤ) ∣ (c:ℤ)-lo S) : (c:ℤ) < lo S := by
  obtain ⟨hs,hn⟩ := mem_avoids.mp hS
  have hd := (mem_regular.mp hs).2.1.line
  by_contra! he
  have hh := (h.pivot hs).2
  have := h.cut
  exact hn ((hd.mem_iff (lo_mem hd.ne)).mpr ⟨he,by omega,hc⟩)

theorem Scene.room (h : Scene F n t c p B) (hc : (c:ℤ) < lo B) :
    c + extent B * step B < n := by
  have hh := (h.line.bounds h.sub).2.1
  have hs := h.line.span
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add,Nat.cast_mul]
  omega

end
end Conjectures.Erdos272
