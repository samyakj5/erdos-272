module

public import Conjectures.Erdos272.Scene

/-! Encoding endpoints on a single residue grid. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}


def coords (p c d : ℕ) (S : Block) :=
  ((hi S-(p:ℤ)).toNat/d, ((c:ℤ)-lo S).toNat/d)

theorem quotient_unique (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : (d:ℤ) ∣ x-y)
    (he : x.toNat/d = y.toNat/d) : x = y := by
  have h : x/(d:ℤ) = y/(d:ℤ) := by
    have h' := congrArg (fun a : ℕ => (a:ℤ)) he
    simpa only [Int.natCast_ediv,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using h'
  have hm : x % (d:ℤ) = y % (d:ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  rw [← Int.emod_add_mul_ediv x d,h,hm,Int.emod_add_mul_ediv]

theorem Good.same_residue (hf : Good F) (hs : S ∈ byStep (regular F) d)
    (ht : T ∈ byStep (regular F) d) (hx : x ∈ S) (hy : y ∈ T) : (d:ℤ) ∣ y-x := by
  have hp := byStep_line Subset.rfl hs
  have hq := byStep_line Subset.rfl ht
  obtain ⟨a,ha,ha'⟩ := hf.hits (step_sub Subset.rfl _ hs) (step_sub Subset.rfl _ ht) hp.ne
  simpa using dvd_add (hp.divides hx ha) (hq.divides ha' hy)

theorem Good.coords_inj (hf : Good F) (hs : S ∈ byStep (regular F) d)
    (ht : T ∈ byStep (regular F) d) (h1 : lo S ≤ c) (h2 : lo T ≤ c)
    (h3 : (p:ℤ) ≤ hi S) (h4 : (p:ℤ) ≤ hi T)
    (he : coords p c d S = coords p c d T) : S = T := by
  have hp := byStep_line Subset.rfl hs
  have hq := byStep_line Subset.rfl ht
  have hh := hf.same_residue ht hs (hi_mem hq.ne) (hi_mem hp.ne)
  have hl := hf.same_residue hs ht (lo_mem hp.ne) (lo_mem hq.ne)
  have h5 := quotient_unique (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    (d := d) (by simpa) (congrArg Prod.snd he)
  have h6 := quotient_unique (sub_nonneg.mpr h3) (sub_nonneg.mpr h4)
    (d := d) (by simpa) (congrArg Prod.fst he)
  exact hp.ext hq (by omega) (by omega)

theorem Line.coord_length (h : Line S d) (h1 : lo S ≤ p) (h2 : (p:ℤ) ≤ hi S) :
    extent S ≤ (coords p p d S).2 + (coords p p d S).1 + 1 := by
  have hsum : ((p:ℤ)-lo S).toNat + (hi S-(p:ℤ)).toNat = extent S * d := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul]
    have := h.span
    omega
  have he := congrArg (· / d) hsum
  rw [Nat.add_div h.pos,Nat.mul_div_cancel _ h.pos] at he
  unfold coords
  split at he <;> omega

theorem Scene.box_upper {l : ℕ} (h : Scene F n t c p B) (sub : A ⊆ byStep (regular F) d)
    (left : ∀ S ∈ A, (l:ℤ) ≤ lo S) (misses : ∀ S ∈ A, (c:ℤ) ∉ S) :
    A.card ≤ (corner ((p-l)/d) ((n-p)/d) (extent B)).card := by
  apply count_inj (coords p p d)
  · intro S hs
    have ha := sub hs
    have hr := byStep_sub _ _ ha
    have hd := byStep_line Subset.rfl ha
    obtain ⟨hl,hu⟩ := h.pivot hr
    have hx := left S hs
    have hy := (hd.bounds (h.inside (regular_sub _ hr))).2.1
    apply mem_corner.mpr
    exact ⟨Nat.div_le_div_right (show (hi S-(p:ℤ)).toNat ≤ n-p by omega),
      Nat.div_le_div_right (show ((p:ℤ)-lo S).toNat ≤ p-l by omega),
      (h.shortest (mem_avoids.mpr ⟨hr,misses _ hs⟩)).trans (hd.coord_length hl hu)⟩
  · intro S hs T ht he
    have h1 := h.pivot (byStep_sub _ _ (sub hs))
    have h2 := h.pivot (byStep_sub _ _ (sub ht))
    exact h.good.coords_inj (sub hs) (sub ht) h1.1 h2.1 h1.2 h2.2 he

theorem Scene.left_upper (h : Scene F n t c p B) (sub : A ⊆ byStep (regular F) d)
    (left : ∀ S ∈ A, lo S ≤ c) :
    A.card ≤ (c/d+1)*((n-p)/d+1) := by
  rw [mul_comm,← card_range ((n-p)/d+1),← card_range (c/d+1),← card_product]
  apply count_inj (coords p c d)
  · intro S hs
    have ha := sub hs
    have hr := byStep_sub _ _ ha
    have hd := byStep_line Subset.rfl ha
    have hv := hd.bounds (h.inside (regular_sub _ hr))
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (show (hi S-(p:ℤ)).toNat ≤ n-p by omega))),mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (show ((c:ℤ)-lo S).toNat ≤ c by omega)))⟩
  · intro S hs T ht he
    have h1 := h.pivot (byStep_sub _ _ (sub hs))
    have h2 := h.pivot (byStep_sub _ _ (sub ht))
    exact h.good.coords_inj (sub hs) (sub ht) (left S hs) (left T ht) h1.2 h2.2 he

end
end Conjectures.Erdos272
