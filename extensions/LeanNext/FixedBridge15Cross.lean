module

public import LeanNext.FixedBridgeCrossPairs

/-!
For the one-label counts in Section lg:one of large.tex, consider
a label shared by rows of steps d and 2d. Their cores meet in at most
one point. If their residues agree modulo d, the faster stripe then
contains at least (k−1)+⌊(k−1)/2⌋−1 points, with larger requirements
for repeated rows. Keep the lower size k arbitrary for later cutoffs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge15Cross
open Finset CloseRows ShortBound
open scoped BigOperators Classical
noncomputable section

variable {n d k : ℕ} {A G H : Family} {X Y Z : Block} {a b z : ℤ}

open FixedBridgeCross (part)

private theorem ends (h : 1 < X.card) : ∃ u ∈ X, ∃ v ∈ X, u < v := by
  have ne := card_pos.mp (by omega : 0 < X.card)
  exact ⟨_,lo_mem ne,_,hi_mem ne,card_ge_two.mp h⟩

theorem core_size (h : Batch n k 1 d Z G) (hx : X ∈ G) :
    k-1 ≤ (core X).card := by
  have h1 : (fringe X).card ≤ 1 := h.count hx
  have h2 := core_card X
  have h3 := h.size hx
  omega

/-- The adjacent pair in the faster core would force an extension
of that core or force the shared exception to be its midpoint. -/
theorem across_count (l : Data n k A G a) (hk : 5 ≤ k) (hd : 0 < d)
    (hx : X ∈ atStep G 1 d) (hy : Y ∈ atStep G 1 (2*d))
    (zx : z ∈ fringe X) (zy : z ∈ fringe Y) :
    (core X ∩ core Y).card ≤ 1 := by
  have h := l.make (by omega : 3*1+2 ≤ k) hd
  have g := l.make (by omega : 3*1+2 ≤ k) (by omega : 0 < 2*d)
  have p := h.line hx
  have q := g.line hy
  have diff : X ≠ Y := by
    intro eq
    have xx := (mem_filter.mp hx).2
    have yy := (mem_filter.mp hy).2
    rw [eq] at xx
    omega
  obtain ⟨e,r⟩ := l.good (mem_union_left A (part hx)) (mem_union_left A (part hy)) diff
  by_contra! bad
  obtain ⟨u,hu,v,hv,lt⟩ := ends bad
  obtain ⟨ux,uy⟩ := mem_inter.mp hu
  obtain ⟨vx,vy⟩ := mem_inter.mp hv
  have uy' := q.next uy vy lt
  have dv := q.sep uy vy lt
  have ux' : u + ((2*d:ℕ):ℤ) ∈ core X := by
    apply p.fills ux vx (by omega) (by omega)
    rw [add_sub_cancel_left,Nat.cast_mul]
    exact dvd_mul_left ..
  have ur : u ∈ X ∩ Y := mem_inter.mpr ⟨core_sub _ ux,core_sub _ uy⟩
  have vr : u + ((2*d:ℕ):ℤ) ∈ X ∩ Y := mem_inter.mpr ⟨core_sub _ ux',core_sub _ uy'⟩
  have ord : u < u + ((2*d:ℕ):ℤ) := by omega
  have er := r.sep ur vr ord
  by_cases same : e = 2*d
  · subst e
    exact (mem_sdiff.mp zy).2 ((core_longest (g.ne hy)).no_extend q r
      inter_subset_right uy ur (mem_inter.mpr ⟨(mem_sdiff.mp zx).1,(mem_sdiff.mp zy).1⟩))
  have pos := r.pos
  have one (w : ℤ) (hw : w ∈ X ∩ Y) (lo : u < w) (hi : w < u + ((2*d:ℕ):ℤ)) :
      w = z := by
    have out : w ∉ core Y := by
      intro bad'
      have := q.sep uy bad' lo
      omega
    exact card_le_one.mp (show (fringe Y).card ≤ 1 from g.count hy)
      w (mem_sdiff.mpr ⟨(mem_inter.mp hw).2,out⟩) z zy
  have left := one _ (r.next ur vr ord) (by omega) (by omega)
  have right := one _ (r.prev ur vr ord) (by omega) (by omega)
  exact (mem_sdiff.mp zx).2 ((show u + (d:ℤ) = z by omega) ▸ p.next ux vx lt)

theorem half_stripe (h : Batch n k 1 d Z G) (hx : X ∈ column G d b) :
    (k-1)/2 ≤ (core X ∩ stripe n (2*d) b).card := by
  obtain ⟨hx,t,ht⟩ := mem_column.mp hx
  have line := h.line hx
  obtain ⟨j,_,eq⟩ := line.exact
  have size := core_size h hx
  rw [eq,seqAP_card _ h.step_pos] at size
  let u := lo (core X)+(t%2)*(d:ℤ)
  have sub : seqAP u (2*d) ((k-1)/2) ⊆ core X ∩ stripe n (2*d) b := by
    intro x hxt
    obtain ⟨i,hi,rfl⟩ := mem_seqAP.mp hxt
    have mem : u + (i:ℤ)*((2*d:ℕ):ℤ) ∈ core X := by
      rw [eq]
      refine mem_seqAP.mpr ⟨(t%2).toNat+2*i,by omega,?_⟩
      unfold u
      push_cast
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ t%2)]
      ring
    refine mem_inter.mpr ⟨mem,mem_stripe.mpr ⟨h.inside hx (core_sub _ mem),?_⟩⟩
    have st : t+ t%2 = 2*(t/2+t%2) := by omega
    refine ⟨t/2+t%2+i,?_⟩
    unfold u
    push_cast
    linear_combination ht + (d:ℤ)*st
  exact le_trans (seqAP_card u (k := (k-1)/2) (Nat.mul_pos (by decide : 0 < 2) h.step_pos)).symm.le
    (card_le_card sub)

theorem parallel (h : Batch n k 1 d Z G) (hx : X ∈ G) (hy : Y ∈ G)
    (ne : X ≠ Y) (zx : z ∈ fringe X) (zy : z ∈ fringe Y) (b : ℤ) :
    ((core X ∩ stripe n (2*d) b) ∩ (core Y ∩ stripe n (2*d) b)).card ≤ 1 := by
  by_contra! bad
  obtain ⟨u,hu,v,hv,lt⟩ := ends bad
  obtain ⟨ux,ur⟩ := mem_inter.mp (mem_inter.mp hu).1
  obtain ⟨vx,vr⟩ := mem_inter.mp (mem_inter.mp hv).1
  have uy := (mem_inter.mp (mem_inter.mp hu).2).1
  have vy := (mem_inter.mp (mem_inter.mp hv).2).1
  have dv := stripe_grid n (2*d) b ur vr
  have gap : ((2*d:ℕ):ℤ) ≤ v-u := Int.le_of_dvd (by omega) dv
  have cut (S : Block) (hs : S ∈ G) (uS : u ∈ core S) (vS : v ∈ core S) :
      v ∈ short d S := by
    refine mem_trim.mpr ⟨vS,?_⟩
    have xx := lo_le uS
    have sf : f S + 1 = 2 := by have := h.count hs; have := h.positive hs; omega
    rw [sf]
    omega
  exact ne (h.exclusive hx hy zx zy (cut X hx ux vx) (cut Y hy uy vy))

end
end Conjectures.Erdos272.Middle.FixedBridge15Cross
