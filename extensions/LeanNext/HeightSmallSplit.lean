module

public import LeanNext.HeightCharge

/-!
Proposition pairs-pre in paper/tex/pairs.tex, the large-height case with at
most one pair. This is a direct alternative to the finite calculation after
equation pairs-large when two ordinary avoiders touch opposite ends of the
right component. The count does not need a restriction on the number of pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightSmallSplit
open Finset WorstPoint AvoidanceHeight
open scoped Classical
noncomputable section

variable {F G : Family} {S A B H K : Block} {n m : ℕ} {c x : ℤ}

private theorem split_le {u v : ℕ} (T : Family) (p : Block → Prop)
    (yes : ∀ G ⊆ T, (∀ S ∈ G, p S) → G.card ≤ u)
    (no : ∀ G ⊆ T, (∀ S ∈ G, ¬ p S) → G.card ≤ v) :
    T.card ≤ u + v := by
  rw [← card_filter_add_card_filter_not (s := T) p]
  exact add_le_add (yes _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
    (no _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))

private theorem unit_trace (hf : Good F) (hS : S ∈ gaps F c)
    (hH : H ∈ avoids F c) (hl : Line H 1)
    (he : (edges (S ∩ H)).Nonempty) : Line (S ∩ H) 1 := by
  obtain ⟨hs,hbad⟩ := mem_crooked.mp hS
  have hne : S ≠ H := fun e => hbad (e.symm ▸ hl.ap)
  obtain ⟨d,hd⟩ := hf (avoids_sub F c hs) (avoids_sub F c hH) hne
  obtain ⟨z,hz⟩ := he
  obtain ⟨h₁,h₂⟩ := edge_iff.mp hz
  have hsep := hd.sep h₁ h₂ (by omega)
  have hpos := hd.pos
  exact (show d = 1 by omega) ▸ hd

/-- A row with an edge common to the two traces has both traces inside
a single run. Its trace on the full component is therefore an interval. -/
private theorem common_trace (hf : Good F) (hS : S ∈ gaps F c)
    (hH : H ∈ avoids F c) (hl : Line H 1)
    (hK : K ∈ avoids F c) (kl : Line K 1)
    (line : Line A 1) (left : H ⊆ A) (cover : A ⊆ H ∪ K)
    (he : (edges (S ∩ H) ∩ edges (S ∩ K)).Nonempty) : Line (S ∩ A) 1 := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨zl,zr⟩ := mem_inter.mp hz
  have lh := unit_trace hf hS hH hl ⟨z,zl⟩
  have rk := unit_trace hf hS hK kl ⟨z,zr⟩
  have rl := run_line (HeightCharge.edge_sub zl)
  have sub : S ∩ A ⊆ run S z := by
    intro t ht
    obtain ⟨ts,ta⟩ := mem_inter.mp ht
    rcases mem_union.mp (cover ta) with h | h
    · exact sub_run lh.ap inter_subset_left zl (mem_inter.mpr ⟨ts,h⟩)
    exact sub_run rk.ap inter_subset_left zr (mem_inter.mpr ⟨ts,h⟩)
  obtain ⟨zs,zh⟩ := mem_inter.mp (edge_iff.mp zl).1
  refine ⟨Nat.one_pos, ⟨z,mem_inter.mpr ⟨zs,left zh⟩⟩, fun _ _ => by simp, ?_⟩
  intro u v w hu hv h₁ h₂ hd
  exact mem_inter.mpr ⟨run_sub S z (rl.fills (sub hu) (sub hv) h₁ h₂ hd),
    line.fills (mem_inter.mp hu).2 (mem_inter.mp hv).2 h₁ h₂ hd⟩

/-- When the entire trace contributes, even the shortest allowed rows
supply the charge. -/
private theorem exclusive (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m)
    (hH : H ∈ avoids F c) (hl : Line H 1) (sub : G ⊆ gaps F c)
    (hit : ∀ S ∈ G, (edges (S ∩ H)).Nonempty)
    (pool : ∀ S ∈ G, edges (S ∩ H) ⊆ B) : G.card ≤ B.card := by
  have lines (S : Block) (hs : S ∈ G) := unit_trace hf (sub hs) hH hl (hit S hs)
  apply HeightCharge.charged hf hb hc sub (off hb hH) lines
  intro S hs
  rw [inter_eq_left.mpr (pool S hs)]
  have he := interval_edges (lines S hs)
  have hs' := hm S (mem_crooked.mp (sub hs)).1
  have hh := hm H hH
  omega

private theorem strip_arith {l r : ℤ} {s a t b : ℕ}
    (ht : n+3 ≤ 2*m) (hc : c + m ≤ (n : ℤ)) (hs : m ≤ s)
    (hl : c+1 ≤ l) (hr : r ≤ (n : ℤ)) (hw : r-l = (t : ℤ)-1)
    (ha : (n : ℤ) - c ≤ a) (hsub : t ≤ s)
    (hb : min (r-1) (c+m-2) + 1 - max l ((n : ℤ)-m+2) ≤ (b : ℤ)) :
    b + s + a ≥ n + t := by
  omega

/-- Even after restricting to the central edge positions, an interval
trace on the full component contributes at least one unit of charge. -/
private theorem central_size (ht : n+3 ≤ 2*m) (hc : c + m ≤ (n : ℤ))
    (hs : m ≤ S.card) (hA : A = Icc (c+1) (n : ℤ)) (hl : Line (S ∩ A) 1) :
    (edges (S ∩ A) ∩ Icc ((n : ℤ)-m+2) (c+m-2)).card + S.card + A.card ≥
      n + (S ∩ A).card := by
  let Y := S ∩ A
  have left : c+1 ≤ lo Y := by
    have h : lo Y ∈ A := (mem_inter.mp (lo_mem hl.ne)).2
    rw [hA] at h
    exact (mem_Icc.mp h).1
  have right : hi Y ≤ (n : ℤ) := by
    have h : hi Y ∈ A := (mem_inter.mp (hi_mem hl.ne)).2
    rw [hA] at h
    exact (mem_Icc.mp h).2
  have width : hi Y - lo Y = (Y.card : ℤ) - 1 := by
    simpa only [Nat.cast_one,mul_one] using hl.width
  have ha : (n : ℤ) - c ≤ A.card := by
    rw [hA,Int.card_Icc]
    omega
  have sub : Icc (max (lo Y) ((n : ℤ)-m+2)) (min (hi Y-1) (c+m-2)) ⊆
      edges Y ∩ Icc ((n : ℤ)-m+2) (c+m-2) := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
    obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
    obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
    have rightHere : z ≤ hi Y := by omega
    have leftNext : lo Y ≤ z+1 := by omega
    have rightNext : z+1 ≤ hi Y := by omega
    refine mem_inter.mpr ⟨edge_iff.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨h₄,h₆⟩⟩
    · exact hl.fills (lo_mem hl.ne) (hi_mem hl.ne) h₃ rightHere (by simp)
    exact hl.fills (lo_mem hl.ne) (hi_mem hl.ne) leftNext rightNext (by simp)
  have hb := card_le_card sub
  rw [Int.card_Icc] at hb
  apply strip_arith ht hc hs left right width ha (card_le_card inter_subset_left)
  change min (hi Y-1) (c+m-2) + 1 - max (lo Y) ((n : ℤ)-m+2) ≤
    ((edges Y ∩ Icc ((n : ℤ)-m+2) (c+m-2)).card : ℤ)
  omega

private theorem in_trace (hs : x ∈ edges S) (hl : Line H 1)
    (h₁ : lo H ≤ x) (h₂ : x < hi H) : x ∈ edges (S ∩ H) := by
  obtain ⟨hx,hy⟩ := edge_iff.mp hs
  exact edge_iff.mpr ⟨mem_inter.mpr ⟨hx,
    hl.fills (lo_mem hl.ne) (hi_mem hl.ne) h₁ h₂.le (by simp)⟩,
    mem_inter.mpr ⟨hy,hl.fills (lo_mem hl.ne) (hi_mem hl.ne)
      (by omega) (by omega) (by simp)⟩⟩

private theorem total {a b : ℤ} {u h k : ℕ}
    (ht : n+3 ≤ 2*m) (hc : 1 ≤ c) (hb : c+1 ≤ b) (ha : a ≤ (n : ℤ))
    (h₁ : m ≤ h) (h₂ : m ≤ k) (hw : a - (c+1) = (h : ℤ)-1)
    (kw : (n : ℤ) - b = (k : ℤ)-1)
    (count : u ≤ (Icc ((n : ℤ)-m+2) (c+m-2)).card +
      ((Icc (c+1) (b-1)).card + ((Icc a ((n : ℤ)-1)).card + (Icc 1 (c-1)).card))) :
    u + (h-m+1) + (k-m+1) ≤ n-1 := by
  simp only [Int.card_Icc] at count
  omega

/-- Two ordinary avoiders reaching opposite ends of the right component
can both be paid for alongside all crooked avoiders. They may coincide.
An edge in the common trace takes priority over either one-sided case. -/
theorem dual (hf : Good F) (hb : Inside n F) (hc : c ∈ board n)
    (hm : ∀ S ∈ avoids F c, m ≤ S.card) (ht : n+3 ≤ 2*m)
    (hH : H ∈ avoids F c) (hline : Line H 1) (ha : lo H = c+1)
    (hK : K ∈ avoids F c) (kline : Line K 1) (kb : hi K = n) :
    (gaps F c).card + (H.card-m+1) + (K.card-m+1) ≤ n-1 := by
  have cp := (mem_board.mp hc).1
  have cn := (mem_board.mp hc).2
  have hsize := hm H hH
  have ksize := hm K hK
  have hw := hline.width
  have kw := kline.width
  rw [ha,Nat.cast_one,mul_one] at hw
  rw [kb,Nat.cast_one,mul_one] at kw
  have left : c+1 ≤ lo K := by
    by_contra! h
    exact (mem_avoids.mp hK).2 (kline.fills (lo_mem kline.ne) (hi_mem kline.ne)
      (by omega) (by omega) (by simp))
  have right : hi H ≤ (n : ℤ) :=
    (mem_board.mp (hb (avoids_sub F c hH) (hi_mem hline.ne))).2
  have wide : c + m ≤ (n : ℤ) := by omega
  have overlap : lo K ≤ hi H := by omega
  let A := Icc (c+1) (n : ℤ)
  have line : Line A 1 := ap_Icc (by omega)
  have offA : A ⊆ (board n).erase c := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    exact mem_erase.mpr ⟨by omega,mem_board.mpr ⟨by omega,h₂⟩⟩
  have incl : H ⊆ A := by
    intro x hx
    have h := lo_le hx
    exact mem_Icc.mpr ⟨by omega,(le_hi hx).trans right⟩
  have cover : A ⊆ H ∪ K := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    rcases le_total x (hi H) with h | h
    · exact mem_union_left _ (hline.fills (lo_mem hline.ne) (hi_mem hline.ne)
        (by omega) h (by simp))
    exact mem_union_right _ (kline.fills (lo_mem kline.ne) (hi_mem kline.ne)
      (overlap.trans h) (by omega) (by simp))
  apply total ht cp left right hsize ksize hw kw
  apply split_le _ (fun S => (edges (S ∩ H) ∩ edges (S ∩ K)).Nonempty)
  · intro G sub both
    have lines (S : Block) (hs : S ∈ G) :=
      common_trace hf (sub hs) hH hline hK kline line incl cover (both S hs)
    apply HeightCharge.charged hf hb hc sub offA lines
    intro S hs
    exact central_size ht wide (hm S (mem_crooked.mp (sub hs)).1) rfl (lines S hs)
  intro T subT separate
  apply split_le _ (fun S => (edges (S ∩ H)).Nonempty)
  · intro G sub hit
    apply exclusive hf hb hc hm ht hH hline (sub.trans subT) hit
    intro S hs x hx
    obtain ⟨hx₁,hx₂⟩ := edge_iff.mp hx
    have lower := lo_le (mem_inter.mp hx₁).2
    have upper := le_hi (mem_inter.mp hx₂).2
    refine mem_Icc.mpr ⟨by omega,?_⟩
    by_contra! h
    exact separate S (sub hs) ⟨x,mem_inter.mpr ⟨hx,
      in_trace (HeightCharge.edge_sub hx) kline (by omega) (by omega)⟩⟩
  intro V subV missH
  apply split_le _ (fun S => (edges (S ∩ K)).Nonempty)
  · intro G sub hit
    apply exclusive hf hb hc hm ht hK kline ((sub.trans subV).trans subT) hit
    intro S hs x hx
    obtain ⟨hx₁,hx₂⟩ := edge_iff.mp hx
    have lower := lo_le (mem_inter.mp hx₁).2
    have upper := le_hi (mem_inter.mp hx₂).2
    refine mem_Icc.mpr ⟨?_,by omega⟩
    by_contra! h
    exact missH S (sub hs) ⟨x,in_trace (HeightCharge.edge_sub hx) hline (by omega) h⟩
  intro G sub missK
  have all : G ⊆ gaps F c := (sub.trans subV).trans subT
  apply pool_count hf hb hc hm ht all
  intro S hs x hx
  have inside := off hb (mem_crooked.mp (all hs)).1
  obtain ⟨hx₁,hx₂⟩ := edge_iff.mp hx
  obtain ⟨hne,hx'⟩ := mem_erase.mp (inside hx₁)
  have lower := (mem_board.mp hx').1
  have upper := (mem_board.mp (mem_erase.mp (inside hx₂)).2).2
  refine mem_Icc.mpr ⟨lower,?_⟩
  by_contra! h
  by_cases hlt : x < hi H
  · exact missH S (sub hs) ⟨x,in_trace hx hline (by omega) hlt⟩
  exact missK S hs ⟨x,in_trace hx kline (by omega) (by omega)⟩

end
end Conjectures.Erdos272.Middle.HeightSmallSplit
