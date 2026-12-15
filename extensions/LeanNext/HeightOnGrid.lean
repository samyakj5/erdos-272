module

public import LeanNext.LargeLabel
public import LeanNext.StarInterval

/-!
Private triples for a label on the lattice of a longest progression.
The proof of this part of the large-height estimate allows arbitrarily
many further points of the row outside the progression.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightOnGrid
open Finset ReserveGrid TriplePrice
open scoped Classical
noncomputable section

variable {X P Q : Block} {y a b i j : ℤ} {d e x : ℕ}

/-- For coprime offsets in units of d, every spanning step divides d. -/
theorem span_divides (lq : Line Q e) (qy : y ∈ Q) (qa : a ∈ Q) (qb : b ∈ Q)
    (da : (a-y).natAbs = d*i.natAbs) (db : (b-y).natAbs = d*j.natAbs)
    (prim : Int.gcd i j = 1) : e ∣ d := by
  have ha := Int.natCast_dvd.mp (lq.divides qy qa)
  have hb := Int.natCast_dvd.mp (lq.divides qy qb)
  rw [Int.gcd_eq_natAbs_gcd_natAbs] at prim
  have h := Nat.dvd_gcd ha hb
  rwa [da,db,Nat.gcd_mul_left,prim,mul_one] at h

/-- Taking every d-spaced term through y gives a line of step d
inside X which meets P and contains y, contradicting maximality. -/
private theorem private_triple (hp : Longest X P) (lp : Line P d)
    (hy : y ∈ X) (out : y ∉ P) (pa : a ∈ P) (pb : b ∈ P) (ne : a ≠ b)
    (da : (a-y).natAbs = d*i.natAbs) (db : (b-y).natAbs = d*j.natAbs)
    (prim : Int.gcd i j = 1) :
    ({y,a,b} : Block) ∈ privateSet X := by
  have core : ({a,b} : Block) ⊆ P := insert_subset pa (singleton_subset_iff.mpr pb)
  have miss : y ∉ ({a,b} : Block) := fun h => out (core h)
  refine mem_private.mpr ⟨insert_subset hy (core.trans hp.sub),?_,?_⟩
  · rw [card_insert_of_notMem miss,card_pair ne]
  rintro ⟨Q,sq,⟨e,lq⟩,part⟩
  have qy : y ∈ Q := part (by simp)
  have qa : a ∈ Q := part (by simp)
  have qb : b ∈ Q := part (by simp)
  have ed := span_divides lq qy qa qb da db prim
  have hit : joins X y a e := ⟨Q,sq,lq,qy,qa⟩
  have dv : d ∣ (a-y).natAbs := by rw [da]; exact dvd_mul_right ..
  obtain ⟨R,sr,lr,ry,ra⟩ := PairRay.subray hit ed dv lp.pos
  exact out (hp.no_extend lp lr sr pa ra ry)

/-- Either order of the core works. In both cases the two positive
distance indices are recovered by sorting the two terms other than y. -/
private theorem count (hp : Longest X P) (lp : Line P d)
    (hy : y ∈ X) (out : y ∉ P) (f : ℤ → ℤ) (inj : Function.Injective f)
    (inside : ∀ i ∈ StarInterval.stripe x P.card, f i ∈ P)
    (dist : ∀ i, (f i-y).natAbs = d*i.natAbs) :
    StarInterval.same x P.card ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
  rw [StarInterval.same_eq,PairWindow.primitiveCount]
  apply count_inj (fun p : Pair => ({y,f p.1,f p.2} : Block))
  · intro p h
    obtain ⟨h,hg⟩ := mem_sift.mp h
    obtain ⟨ha,hb,lt⟩ := mem_pairs.mp h
    have pa := inside _ ha
    have pb := inside _ hb
    have sub : ({f p.1,f p.2} : Block) ⊆ P := insert_subset pa (singleton_subset_iff.mpr pb)
    exact mem_filter.mpr ⟨private_triple hp lp hy out pa pb (fun he => lt.ne (inj he))
      (dist _) (dist _) hg,mem_insert_self _ _,
      insert_subset (mem_insert_self _ _) (fun _ ht => mem_insert_of_mem (sub ht))⟩
  intro p h q k same
  obtain ⟨ha,hb,lt⟩ := mem_pairs.mp (mem_sift.mp h).1
  have lt' := (mem_pairs.mp (mem_sift.mp k).1).2.2
  change ({y,f p.1,f p.2} : Block) = {y,f q.1,f q.2} at same
  have recover (i : ℤ) (pi : f i ∈ P) (mem : f i ∈ ({y,f p.1,f p.2} : Block)) :
      i = q.1 ∨ i = q.2 := by
    rw [same,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with eq|eq|eq
    · exact (out (eq ▸ pi)).elim
    · exact .inl (inj eq)
    exact .inr (inj eq)
  have h1 := recover p.1 (inside _ ha) (by simp)
  have h2 := recover p.2 (inside _ hb) (by simp)
  exact Prod.ext (by omega) (by omega)

private theorem stripe_mem (hi : i ∈ StarInterval.stripe x P.card) :
    (x : ℤ) < i ∧ i ≤ (x : ℤ) + P.card := by
  simpa only [StarInterval.stripe,Plane.seg,mem_Ioc,Nat.cast_add] using hi

/-- The distances in units of d run through one positive interval.
Its far end is at most 298 on the board of length 299. -/
theorem lower_of_onGrid (hp : Longest X P) (lp : Line P d) (boardX : X ⊆ board 299)
    (hy : y ∈ X) (out : y ∉ P) (onGrid : (d : ℤ) ∣ y-lo P)
    (size : 0 < P.card) :
    ∃ x : ℕ, x+P.card ≤ 298 ∧ StarInterval.same x P.card ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card := by
  let l := idx y d (lo P)
  let r := idx y d (hi P)
  have ne := card_pos.mp size
  have lower : pix y d l = lo P := pix_idx (by simpa using dvd_neg.mpr onGrid)
  have upper : pix y d r = hi P :=
    pix_idx (by simpa using dvd_sub (lp.divides (lo_mem ne) (hi_mem ne)) onGrid)
  have hd := lp.pos
  have width : r-l = (P.card : ℤ)-1 := by
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
    calc
      (d : ℤ)*(r-l) = pix y d r - pix y d l := by unfold pix; ring
      _ = _ := by rw [upper,lower,lp.width,mul_comm]
  have inside (i : ℤ) (li : l ≤ i) (ir : i ≤ r) : pix y d i ∈ P := by
    refine lp.fills (lo_mem ne) (hi_mem ne) ?_ ?_ ?_
    · rw [← lower]
      exact (pix_le hd).mpr li
    · rw [← upper]
      exact (pix_le hd).mpr ir
    rw [← lower,show pix y d i - pix y d l = (d : ℤ)*(i-l) by unfold pix; ring]
    exact dvd_mul_right ..
  have side : 0 < l ∨ r < 0 := by
    by_contra! h
    exact out (by simpa using inside 0 h.1 h.2)
  have by' := mem_board.mp (boardX hy)
  rcases side with left|right
  · have bound : r ≤ 298 := by
      by_contra! h
      have cmp := (pix_le (c := y) hd).mpr (show (299 : ℤ) ≤ r by omega)
      rw [upper,pix] at cmp
      have := mem_board.mp (boardX (hp.sub (hi_mem ne)))
      omega
    refine ⟨(l-1).toNat,by omega,count hp lp hy out (pix y d) (pix_inj y hd) ?_ ?_⟩
    · intro i hi
      have := stripe_mem hi
      exact inside i (by omega) (by omega)
    intro i
    rw [pix,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast]
  · have bound : -298 ≤ l := by
      by_contra! h
      have cmp := (pix_le (c := y) hd).mpr (show l ≤ (-299 : ℤ) by omega)
      rw [lower,pix] at cmp
      have := mem_board.mp (boardX (hp.sub (lo_mem ne)))
      omega
    refine ⟨(-r-1).toNat,by omega,count hp lp hy out (fun i => pix y d (-i)) ?_ ?_ ?_⟩
    · intro i j he
      have := pix_inj y hd he
      omega
    · intro i hi
      have := stripe_mem hi
      exact inside (-i) (by omega) (by omega)
    intro i
    rw [pix,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg]

theorem lower (hp : Longest X P) (lp : Line P d) (boardX : X ⊆ board 299)
    (hy : y ∈ X) (out : y ∉ P) (onGrid : (d : ℤ) ∣ y-lo P)
    (size : 15 ≤ P.card) :
    ∃ x : ℕ, x+P.card ≤ 298 ∧ StarInterval.same x P.card ≤
      ((privateSet X).filter fun T => y ∈ T ∧ T ⊆ insert y P).card :=
  lower_of_onGrid hp lp boardX hy out onGrid (by omega)

end
end Conjectures.Erdos272.Middle.HeightOnGrid
