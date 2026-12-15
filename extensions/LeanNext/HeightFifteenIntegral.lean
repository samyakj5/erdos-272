module

public import LeanNext.FixedBridge15Grid

/-! paper/tex/large.tex, Proposition lg:high and the mixed-label case of
paper/tex/large-tables.tex, lines 1065–1069. Measure the distances from
the integral label in units of the core step. Any progression through
that label and two core points must bridge the full gap in one step.
Thus offsets whose gcd is less than the gap give private triples. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HeightFifteenIntegral
open Finset TriplePrice
open scoped Classical
noncomputable section

variable {X P Q : Block} {y z a b : ℤ} {d e g : ℕ}

def usable (g : ℕ) : Pool :=
  (pairs (Icc (g:ℤ) ((g:ℤ)+12))).filter fun p => Int.gcd p.1 p.2 < g

set_option maxRecDepth 9000 in
set_option maxHeartbeats 8000000 in
theorem verified : ∀ g ∈ Icc 2 11, (if g = 2 then 50 else 60) ≤ (usable g).card := by
  decide +kernel

private theorem sole (lp : Line P d) (eq : X \ P = {y,z})
    (gy : (d:ℤ) ∣ y-lo P) :
    ∀ a ∈ X, ∀ b ∈ X, ¬ (d:ℤ) ∣ a-lo P → ¬ (d:ℤ) ∣ b-lo P → a = b := by
  have unique (w : ℤ) (hw : w ∈ X) (off : ¬ (d:ℤ) ∣ w-lo P) : w = z := by
    have ex : w ∈ X \ P := mem_sdiff.mpr ⟨hw,fun h => off (lp.divides (lo_mem lp.ne) h)⟩
    rw [eq,mem_insert,mem_singleton] at ex
    exact ex.resolve_left (fun h => off (h.symm ▸ gy))
  exact fun a ha b hb oa ob => (unique a ha oa).trans (unique b hb ob).symm

private theorem step_lower (hp : Longest X P) (lp : Line P d)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P)
    (dist : ∀ w ∈ P, d*g ≤ (w-y).natAbs)
    (lq : Line Q e) (sq : Q ⊆ X) (qy : y ∈ Q)
    (pa : a ∈ P) (pb : b ∈ P) (qa : a ∈ Q) (qb : b ∈ Q) (ne : a ≠ b) :
    d*g ≤ e := by
  have h : y ∈ X \ P := by rw [eq]; simp
  obtain ⟨hy,out⟩ := mem_sdiff.mp h
  have all : ∀ w ∈ Q, (d:ℤ) ∣ w-lo P := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact FixedBridge15Grid.grid hp lp hy out gy (sole lp eq gy) lq sq qy pa pb qa qb lt
    exact FixedBridge15Grid.grid hp lp hy out gy (sole lp eq gy) lq sq qy pb pa qb qa gt
  have core (w : ℤ) (hw : w ∈ Q) (diff : w ≠ y) : w ∈ P := by
    by_contra miss
    have ext := mem_sdiff.mpr ⟨sq hw,miss⟩
    rw [eq,mem_insert,mem_singleton] at ext
    exact off (ext.resolve_left diff ▸ all w hw)
  have pos := lq.pos
  rcases lt_or_gt_of_ne (show y ≠ a from fun h => out (h.symm ▸ pa)) with lt|gt
  · have := dist _ (core _ (lq.next qy qa lt) (by omega))
    omega
  have := dist _ (core _ (lq.prev qa qy gt) (by omega))
  omega

private theorem count (hp : Longest X P) (lp : Line P d)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P)
    (small : 2 ≤ g) (dist : ∀ w ∈ P, d*g ≤ (w-y).natAbs)
    (f : ℤ → ℤ) (inj : Function.Injective f)
    (inside : ∀ i ∈ Icc (g:ℤ) ((g:ℤ)+12), f i ∈ P)
    (offset : ∀ i, (f i-y).natAbs = d*i.natAbs) :
    (usable g).card ≤ (LargeHeightTwo.marks X P y).card := by
  have h : y ∈ X \ P := by rw [eq]; simp
  obtain ⟨hy,out⟩ := mem_sdiff.mp h
  apply count_inj (fun p : Pair => ({y,f p.1,f p.2} : Block))
  · intro p hit
    obtain ⟨ht,good⟩ := mem_filter.mp hit
    obtain ⟨hi,hj,lt⟩ := mem_pairs.mp ht
    have pa := inside _ hi
    have pb := inside _ hj
    have ne : f p.1 ≠ f p.2 := fun h => lt.ne (inj h)
    have sub : ({f p.1,f p.2} : Block) ⊆ P := insert_subset pa (singleton_subset_iff.mpr pb)
    have miss : y ∉ ({f p.1,f p.2} : Block) := fun h => out (sub h)
    refine mem_filter.mpr ⟨?_,mem_insert_self _ _,insert_subset (mem_insert_self _ _)
      (fun _ ht => mem_insert_of_mem (sub ht))⟩
    refine mem_private.mpr ⟨insert_subset hy (sub.trans hp.sub),?_,?_⟩
    · rw [card_insert_of_notMem miss,card_pair ne]
    rintro ⟨Q,sq,⟨e,lq⟩,part⟩
    have qy : y ∈ Q := part (by simp)
    have qa : f p.1 ∈ Q := part (by simp)
    have qb : f p.2 ∈ Q := part (by simp)
    have low := step_lower hp lp eq gy off dist lq sq qy pa pb qa qb ne
    have ha := Int.natCast_dvd.mp (lq.divides qy qa)
    have hb := Int.natCast_dvd.mp (lq.divides qy qb)
    have div := Nat.dvd_gcd ha hb
    rw [offset,offset,Nat.gcd_mul_left] at div
    rw [Int.gcd_eq_natAbs_gcd_natAbs] at good
    have pos : 0 < p.1.natAbs := by have := mem_Icc.mp hi; omega
    have upper := Nat.le_of_dvd
      (Nat.mul_pos lp.pos (Nat.gcd_pos_of_pos_left _ pos)) div
    exact (Nat.mul_lt_mul_of_pos_left good lp.pos).not_ge (low.trans upper)
  intro p h q k same
  obtain ⟨ha,hb,lt⟩ := mem_pairs.mp (mem_filter.mp h).1
  have lt' := (mem_pairs.mp (mem_filter.mp k).1).2.2
  change ({y,f p.1,f p.2} : Block) = {y,f q.1,f q.2} at same
  have recover (i : ℤ) (pi : f i ∈ P) (mem : f i ∈ ({y,f p.1,f p.2} : Block)) :
      i = q.1 ∨ i = q.2 := by
    rw [same,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with e|e|e
    · exact (out (e ▸ pi)).elim
    · exact .inl (inj e)
    exact .inr (inj e)
  have h1 := recover p.1 (inside _ ha) (by simp)
  have h2 := recover p.2 (inside _ hb) (by simp)
  exact Prod.ext (by omega) (by omega)

private theorem close (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P)
    (near : FixedBridge15Grid.Close P d y) :
    ∃ g ∈ Icc 2 11, (g = 2 → lo P = y+2*(d:ℤ) ∨ hi P = y-2*(d:ℤ)) ∧
      (usable g).card ≤ (LargeHeightTwo.marks X P y).card := by
  let l := idx y d (lo P)
  let r := idx y d (hi P)
  have lower : pix y d l = lo P := pix_idx (by simpa using dvd_neg.mpr gy)
  have upper : pix y d r = hi P :=
    pix_idx (by simpa using dvd_sub (lp.divides (lo_mem lp.ne) (hi_mem lp.ne)) gy)
  have hd := lp.pos
  have width : r-l = 12 := by
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
    calc
      (d : ℤ)*(r-l) = pix y d r - pix y d l := by unfold pix; ring
      _ = _ := by rw [upper,lower,lp.width,size]; ring
  have inside (i : ℤ) (li : l ≤ i) (ir : i ≤ r) : pix y d i ∈ P := by
    refine lp.fills (lo_mem lp.ne) (hi_mem lp.ne) ?_ ?_ ?_
    · rw [← lower]
      exact (pix_le hd).mpr li
    · rw [← upper]
      exact (pix_le hd).mpr ir
    rw [← lower,show pix y d i - pix y d l = (d : ℤ)*(i-l) by unfold pix; ring]
    exact dvd_mul_right ..
  rcases near with left|right
  · have small := (pix_le (c := y) hd).mp (show pix y d 2 ≤ pix y d l by
      rw [lower,pix,mul_comm]; exact left.1)
    have big := (pix_le (c := y) hd).mp (show pix y d l ≤ pix y d 11 by
      rw [lower,pix,mul_comm]; exact left.2)
    refine ⟨l.toNat,mem_Icc.mpr (by omega),?_,
      count hp lp eq gy off (by omega : 2 ≤ l.toNat) ?_ (pix y d) (pix_inj y hd) ?_ ?_⟩
    · intro h
      left
      rw [← lower,show l=2 by omega,pix,mul_comm]
    · intro a ha
      have bd := lo_le ha
      have start : lo P = y + (↑(d*l.toNat : ℕ) : ℤ) := by
        rw [← lower,pix,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ l)]
      omega
    · intro i hi
      have := mem_Icc.mp hi
      exact inside i (by omega) (by omega)
    intro i
    rw [pix,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast]
  have small := (pix_le (c := y) hd).mp (show pix y d (-11) ≤ pix y d r by
    rw [upper,pix,mul_neg,mul_comm,← sub_eq_add_neg]; exact right.1)
  have big := (pix_le (c := y) hd).mp (show pix y d r ≤ pix y d (-2) by
    rw [upper,pix,mul_neg,mul_comm,← sub_eq_add_neg]; exact right.2)
  refine ⟨(-r).toNat,mem_Icc.mpr (by omega),?_,
    count hp lp eq gy off (by omega : 2 ≤ (-r).toNat) ?_ (fun i => pix y d (-i)) ?_ ?_ ?_⟩
  · intro h
    right
    rw [← upper,show r = -2 by omega,pix,mul_neg,mul_comm,← sub_eq_add_neg]
  · intro a ha
    have bd := le_hi ha
    have finish : hi P = y - (↑(d*(-r).toNat : ℕ) : ℤ) := by
      rw [← upper,pix,Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0 ≤ -r),mul_neg]
      ring
    omega
  · intro i j h
    have := pix_inj y hd h
    omega
  · intro i hi
    have := mem_Icc.mp hi
    exact inside (-i) (by omega) (by omega)
  intro i
  rw [pix,add_sub_cancel_left,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg]

theorem mixed60 (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (_two : X.card = P.card+2) (_boardX : X ⊆ board 299)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P)
    (far : lo P ≠ y+2*(d:ℤ) ∧ hi P ≠ y-2*(d:ℤ)) :
    60 ≤ (LargeHeightTwo.marks X P y).card := by
  by_cases near : FixedBridge15Grid.Close P d y
  · obtain ⟨g,hg,edge,h⟩ := close hp lp size eq gy off near
    have val := verified g hg
    rw [ite_eq_right (show g ≠ 2 from fun e => (edge e).elim far.1 far.2)] at val
    exact val.trans h
  have h : y ∈ X \ P := by rw [eq]; simp
  obtain ⟨hy,out⟩ := mem_sdiff.mp h
  refine (show 60 ≤ 77 by decide).trans
    (FixedBridge15Grid.far hp lp size hy out gy ?_ (sole lp eq gy))
  intro a ha outside grid
  have ext := mem_sdiff.mpr ⟨ha,outside⟩
  rw [eq,mem_insert,mem_singleton] at ext
  rcases ext with rfl|rfl
  · exact near
  exact (off grid).elim

theorem mixed (hp : Longest X P) (lp : Line P d) (size : P.card = 13)
    (two : X.card = P.card+2) (boardX : X ⊆ board 299)
    (eq : X \ P = {y,z}) (gy : (d:ℤ) ∣ y-lo P) (off : ¬ (d:ℤ) ∣ z-lo P) :
    50 ≤ (LargeHeightTwo.marks X P y).card := by
  by_cases near : FixedBridge15Grid.Close P d y
  · obtain ⟨g,hg,_,h⟩ := close hp lp size eq gy off near
    have val := verified g hg
    split at val <;> omega
  have hd := lp.pos
  have far : lo P ≠ y+2*(d:ℤ) ∧ hi P ≠ y-2*(d:ℤ) := by
    unfold FixedBridge15Grid.Close at near
    omega
  exact (show 50 ≤ 60 by decide).trans (mixed60 hp lp size two boardX eq gy off far)

end
end Conjectures.Erdos272.Middle.HeightFifteenIntegral
