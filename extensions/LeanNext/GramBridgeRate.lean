module

public import LeanNext.GramBridgeCells

/-!
Reassemble the left and right counts without estimating the
imbalance of the pivot. A trial limit u on the number of failed
positions apart from the pivot gives a linear price for all
deficits up to u times the complementary width.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset ShortBound Holes
open scoped BigOperators Classical
noncomputable section

variable {n d t l r L R x y b m D u : ℕ} {A : Family} {a : ℤ}

private theorem sides (h : Atlas n A a) :
    (missing n A a).card + A.card = a.toNat*((n:ℤ)+1-a).toNat := by
  have inj : Set.InjOn cell (↑A : Set Block) := by
    intro S hs T ht eq
    exact (h.line hs).ext (h.line ht) (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have sub : A.image cell ⊆ Icc 1 a ×ˢ Icc a (n:ℤ) := by
    intro q hq
    obtain ⟨J,hj,rfl⟩ := mem_image.mp hq
    have l := mem_board.mp (h.inside hj (lo_mem (h.line hj).ne))
    have r := mem_board.mp (h.inside hj (hi_mem (h.line hj).ne))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨l.1,lo_le (h.centre hj)⟩,
      mem_Icc.mpr ⟨le_hi (h.centre hj),r.2⟩⟩
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injOn inj,card_product,Int.card_Icc,Int.card_Icc] at eq
  rw [add_sub_cancel_right] at eq
  exact eq

private theorem total_failed (n d : ℕ) (A : Family) (a : ℤ) :
    (failed n d A a).card ≤ (badL n d A a).card + (badR n d A a).card + 1 := by
  have sub : failed n d A a ⊆ (badL n d A a ∪ badR n d A a) ∪ {a} := by
    intro y hy
    obtain ⟨hy,hno⟩ := mem_filter.mp hy
    obtain ⟨yl,yh⟩ := mem_board.mp hy
    rcases lt_trichotomy y a with left|eq|right
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_Ico.mpr ⟨yl,left⟩,fun good => hno (.inl ⟨left,good⟩)⟩))
    · exact mem_union_right _ (mem_singleton.mpr eq)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨right,yh⟩,fun good => hno (.inr ⟨right,good⟩)⟩))
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  rw [card_singleton]
  exact Nat.add_le_add_right (card_union_le ..) _

private theorem remove (hu : u < b) (price : D ≤ u*(2*b-u)) :
    D < b^2 := by
  have e := Nat.sub_add_cancel (show u ≤ 2*b by omega)
  have a := Nat.mul_lt_mul_of_pos_left hu (show 0 < b-u by omega)
  have f := Nat.sub_add_cancel hu.le
  nlinarith only [a,price,congrArg (fun i => i*u) e,congrArg (fun i => i*u) f,
    congrArg (fun i => i*b) f]

private theorem geometry (width : L+R = b+2*t) (eq : D+4*(L*R) = (L+R)^2+4*m)
    (low : D < b^2) :
    t < L ∧ t < R ∧ m < (L-t)*(R-t) := by
  have full : (L+R)^2 = (b+2*t)^2 := congrArg (fun z => z^2) width
  have large : t*L + t*R + m < L*R + t*t := by
    nlinarith only [low,eq,full,congrArg (fun v => v*t) width]
  have lpos : t < L := by
    by_contra! bad
    have le : t ≤ R := by omega
    zify at large bad le
    nlinarith only [large,mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr le),
      Int.natCast_nonneg m]
  have rpos : t < R := by
    by_contra! bad
    zify at large bad lpos
    nlinarith only [large,mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr lpos.le),
      Int.natCast_nonneg m]
  refine ⟨lpos,rpos,?_⟩
  zify [lpos.le,rpos.le] at large ⊢
  linarith only [large]

private theorem quadratic (width : L+R = b+2*t)
    (eq : D+4*(L*R) = (L+R)^2+4*m)
    (lt : t < L) (rt : t < R)
    (xl : x ≤ L-t) (yr : y ≤ R-t)
    (charge : x*(R-t)+(L-t)*y ≤ m+x*y) :
    b^2 ≤ D+(b-(x+y))^2 := by
  have el := Nat.sub_add_cancel lt.le
  have er := Nat.sub_add_cancel rt.le
  have sum : L-t+(R-t) = b := by omega
  have gain : (L-t)*(R-t) ≤ m+(L-t-x)*(R-t-y) := by
    zify [xl,yr,lt.le,rt.le] at charge ⊢
    linarith only [charge]
  have am : 4*((L-t-x)*(R-t-y)) ≤ (b-(x+y))^2 := by
    rw [show b-(x+y) = (L-t-x)+(R-t-y) by omega]
    have bound (u v : ℕ) : 4*(u*v) ≤ (u+v)^2 := by
      nlinarith only [sq_nonneg ((u:ℤ)-v)]
    exact bound _ _
  have e' : 4*((L-t)*(R-t))+D = b^2+4*m := by
    rw [← sum]
    zify [lt.le,rt.le] at eq ⊢
    linarith only [eq]
  omega

private theorem finish (hu : u < b) (price : D ≤ u*(2*b-u)) {z : ℕ}
    (hz : z ≤ b) (area : b^2 ≤ D+(b-z)^2) :
    (2*b-u)*z ≤ D := by
  have hu' : u ≤ 2*b := by omega
  have cmp : z*(2*b-z) ≤ D := by
    have hex : z ≤ 2*b := by omega
    zify [hz,hex] at area ⊢
    nlinarith only [area]
  have bound : z ≤ u := by
    by_contra! large
    have hz' : z ≤ 2*b := by omega
    zify [hu',hz'] at cmp price large hz hu
    nlinarith only [cmp,price,mul_pos (sub_pos.mpr large)
      (show 0 < 2*(b:ℤ)-u-z by omega)]
  exact (Nat.mul_le_mul_right z (Nat.sub_le_sub_left bound (2*b))).trans
    ((Nat.mul_comm _ _).le.trans cmp)

theorem failure_rate (h : Atlas n A a) (hd : 0 < d) (narrow : 4*d ≤ n)
    (hu : u < n+1-4*d) (low : deficit n A ≤ u*(2*(n+1-4*d)-u)) :
    (2*(n+1-4*d)-u)*(failed n d A a).card ≤ deficit n A + (2*(n+1-4*d)-u) := by
  let b := n+1-4*d
  let t := 2*d
  let D := deficit n A
  have low' : D < b^2 := remove hu low
  have live : A.Nonempty := by
    have hl := Nat.pow_le_pow_left (show b ≤ n+1 from Nat.sub_le ..) 2
    have he : D + 4*A.card = (n+1)^2 := h.eq
    exact card_pos.mp (by omega)
  obtain ⟨J,hj⟩ := live
  have p := h.inside hj (h.centre hj)
  let L := a.toNat
  let R := ((n:ℤ)+1-a).toNat
  let m := (missing n A a).card
  let x := (badL n d A a).card
  let y := (badR n d A a).card
  have inside := mem_board.mp p
  have spans : L+R = n+1 := by unfold L R; omega
  have width : L+R = b+2*t := by unfold b t; omega
  have miss : m + A.card = L*R := sides h
  have eq : D+4*(L*R) = (L+R)^2+4*m := by
    rw [spans,← miss]
    have he : D + 4*A.card = (n+1)^2 := h.eq
    omega
  obtain ⟨lt,rt,room⟩ := geometry width eq low'
  have cap := rectangles h hd
  have lx : (Icc 1 (a-2*(d:ℤ))).card = L-t := by
    rw [Int.card_Icc]; unfold L t; omega
  have ry : (Icc (a+2*(d:ℤ)) (n:ℤ)).card = R-t := by
    rw [Int.card_Icc]; unfold R t; omega
  rw [lx,ry] at cap
  obtain ⟨left,right,joint⟩ := cap
  have xl : x ≤ L-t := (Nat.lt_of_mul_lt_mul_right (left.trans_lt room)).le
  have yr : y ≤ R-t := (Nat.lt_of_mul_lt_mul_left (right.trans_lt room)).le
  have area := quadratic width eq lt rt xl yr joint
  have bound := finish (b := b) hu low (z := x+y) (by omega) area
  have all : (failed n d A a).card ≤ x+y+1 := total_failed n d A a
  apply (Nat.mul_le_mul_left _ all).trans
  rw [mul_add,mul_one]
  exact Nat.add_le_add_right bound _

end
end Conjectures.Erdos272.Middle.GramBridge
