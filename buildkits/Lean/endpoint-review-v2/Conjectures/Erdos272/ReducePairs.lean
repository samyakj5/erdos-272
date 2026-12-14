module

public import Conjectures.Erdos272.ReduceSecond
public import Conjectures.Erdos272.ReduceScale

/-! Clipped mass bounds with two distinct short avoiders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open ShortBound
namespace WorstPoint
variable {c u : ℤ} {Y : Block} {v : ℕ}

def PairCharge (n t v : ℕ) : Prop :=
  ∀ ⦃G : Family⦄ ⦃x y : ℤ⦄, Good G → Inside n G → Star G x → Star G y → x ≠ y →
    (∑ S ∈ G, clipped t S)*unit ≤ v*n

theorem PairCharge.hit (hc : PairCharge n t v) (hf : Good G) (hb : Inside n G)
    (hx : Star G x) (hy : x ∉ Y) (hw : ∀ S ∈ G, ∃ y ∈ Y, y ∈ S) :
    (∑ S ∈ G, clipped t S)*unit ≤ Y.card*(v*n) := by
  apply (Nat.mul_le_mul_right _ (hit_mass _ hw)).trans
  rw [sum_mul]
  have h (y : ℤ) (he : y ∈ Y) : mass G (clipped t) y * unit ≤ v*n :=
    hc (hf.sub (through_sub G y)) (hb.sub (through_sub G y))
      (hx.sub (through_sub G y)) (star_through G y) (by rintro rfl; contradiction)
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

theorem PairCharge.rest (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hg : G ⊆ F) (hp : ∀ S ∈ G, c ∉ S) (hh : Y.card < B.card) :
    massSum G t*unit ≤ (Y.card-1)^2*(v*n) := by
  have hcB (S : Block) (hs : S ∈ F) (hl : S.card ≤ Y.card) : c ∈ S := by
    by_contra hn
    exact hh.not_ge ((h.lower S (mem_avoids.mpr ⟨hs,hn⟩)).trans hl)
  have meet (T : Block) (ht : T ∈ F) (S : Block) (hs : S ∈ G) :
      ∃ y ∈ T.erase c, y ∈ S := by
    obtain ⟨y,hy,hy'⟩ := h.good.hits ht (hg hs) (h.good.ne h.many ht)
    exact ⟨y,mem_erase.mpr ⟨by rintro rfl; exact hp S hs hy',hy⟩,hy'⟩
  have hY := (mem_avoids.mp r.misses).1
  have eye (x : ℤ) (hx : x ∈ Y.erase c) : mass G (clipped t) x * unit ≤ (Y.card-1)*(v*n) := by
    obtain ⟨T,ht,hn,hl⟩ := r.rest x (mem_erase.mp hx).1
    have hu := (through_sub G x).trans hg
    have hy : x ∉ T.erase c := fun he => hn (mem_erase.mp he).2
    have hs := hc.hit (h.good.sub hu) (h.inside.sub hu) (star_through G x) hy
      (fun S hS => meet T ht S (through_sub G x hS))
    rw [card_erase_of_mem (hcB T ht hl)] at hs
    exact hs.trans (Nat.mul_le_mul_right _ (by omega))
  unfold massSum
  apply (Nat.mul_le_mul_right _ (hit_mass _ (meet Y hY))).trans
  rw [sum_mul]
  have he := sum_le_sum eye
  rw [sum_const,smul_eq_mul,card_erase_of_mem (hcB Y hY le_rfl),← mul_assoc,← sq] at he
  exact he

theorem PairCharge.all (hc : PairCharge n t v) (h : Witness F n c B)
    (r : Second F c u Y) (hk : Y.card ≤ B.card) (hl : B.card ≤ 2*Y.card) (hg : G ⊆ F) :
    massSum G t*unit ≤ (Y.card^2+1)*(v*n) := by
  have cover (x : ℤ) :
      mass G (clipped t) x*unit ≤ B.card*(v*n) := by
    obtain ⟨T,ht,hn,hl⟩ := h.others x
    have hu := (through_sub G x).trans hg
    have hw (S : Block) (hS : S ∈ through G x) :=
      h.good.hits ht (hu hS) (h.good.ne h.many ht)
    exact (hc.hit (h.good.sub hu) (h.inside.sub hu) (star_through G x) hn hw).trans
      (Nat.mul_le_mul_right _ hl)
  have hw (x : ℤ) := cover x
  rcases eq_or_lt_of_le hk with he | he
  · have hY := (mem_avoids.mp r.misses).1
    have hm (S : Block) (hs : S ∈ G) := h.good.hits hY (hg hs) (h.good.ne h.many hY)
    unfold massSum
    apply (Nat.mul_le_mul_right _ (hit_mass _ hm)).trans
    rw [sum_mul]
    have hd := sum_le_sum (s:=Y) (fun x _ => hw x)
    rw [sum_const,smul_eq_mul,← he,← mul_assoc,← sq] at hd
    exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hm := hc.rest h r ((avoids_sub G c).trans hg)
    (fun _ hs => (mem_avoids.mp hs).2) he
  have he' : massSum G t = mass G (clipped t) c + massSum (avoids G c) t := by
    exact (sum_filter_add_sum_filter_not G (fun S => c ∈ S) (clipped t)).symm
  rw [he',add_mul]
  have hj : B.card+(Y.card-1)^2 ≤ Y.card^2+1 := by
    have hh : Y.card-1+1=Y.card := by omega
    nlinarith only [hl,hh,congrArg (fun b => b^2) hh]
  apply (Nat.add_le_add (hw c) hm).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ hj

end WorstPoint

end
end Conjectures.Erdos272
