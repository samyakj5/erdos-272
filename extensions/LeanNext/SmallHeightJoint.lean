module

public import LeanNext.SmallHeightBands
public import LeanNext.SmallHeightRoot

/-! The ordinary deficit forces opposite changes in the two bounds for
the rooted portion. Give the second bound precisely the weight that
eliminates the deficit from the sum. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallHeight
open Finset WorstPoint Holes CoverGraph
open scoped Classical
noncomputable section

def mix (n a j P C T W R U : ℕ) : Bool :=
  let q := 2*n-(P+4*C+4*U-R)/n
  let L := 4*q+8*a*j
  decide (0 < q ∧ L ≤ a*q ∧
    3*a*q*(P+4*C+2*T+12*j)+(a*q-L)*W ≤ 3*a*q*R+(a*q-L)*(4*C))

set_option maxHeartbeats 2000000 in
theorem mix_sound {n a j P C T W R U D o A X : ℕ} (hn : 0 < n) (ha : 0 < a)
    (small : A ≤ U) (ho : o ≤ n) (area : o*(2*n-o) ≤ D)
    (plain : X ≤ C) (second : 4*X ≤ W+3*D)
    (weight : a*(2*A) ≤ a*T+(2*D+4*a*j*o+2*3*a*j))
    (ok : mix n a j P C T W R U = true) : P+4*X+4*A ≤ R+D := by
  let V := P+4*C+4*U-R
  let q := 2*n-V/n
  let L := 4*q+8*a*j
  let t := a*q-L
  have check : 0 < q ∧ L ≤ a*q ∧
      3*a*q*(P+4*C+2*T+12*j)+t*W ≤ 3*a*q*R+t*(4*C) := of_decide_eq_true ok
  by_contra! bad
  have hv : D ≤ V := by unfold V; omega
  have on : o*n ≤ D :=
    (Nat.mul_le_mul_left o (show n ≤ 2*n-o by omega)).trans area
  have ov : o ≤ V/n := (Nat.le_div_iff_mul_le hn).mpr (on.trans hv)
  have oq : o*q ≤ D :=
    (Nat.mul_le_mul_left o (show q ≤ 2*n-o by unfold q; omega)).trans area
  have mul := Nat.mul_lt_mul_of_pos_left bad (Nat.mul_pos ha check.1)
  have add := Nat.mul_le_mul_left (2*q) weight
  have save := Nat.mul_le_mul_left (8*a*j) oq
  have bill : a*q*(R+D) < a*q*(P+4*X+2*T+12*j)+L*D := by
    unfold L
    linarith only [mul,add,save]
  have eq : t+L = a*q := Nat.sub_add_cancel check.2.1
  have one := Nat.mul_le_mul_left t second
  have two := Nat.mul_le_mul_left (2*a*q+L) plain
  linarith only [bill,one,two,check.2.2,congrArg (fun z => z*X) eq,
    congrArg (fun z => z*C) eq,congrArg (fun z => z*D) eq]

def joint (n h : ℕ) := mix n (h-5) (n/(h-2)) (regularCap n 6+4)
    (pairs (n-1)-pairs (n-1-h)) (secondPrice n 5) (rootPrice n h)
    (4*(pairs n+1+(n-1)/4)) (steps 5 5 (n-1))

variable {F : Family} {n L t h : ℕ} {B Y : Block} {c u : ℤ}

theorem of_joint (w : Witness F n c B) (r : Second F c u Y)
    (six : Y.card = 6) (lt : 6 < B.card) (lo : 12 ≤ n) (hi : n ≤ 368)
    (ok : joint n B.card = true) : F.card ≤ szabo n := by
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have reg := r.regular_cap w (show 2 ≤ 6 by decide) (by omega) (by omega)
  have rooted := PairRay.rooted w.good w.inside w.point w.misses
  have plain : (crooked (through F c)).card ≤ (n-1).choose 2 - (n-1-B.card).choose 2 := by omega
  have bound := HighAvoid.avoiders w r
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [← eq,HighAvoid.allowance,six,HighAvoid.width,ite_eq_left lt] at bound
  obtain ⟨a,data⟩ := w.data
  have space := data.atlas.space
  have cut := data.atlas.cut
  have area : (exterior n (ordinary F)).card*(2*n-(exterior n (ordinary F)).card) ≤
      deficit n (ordinary F) := by omega
  have bill := weighted_away w r (by omega) (by omega) hi (by omega)
  rw [six] at bill
  have root := root_simple w r six hi
  have test : mix n (B.card-5) (n/(B.card-2)) (regularCap n 6+4)
      ((n-1).choose 2-(n-1-B.card).choose 2) (secondPrice n 5) (rootPrice n B.card)
      (4*szabo n) (HighAvoid.layers 5 5 (n-1)) = true := by
    simpa only [joint,pairs,szabo,base,Nat.choose_two_right,steps_eq] using ok
  have paid := mix_sound (by omega : 0 < n) (by omega : 0 < B.card-5)
    bound (by omega) area plain root bill test
  have family := w.divide
  omega

def jointScan (h L : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => joint (L+i) h && jointScan h L i

theorem jointScan_ok (pass : jointScan h L t = true) (lo : L ≤ n) (hi : n < L+t) :
    joint n h = true := by
  induction t with
  | zero => omega
  | succ j ih =>
    simp only [jointScan,Bool.and_eq_true] at pass
    by_cases he : n = L+j
    · subst n
      exact pass.1
    exact ih pass.2 (by omega)

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
theorem joint13 : jointScan 13 282 18 = true := by decide +kernel
theorem joint14 : jointScan 14 290 10 = true := by decide +kernel
theorem joint15 : jointScan 15 298 2 = true := by decide +kernel
end

def covered (n k h : ℕ) : Prop :=
  rangeOK n k h ∨ (k = 6 ∧ ((h = 13 ∧ 282 ≤ n) ∨ (h = 14 ∧ 290 ≤ n) ∨ (h = 15 ∧ 298 ≤ n)))

theorem final_bound (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card ≤ B.card)
    (lo : 150 ≤ n) (hi : n ≤ 299) (ok : covered n Y.card B.card) : F.card ≤ szabo n := by
  rcases ok with ok | ⟨six,high⟩
  · exact result w r hk lo hi ok
  apply of_joint w r six (by omega) (by omega) (by omega)
  rcases high with ⟨eq,hn⟩ | ⟨eq,hn⟩ | ⟨eq,hn⟩
  · rw [eq]
    exact jointScan_ok joint13 hn (by omega)
  · rw [eq]
    exact jointScan_ok joint14 hn (by omega)
  rw [eq]
  exact jointScan_ok joint15 hn (by omega)

end
end Conjectures.Erdos272.Middle.SmallHeight
