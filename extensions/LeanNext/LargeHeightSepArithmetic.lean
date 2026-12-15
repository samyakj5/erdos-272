module

public import LeanNext.SmallBridgeColumns
public import LeanNext.LargeHeightMiddle

/-!
Propositions lg:separator and lg:high of paper/tex/large.tex.
A large ordinary grid constrains the number of possible labels.
Keep the quadratic dependence on that number through the last step:
the difference in the desired estimate is concave, so two endpoint
tests suffice.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightSepArithmetic

variable {m d a b u z D A P R T N L M S t v : ℕ}

/-- The support rectangle must extend at least twice the maximum
core step on both sides. -/
theorem wide (small : 4*d ≤ m) (room : a+b ≤ m) (cells : A ≤ a*b)
    (many : 2*d*(m-2*d) < A) : 2*d < a := by
  by_contra! le
  have aux : a+b ≤ (m-2*d)+2*d := by omega
  have p := Nat.mul_le_mul_left a aux
  have h : 0 ≤ ((2*d:ℤ)-a)*(((m-2*d:ℕ):ℤ)-a) :=
    mul_nonneg (by omega) (by omega)
  zify at cells many p
  nlinarith only [cells,many,p,h]

/- In the compressed grid a and b count the surviving coordinates,
and u counts the deleted coordinate boundaries. Labels in the common
interval also reduce the available extent, apart from one pivot. -/
set_option maxHeartbeats 1500000 in
theorem compressed (small : 5*d ≤ m) (room : a+b+u ≤ m) (labels : a+b+z ≤ m+1)
    (cells : A ≤ a*b+d*u) (many : 2*d*(m-2*d) < A)
    (eq : D+4*A = m^2) :
    z-1 ≤ m-2*d ∧ (z-1)*(2*(m-2*d)) ≤ D+(z-1)*(z-1) := by
  have am : 4*(a*b) ≤ (a+b)^2 := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have he : m-2*d+2*d = m := by omega
  have tall : 2*d < a+b := by
    by_contra! no
    have bound := Nat.pow_le_pow_left no 2
    have dm := Nat.mul_le_mul_left d small
    have du := Nat.mul_le_mul_left d (show u ≤ m by omega)
    have de := congrArg (fun i => d*i) he
    nlinarith only [cells,many,bound,dm,du,de,am]
  refine ⟨by omega,?_⟩
  have h : a+b-2*d ≤ m-2*d-(z-1) := by omega
  have sq := Nat.pow_le_pow_left h 2
  have sum : a+b-2*d+2*d = a+b := by omega
  have rst : m-2*d-(z-1)+(z-1) = m-2*d := by omega
  have use := Nat.mul_le_mul_left d room
  have ii : (a+b)^2 = (a+b-2*d+2*d)^2 := congrArg (fun i => i^2) sum.symm
  have jj : m^2 = (m-2*d-(z-1)+(z-1)+2*d)^2 := by rw [rst,he]
  have kk : d*(a+b) = d*(a+b-2*d+2*d) := congrArg (fun i => d*i) sum.symm
  have ll : d*m = d*(m-2*d-(z-1)+(z-1)+2*d) := by rw [rst,he]
  have mm := congrArg (fun i => (z-1)*i) rst
  nlinarith only [cells,eq,am,sq,use,ii,jj,kk,ll,mm]

/-- The lower bound on the number of crooked avoiders gives a lower
endpoint for the label count minus one. The proposed endpoint is
checked independently in the test. -/
def floorLabel (N T S : ℕ) := (4*N-115*(T+2*S)+230*S-1)/(230*S)

def endpoints (u P R T N S : ℕ) :=
  let B := T+2*S
  let v := floorLabel N T S
  decide ((v=0 ∨ 115*(B+2*S*(v-1)) < 4*N) ∧
    (u < v ∨ (P+B+2*S*v+v*v ≤ R+v*(2*u) ∧ P+B+2*S*u ≤ R+u*u)))

set_option maxHeartbeats 1500000 in
theorem end_sound (pass : endpoints u P R T N S = true)
    (charge : 4*M ≤ T+2*S*z) (need : N ≤ 115*M)
    (geom : z-1 ≤ u ∧ (z-1)*(2*u) ≤ D+(z-1)*(z-1)) :
    P+4*M ≤ R+D := by
  let B := T+2*S
  let v := floorLabel N T S
  let t := z-1
  have ok : (v=0 ∨ 115*(B+2*S*(v-1)) < 4*N) ∧
      (u < v ∨ (P+B+2*S*v+v*v ≤ R+v*(2*u) ∧ P+B+2*S*u ≤ R+u*u)) :=
    of_decide_eq_true pass
  have h : 4*M ≤ B+2*S*t := by
    have := Nat.mul_le_mul_left (2*S) (show z ≤ 1+t by unfold t; omega)
    unfold B
    linarith only [this,charge]
  have minT : v ≤ t := by
    by_contra! no
    have hb := ok.1.resolve_left (by omega)
    have := Nat.mul_le_mul_left (2*S) (show t ≤ v-1 by omega)
    omega
  have maxT : t ≤ u := geom.1
  have area : t*(2*u) ≤ D+t*t := geom.2
  obtain ⟨low,high⟩ := ok.2.resolve_left (by omega)
  by_cases side : v+t+2*S ≤ 2*u
  · have aux : 0 ≤ ((t:ℤ)-v)*(2*(u:ℤ)-(v+t+2*(S:ℤ))) :=
      mul_nonneg (by omega) (by omega)
    zify at area low h ⊢
    nlinarith only [aux,area,low,h]
  have aux : 0 ≤ ((u:ℤ)-t)*(u+t+2*(S:ℤ)-2*u) :=
    mul_nonneg (by omega) (by omega)
  zify at area high h ⊢
  nlinarith only [aux,area,high,h]

def enough (m d a L P R T : ℕ) :=
  decide (L < a ∧ 5*d ≤ m ∧ a*(P+T) ≤ a*R+(a-L)*((m-4*d)^2))

set_option maxHeartbeats 1500000 in
theorem enough_sound (pass : enough m d a L P R T = true)
    (weight : a*(4*M) ≤ a*T+L*D) (eq : D+4*A = m^2)
    (bad : R+D < P+4*M) : 5*d ≤ m ∧ 2*d*(m-2*d) < A := by
  have ok : L < a ∧ 5*d ≤ m ∧ a*(P+T) ≤ a*R+(a-L)*((m-4*d)^2) :=
    of_decide_eq_true pass
  obtain ⟨lt,small,h⟩ := ok
  refine ⟨small,?_⟩
  have hd : D < (m-4*d)^2 := by
    by_contra! no
    have high := Nat.mul_lt_mul_of_pos_left bad (show 0 < a by omega)
    have le := Nat.mul_le_mul_left (a-L) no
    have he := congrArg (fun i => i*D) (Nat.sub_add_cancel lt.le)
    linarith only [high,le,he,weight,h]
  have he : m-4*d+4*d = m := by omega
  have hi := congrArg (fun i => i^2) he
  have lo := congrArg (fun i => d*i) (show m-4*d+2*d = m-2*d by omega)
  nlinarith only [eq,hd,hi,lo]

end Conjectures.Erdos272.Middle.LargeHeightSepArithmetic
