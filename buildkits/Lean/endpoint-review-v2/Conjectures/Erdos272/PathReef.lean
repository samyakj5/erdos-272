module

public import Conjectures.Erdos272.TerraceMarks
public import Conjectures.Erdos272.ReefPair

/-! Debit only the part of the joint bound not already covered by label counts. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace ShortBound.Reef.PathRate
open Holes CloseRows Ledge
open scoped Classical
variable {n d e s k t q i j g b N M Δ H u α β : ℕ} {x y z w a c : ℤ} {A F G : Family} {S T Z V U P Q : Block}


open Hit (Base)
theorem settle {X Y C L J r : ℕ}
    (he : 4*slope b r*X+24*b^2*n ≤ C*n)
    (hq : 0 < 4*slope b r) (hx : L*n ≤ Y)
    (hh : C ≤ J*(4*slope b r)+4*slope b r*L+24*b^2) :
    X ≤ Y+J*n := by
  apply Nat.le_of_mul_le_mul_left _ hq
  nlinarith only [he,Nat.mul_le_mul_right n hh,Nat.mul_le_mul_left (4*slope b r) hx]

private theorem q_positive {p : ℕ} (hpos : 0 < b*n) : 0 < 4*slope b p := by
  have hh : b ≠ 0 := by rintro rfl; simp at hpos
  unfold slope; omega

theorem paired (l : Data n k A G a) (hl : 3*s+2 ≤ k) (hs : 0 < s) (hd : Lane d)
    (hb : Pine.Band n A α β) (hN : 300 ≤ N) (hn : N ≤ n) (hm : n ≤ M) (hD : Base G H)
    (hu : deficit n A * unit ≤ 4*Δ*n^2)
    (hr : Atoll.Valid Δ α β u) (hw : Atoll.suitable N u s (2*d)) :
    (volume G (s+1) d + volume G (s+1) (2*d))*unit ≤
      (running (Atoll.labels n k d A a) (s+1)+running (Atoll.labels n k (2*d) A a) (s+1))*unit +
      offer N M k H s d α (Terrace.shade N ((s+1)*(2*d)) Δ α β u)*n := by
  have hf := sub G s d
  have h := build l hs hl hd
  have hh := Terrace.palette_frame l.atlas hN hn hb hu hr hw
  obtain ⟨V,hv',hz⟩ := Terrace.pair_palette l h hf hl hh
  let b := Terrace.shade N ((s+1)*(2*d)) Δ α β u+up (toll d*unit) N
  let p := up (fanLimit M H k s d*unit) N
  let L := running (deposit N k d α) (s+1)+running (deposit N k (2*d) α) (s+1)
  have hb' : (V.card+toll d)*unit ≤ b*n := by
    rw [add_mul,show b*n=Terrace.shade N ((s+1)*(2*d)) Δ α β u*n+up (toll d*unit) N*n from add_mul ..]
    exact Nat.add_le_add hv' ((up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn))
  have hp : fanLimit M H k s d*unit ≤ p*n :=
    (up_ge (by omega : 0 < N)).trans (Nat.mul_le_mul_left _ hn)
  have hpos : 0 < b*n := by
    have hu : 0 < unit := unit_pos
    have ht : 0 < V.card+toll d := by unfold toll; omega
    exact (Nat.mul_pos ht hu).trans_le hb'
  have he := bound h hl hz (h.fanLimit_le hl hm (hD.sub hf)) hb' hp hpos (by omega)
  have hq : 0 < 4*slope b p := q_positive hpos
  have hh : (total s b p)^2 ≤ offer N M k H s d α (Terrace.shade N ((s+1)*(2*d)) Δ α β u)*(4*slope b p)+4*slope b p*L+24*b^2 :=
    by
      have he' := up_ge (a:=(total s b p)^2-24*b^2-4*slope b p*L) hq
      exact Nat.sub_le_iff_le_add.mp (Nat.sub_le_iff_le_add.mp he')
  have hx := Nat.add_le_add (deposits (d:=d) (a:=a) hb hn hl) (deposits (d:=2*d) (a:=a) hb hn hl)
  rw [← add_mul,← add_mul] at hx
  exact settle he hq hx hh

end ShortBound.Reef.PathRate
end
end Conjectures.Erdos272
