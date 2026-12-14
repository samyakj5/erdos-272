module

public import Conjectures.Erdos272.Lower

/-! The two end intervals, the central band and the arithmetic needed to cross it. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {t : ℤ}

/-- A nonempty progression crossing a cut has a last point below or at the cut. -/
theorem Line.crossing (h : Line S d) (hx : x ∈ S) (hy : y ∈ S) (h1 : x ≤ t) (h2 : t < y) :
    ∃ u ∈ S, u ≤ t ∧ t < u+(d:ℤ) ∧ u+(d:ℤ) ∈ S ∧ u+(d:ℤ) ≤ y := by
  let A := S.filter fun i => i ≤ t
  have hA : A.Nonempty := ⟨_,mem_filter.mpr ⟨hx,h1⟩⟩
  obtain ⟨hu,ht⟩ := mem_filter.mp (hi_mem hA)
  have hu' := h.next hu hy (by omega)
  have h' := h.sep hu hy (by omega)
  refine ⟨_,hu,ht,?_,hu',by omega⟩
  by_contra! hm
  have hv := le_hi (S := A) (mem_filter.mpr ⟨hu',hm⟩)
  dsimp [A] at hv
  have := h.pos
  omega

/-- Bézout coefficients for an integer just below half of m. -/
theorem near_half (m : ℤ) :
    ∃ j : ℤ, 2*j ≤ m ∧ m ≤ 2*j+4 ∧ ∃ u v : ℤ, j*u + m*v = 1 := by
  by_cases ho : m % 2 = 1
  · exact ⟨m/2,by omega,by omega,-2,1,by omega⟩
  by_cases h : m % 4 = 0
  · let j := m/2-1
    let b := j/2
    have he : m = 2*j+2 := by dsimp [j]; omega
    have ho' : j = 2*b+1 := by dsimp [b,j]; omega
    refine ⟨j,by omega,by omega,2*b+1,-b,?_⟩
    rw [he]
    linear_combination ho'
  · let j := m/2-2
    let b := j/2
    have he : m = 2*j+4 := by dsimp [j]; omega
    have ho' : j = 2*b+1 := by dsimp [b,j]; omega
    refine ⟨j,by omega,by omega,j+2*b*(b+1),-b*(b+1),?_⟩
    rw [he,ho']
    ring

structure Band (n k : ℕ) (c : ℤ) : Prop where
  low : 1 ≤ c
  edge : c ≤ k
  room : 20*k ≤ n

def middleBand (n k : ℕ) : Block := Icc ((k:ℤ)+1) ((n:ℤ)-k)

@[simp] theorem mem_middleBand :
    x ∈ middleBand n k ↔ (k:ℤ) < x ∧ x ≤ (n:ℤ)-k := by
  rw [middleBand,mem_Icc]
  omega

theorem Band.pos (h : Band n k c) : 1 ≤ k := by have := h.low; have := h.edge; omega
theorem Band.centre (h : Band n k c) : c ∈ board n :=
  mem_board.mpr ⟨h.low,by have := h.room; have := h.edge; omega⟩

def Across (n k : ℕ) (c : ℤ) (p : Pair) : Prop :=
  c < p.1 ∧ p.1 ≤ k ∧ (n:ℤ)-k < p.2 ∧ p.2 ≤ n

theorem Band.across_link {p : Pair} (h : Band n k c) (ha : Across n k c p) :
    p ∈ links c (board n) := by
  have := h.low
  have := h.room
  have := h.pos
  unfold Across at ha
  rw [mem_links,mem_board,mem_board]
  omega

theorem Band.switch (h : Band n k c) (hx : c < x) (hx' : x ≤ k)
    (hy : (n:ℤ)-k < y) (hs : Spans S c x y) :
    ∃ z ∈ S, z ∈ middleBand n k := by
  obtain ⟨T,ht,⟨d,hT⟩,hc,hxT,hyT⟩ := hs
  have hd := hT.sep hc hxT hx
  have := h.room
  have := h.low
  obtain ⟨u,_,ha,hb,hu,_⟩ := hT.crossing hxT hyT hx' (by omega)
  exact ⟨_,ht hu,mem_middleBand.mpr (by omega)⟩

theorem Band.halfway (h : Band n k c)
    (hS : S ⊆ board n) (hc : c ∈ S) (hz : z ∈ middleBand n k) (hzS : z ∈ S)
    (hy : (n:ℤ)-k < y) (hzy : Spans S c z y)
    (hP : Line (S ∩ board (n-k)) d) :
    (d : ℤ) ∣ y-c ∧ y-c ≤ 2*(hi (S ∩ board (n-k))-c) := by
  have := h.room
  have := h.low
  have := h.edge
  have h1 := mem_middleBand.mp hz
  have hc' : c ∈ S ∩ board (n-k) := mem_inter.mpr ⟨hc,mem_board.mpr (by omega)⟩
  have hz' : z ∈ S ∩ board (n-k) := mem_inter.mpr ⟨hzS,mem_board.mpr (by omega)⟩
  have hmax := le_hi hz'
  obtain ⟨T,ht,⟨e,he⟩,htc,htz,hty⟩ := hzy
  have hl := he.sep htc htz (by omega)
  have he' := he.next htc htz (by omega)
  have hq : c+e ∈ S ∩ board (n-k) := mem_inter.mpr ⟨ht he',mem_board.mpr (by omega)⟩
  have hd : (d:ℤ) ∣ e := by simpa using hP.divides hc' hq
  refine ⟨dvd_trans hd (he.divides htc hty),?_⟩
  have hy' := (mem_board.mp (hS (ht hty))).2
  obtain ⟨u,hu,hu',hl',hv,hv'⟩ := he.crossing htc hty (show c ≤ (n:ℤ)-k by omega) hy
  have huS : u ∈ S ∩ board (n-k) :=
    mem_inter.mpr ⟨ht hu,mem_board.mpr ⟨(mem_board.mp (hS (ht hu))).1,by omega⟩⟩
  have h2 := le_hi huS
  by_cases hi' : u+e = y
  · omega
  · have h3 := he.sep hv hty (by omega)
    omega

theorem Band.restore (h : Band n k c) (hc : c ∈ S)
    (hx : x ∈ S) (hl : c < x) (hk : x ≤ k) (hy : (n:ℤ)-k < y)
    (hP : Line (S ∩ board (n-k)) d) (hhalf : y-c ≤ 2*(hi (S ∩ board (n-k))-c))
    (hd : (d:ℤ) ∣ y-c)
    (hzy : ∀ z ∈ S, z ∈ middleBand n k → Spans S c z y) :
    Spans S c x y := by
  have := h.room
  have := h.low
  have := h.edge
  have hc' : c ∈ S ∩ board (n-k) := mem_inter.mpr ⟨hc,mem_board.mpr (by omega)⟩
  have hx' : x ∈ S ∩ board (n-k) := mem_inter.mpr ⟨hx,mem_board.mpr (by omega)⟩
  have hd' := hP.sep hc' hx' hl
  obtain ⟨m,hm⟩ := hd
  obtain ⟨j,hl',hu',u,v,he⟩ := near_half m
  have wh : 2 * ((d:ℤ)*j) ≤ y-c ∧ y-c ≤ 2*((d:ℤ)*j)+4*d := by
    rw [hm]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl' (Int.natCast_nonneg d),
      mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg d)]
  let z := c+(d:ℤ)*j
  have hz : z ∈ S ∩ board (n-k) := by
    rw [hP.mem_iff hc']
    have := lo_le hc'
    exact ⟨by dsimp [z]; omega,by dsimp [z]; omega,⟨j,by dsimp [z]; ring⟩⟩
  have hz' := (mem_board.mp (mem_inter.mp hz).2).2
  obtain ⟨T,ht,⟨e,hT⟩,tc,tz,ty⟩ :=
    hzy z (mem_inter.mp hz).1 (mem_middleBand.mpr (by dsimp [z] at *; omega))
  have hdv : (e:ℤ) ∣ d := by
    have dvd1 := dvd_mul_of_dvd_left (hT.divides tc tz) u
    have dvd2 := dvd_mul_of_dvd_left (hT.divides tc ty) v
    have he' : (z-c)*u+(y-c)*v = (d:ℤ) := by
      dsimp [z]
      rw [hm]
      linear_combination (d:ℤ)*he
    rw [← he']
    exact dvd_add dvd1 dvd2
  exact ⟨T,ht,hT.ap,tc,hT.fills tc ty hl.le (by omega) (dvd_trans hdv (hP.divides hc' hx')),ty⟩

end
end Conjectures.Erdos272
