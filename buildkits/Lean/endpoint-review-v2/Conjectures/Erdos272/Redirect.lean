module

public import Conjectures.Erdos272.Band

/-! Avoiding the pairs assigned to intervals with two omitted ends. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {Q : Pool} {p : Pair}
open scoped Classical

def gates (F : Family) (n k : ℕ) (c : ℤ) : Pool :=
  (links c (board n)).filter fun p => Across n k c p ∧ Ioo p.1 p.2 ∈ F

theorem gate_sub (F : Family) (n k : ℕ) (c : ℤ) : gates F n k c ⊆ links c (board n) :=
  filter_subset ..

theorem gate_across (hp : p ∈ gates F n k c) : Across n k c p := (mem_filter.mp hp).2.1

theorem Band.gate (h : Band n k c) :
    p ∈ gates F n k c ↔ Across n k c p ∧ Ioo p.1 p.2 ∈ F := by
  rw [gates,mem_filter]
  exact ⟨And.right,fun e => ⟨h.across_link e.1,e⟩⟩

/-- Suppose every private pair has been assigned to an interval. -/
def Trapped (S : Block) (c : ℤ) (Q : Pool) : Prop :=
  ∀ x ∈ S, x ≠ c → ∀ y ∈ S, y ≠ c → x < y → ¬ Spans S c x y → (x,y) ∈ Q

theorem Trapped.span (ht : Trapped S c Q) (hx : x ∈ S) (hn : x ≠ c)
    (hy : y ∈ S) (hm : y ≠ c) (hne : x ≠ y)
    (h1 : (x,y) ∉ Q) (h2 : (y,x) ∉ Q) : Spans S c x y := by
  by_contra h
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact h1 (ht x hx hn y hy hm lt h)
  exact h2 (ht y hy hm x hx hn gt (fun hh => h hh.flip))

theorem Band.gate_centre (h : Band n k c) (hf : Good F) (hs : S ∈ F)
    (ht : Trapped S c (gates F n k c)) (hx : x ∈ S) (hy : y ∈ S)
    (ha : Across n k c (x,y)) :
    ∃ z ∈ S, z ∈ middleBand n k := by
  by_contra! hn
  have := h.low
  have := h.room
  have := h.edge
  unfold Across at ha
  dsimp only at ha
  let L := S.filter fun z : ℤ => z ≤ k
  let R := S.filter fun z => (n:ℤ)-k < z
  have xl : x ∈ L := mem_filter.mpr ⟨hx,ha.2.1⟩
  have yr : y ∈ R := mem_filter.mpr ⟨hy,ha.2.2.1⟩
  have h1 := le_hi xl
  have h2 := lo_le yr
  have h3 : hi L ∈ L := hi_mem ⟨_,xl⟩
  have h4 : lo R ∈ R := lo_mem ⟨_,yr⟩
  have hl : hi L ∈ S ∧ hi L ≤ k := mem_filter.mp h3
  have hr : lo R ∈ S ∧ (n:ℤ)-k < lo R := mem_filter.mp h4
  have hu : ¬ Spans S c (hi L) (lo R) := by
    intro hh
    obtain ⟨z,hz,hz'⟩ := h.switch (by omega) hl.2 hr.2 hh
    exact hn z hz hz'
  have hq := ht _ hl.1 (by omega) _ hr.1 (by omega) (by omega) hu
  have hm : Ioo (hi L) (lo R) ∈ F := (h.gate.mp hq).2
  have he : S ≠ Ioo (hi L) (lo R) := by
    intro he
    have h0 := hl.1
    rw [he,mem_Ioo] at h0
    exact lt_irrefl _ h0.1
  obtain ⟨u,us,uu⟩ := hf.meets hs hm he
  obtain ⟨ul,ur⟩ := mem_Ioo.mp uu
  refine hn u us (mem_middleBand.mpr ⟨?_,?_⟩)
  · by_contra! ht'
    exact ul.not_ge (le_hi (show u ∈ L from mem_filter.mpr ⟨us,ht'⟩))
  · by_contra! ht'
    exact ur.not_ge (lo_le (show u ∈ R from mem_filter.mpr ⟨us,ht'⟩))

theorem Band.gate_prefix (h : Band n k c) (hc : c ∈ S)
    (ht : Trapped S c (gates F n k c)) :
    AP (S ∩ board (n-k)) := by
  have := h.low
  have := h.room
  have := h.edge
  have hb : c ∈ board (n-k) := mem_board.mpr (by omega)
  apply ap_of_spans (mem_inter.mpr ⟨hc,hb⟩)
  intro x hx hn y hy hm hne
  obtain ⟨xs,xb⟩ := mem_inter.mp hx
  obtain ⟨ys,yb⟩ := mem_inter.mp hy
  have hx' := mem_board.mp xb
  have hy' := mem_board.mp yb
  apply Spans.restrict _ (ap_Icc (show (1:ℤ) ≤ ↑(n-k) by omega)).ap hb xb yb
  apply ht.span xs hn ys hm hne
  · intro hp
    have hh := (gate_across hp).2.2.1
    dsimp at hh; omega
  · intro hp
    have hh := (gate_across hp).2.2.1
    dsimp at hh; omega

theorem Band.redirect (h : Band n k c) (hf : Good F) (hb : Inside n F) :
    Redirect (through F c) c (gates F n k c) := by
  intro S hs hn
  obtain ⟨hs,hc⟩ := mem_through.mp hs
  by_contra! he
  have ht : Trapped S c (gates F n k c) := by
    intro x hx xne y hy yne hxy hnn
    exact he (x,y) (mem_links.mpr ⟨hx,hy,xne,yne,hxy⟩) hnn
  obtain ⟨x,hx,h1,y,hy,h2,h3,h4⟩ := private_pair hc hn
  have ha := gate_across (ht _ hx h1 _ hy h2 h3 h4)
  obtain ⟨z,hz,hz'⟩ := h.gate_centre hf hs ht hx hy ha
  obtain ⟨d,hd⟩ := h.gate_prefix hc ht
  have hsp : ∀ z ∈ S, z ∈ middleBand n k → Spans S c z y := by
    intro u hu hm
    have := h.edge
    have := mem_middleBand.mp hm
    have hy' : (n:ℤ)-k < y := ha.2.2.1
    by_contra h0
    have hl : u ≤ k := (gate_across (ht _ hu (by omega) _ hy h2 (by omega) h0)).2.1
    omega
  obtain ⟨dvd,half⟩ := h.halfway (hb hs) hc hz' hz ha.2.2.1 (hsp _ hz hz') hd
  exact h4 (h.restore hc hx ha.1 ha.2.1 ha.2.2.1 hd half dvd hsp)

end
end Conjectures.Erdos272
