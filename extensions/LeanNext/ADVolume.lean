module

public import LeanNext.PriceLink

/-! An improvement of the two-anchor volume bound in eq:pairs-volume.
At either end of a largest-step intersection there is a finer
intersection. If both finer steps were half the largest step, both
rows would contain the same point strictly between consecutive
terms of their own intersection. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADVolume
open Finset WorstPoint CoverGraph PriceLink
open scoped Classical BigOperators
noncomputable section

variable {k d e : ℕ} {G : Family} {x y : ℤ} {S T U P Q : Block}

/-- Unless e is twice d, send every common point other than the last
to the next two terms of the finer progression. -/
theorem spacing_three (lp : Line P d) (lq : Line Q e) (lt : d < e) (neq : e ≠ 2*d)
    (ne : (P ∩ Q).Nonempty) :
    2*P.card ≤ 3*(P \ Q).card + 2 := by
  let R := P ∩ Q
  let A := R.erase (hi R)
  let f (z : ℤ) := z + (d : ℤ)
  let h (z : ℤ) := z + (d : ℤ) + d
  have pos := lp.pos
  have skip {z : ℤ} (hz : z ∈ Q) : f z ∉ Q := by
    intro hz'
    have sep := lq.sep hz hz' (by unfold f; omega)
    unfold f at sep
    omega
  have skip' {z : ℤ} (hz : z ∈ Q) : h z ∉ Q := by
    intro hz'
    unfold h at hz'
    have sep := lq.sep hz hz' (by omega)
    have inter := lq.next hz hz' (by omega)
    have small := lq.sep inter hz' (by omega)
    omega
  have both {z : ℤ} (hz : z ∈ A) : f z ∈ P \ Q ∧ h z ∈ P \ Q := by
    obtain ⟨ne',hz⟩ := mem_erase.mp hz
    have hi' : hi R ∈ R := hi_mem ne
    obtain ⟨pz,qz⟩ := mem_inter.mp hz
    obtain ⟨pr,qr⟩ := mem_inter.mp hi'
    have less : z < hi R := lt_of_le_of_ne (le_hi hz) ne'
    have sep := lq.sep qz qr less
    have fst := lp.next pz pr less
    have snd := lp.next fst pr (by omega)
    exact ⟨mem_sdiff.mpr ⟨fst,skip qz⟩,mem_sdiff.mpr ⟨snd,skip' qz⟩⟩
  have sub : A.image f ∪ A.image h ⊆ P \ Q := by
    intro t ht
    rcases mem_union.mp ht with hf|hh
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
      exact (both hz).1
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    exact (both hz).2
  have dis : Disjoint (A.image f) (A.image h) := by
    apply disjoint_left.mpr
    intro t hf hh
    obtain ⟨a,ha,ea⟩ := mem_image.mp hf
    obtain ⟨b,hb,eb⟩ := mem_image.mp hh
    have eq : f b = a := by
      unfold f at ea ⊢
      unfold h at eb
      omega
    have out := (mem_sdiff.mp (both hb).1).2
    rw [eq] at out
    exact out (mem_inter.mp (mem_erase.mp ha).2).2
  have cf : Function.Injective f := fun _ _ he => add_right_cancel he
  have ch : Function.Injective h := fun _ _ he => add_right_cancel (add_right_cancel he)
  have count := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ cf,
    card_image_of_injective _ ch] at count
  have rem : A.card = R.card - 1 := card_erase_of_mem (hi_mem ne)
  have total : (P \ Q).card + R.card = P.card := by
    have eq : P \ R = P \ Q := by
      ext z
      simp only [R,mem_sdiff,mem_inter]
      exact ⟨fun a => ⟨a.1,fun q => a.2 ⟨a.1,q⟩⟩,fun a => ⟨a.1,fun q => a.2 q.2⟩⟩
    rw [← eq,card_sdiff_add_card_eq_card inter_subset_left]
  omega

/-- Local form with the size of the row retained. -/
theorem endpoint (h : ClassData G x y k) (hs : S ∈ G) (ht : T ∈ G) (hu : U ∈ G)
    (st : S ≠ T) (su : S ≠ U) (lt : step (S ∩ U) < step (S ∩ T))
    (neq : step (S ∩ T) ≠ 2*step (S ∩ U)) :
    5*k + 2*S.card ≤ 5*(occupied G).card + 2 := by
  have gap := spacing_three (h.good hs hu su).line (h.good hs ht st).line lt neq
    ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨h.left hs,h.left hu⟩,mem_inter.mpr ⟨h.left hs,h.left ht⟩⟩⟩
  have both : ((S ∩ U) \ (S ∩ T)).card + (S ∩ T).card ≤ S.card := by
    rw [← card_union_of_disjoint (show Disjoint ((S ∩ U) \ (S ∩ T)) (S ∩ T) from
      disjoint_left.mpr fun _ hm hn => (mem_sdiff.mp hm).2 hn)]
    exact card_le_card (union_subset (fun _ hz => (mem_inter.mp (mem_sdiff.mp hz).1).1)
      inter_subset_left)
  have cap (V : Block) (hv : V ∈ G) :
      S.card + k ≤ (occupied G).card + (S ∩ V).card := by
    have hn := h.size V hv
    have hb := card_le_card (union_subset (row_sub hs) (row_sub hv))
    have he := card_union_add_card_inter S V
    omega
  have ht' := cap T ht
  have hu' := cap U hu
  omega

theorem volume_of_lt (h : ClassData G x y k) (lt : x < y)
    (sh : Shared G) (ne : G.Nonempty) :
    7*k ≤ 5*(occupied G).card + 2 := by
  let A := (G ×ˢ G).filter fun p => p.1 ≠ p.2
  let w (p : Block × Block) := step (p.1 ∩ p.2)
  have anc : A.Nonempty := by
    obtain ⟨S,hs⟩ := ne
    obtain ⟨T,ht,st,_⟩ := sh S hs x (h.left hs)
    exact ⟨(S,T),mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,st⟩⟩
  obtain ⟨⟨S,T⟩,mem,maximal⟩ := exists_max_image A w anc
  obtain ⟨inG,st⟩ := mem_filter.mp mem
  obtain ⟨hs,ht⟩ := mem_product.mp inG
  change S ∈ G at hs
  change T ∈ G at ht
  change S ≠ T at st
  have smaller (R : Block) (hr : R ∈ G) :
      ∃ V ∈ G, R ≠ V ∧ step (R ∩ V) < step (S ∩ T) := by
    obtain ⟨V,hv,W,hw,rv,rw',less⟩ := h.varied sh hr
    have up := maximal (R,W) (mem_filter.mpr ⟨mem_product.mpr ⟨hr,hw⟩,rw'⟩)
    exact ⟨V,hv,rv,less.trans_le up⟩
  obtain ⟨U,hu,su,lo₁⟩ := smaller S hs
  obtain ⟨V,hv,tv,lo₂⟩ := smaller T ht
  by_cases half : step (S ∩ T) = 2*step (S ∩ U)
  case neg =>
    have cap := endpoint h hs ht hu st su lo₁ half
    have := h.size S hs
    omega
  by_cases half' : step (S ∩ T) = 2*step (T ∩ V)
  case neg =>
    rw [inter_comm S T] at lo₂ half'
    have cap := endpoint h ht hs hv st.symm tv lo₂ half'
    have := h.size T ht
    omega
  have equal : step (T ∩ V) = step (S ∩ U) := by omega
  have nextS := (h.good hs hu su).line.next (mem_inter.mpr ⟨h.left hs,h.left hu⟩)
    (mem_inter.mpr ⟨h.right hs,h.right hu⟩) lt
  have nextT := (h.good ht hv tv).line.next (mem_inter.mpr ⟨h.left ht,h.left hv⟩)
    (mem_inter.mpr ⟨h.right ht,h.right hv⟩) lt
  rw [equal] at nextT
  have shared : x + (step (S ∩ U) : ℤ) ∈ S ∩ T :=
    mem_inter.mpr ⟨(mem_inter.mp nextS).1,(mem_inter.mp nextT).1⟩
  have pos := (h.good hs hu su).line.pos
  have := (h.good hs ht st).line.sep (mem_inter.mpr ⟨h.left hs,h.left ht⟩) shared (by omega)
  omega

theorem volume (h : ClassData G x y k) (sh : Shared G) (ne : G.Nonempty) :
    7*k ≤ 5*(occupied G).card + 2 := by
  rcases lt_or_gt_of_ne h.ne with lt|gt
  · exact volume_of_lt h lt sh ne
  exact volume_of_lt h.flip gt sh ne

end
end Conjectures.Erdos272.Middle.ADVolume

