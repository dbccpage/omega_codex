import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.Variety.Hull.Product

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {A B C J N Q W X Z : Ω.Sub Unit} {R : Set Site}

theorem exc_sup_inf_of_indep (A B) (x : X ≤ Q) (e : J = A ⊔ B) (a : A ≤ Q) (b : Indep B Q) (c : Indep C Q) : exc X (J ⊔ C ⊓ Q) = exc X (J ⊔ C) := by
  refine le_antisymm ?_ (excess_mono₃ le_rfl (sup_le_sup_left inf_le_left _))
  rw [← Jets.excess_inf_of_le₈ (B := J ⊔ C) x, e, sup_assoc A B C, sup_inf_assoc_of_le _ a, b.sup_inf c, ← sup_assoc]
  gcongr; exact inf_le_left

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {T T' p : Frame Ω G P}
  {β β' ψ φ E : Profile G} {u : ℝ}

theorem exists_compl (c : R.Countable) (cn : v.const N) (fa : v.field A) (n : On Rᶜ N) (a : On Rᶜ A) :
    ∃ C B, v.const C ∧ v.field B ∧ On Rᶜ C ∧ On Rᶜ B ∧ C ≤ N ∧ A ≤ B ∧ B ⊓ C = ⊥ ∧ B ⊔ C = ⊤ ∧ rk C = exc N A := by
  obtain ⟨C, cc, l, d, -, r⟩ := v.rich.exists_compl_in (v.field_le_overfield_const fa) cn
  obtain ⟨D, cd, i⟩ := v.rich.exists_isCompl (v.field_le_overfield_const (Class.sup _ (v.const_le cc) fa))
  replace i := ((disjoint_iff.2 d).symm.isCompl_sup_right_of_isCompl_sup_left i).symm
  obtain ⟨g, e, o⟩ := exists_perm_off_family (ι := fun _ : Bool => Unit) (κ := fun _ : Bool => Unit) c (X := fun b => cond b N A)
    (Bool.forall_bool.2 ⟨a, n⟩) fun b => cond b C (A ⊔ D)
  refine ⟨perm g C, perm g (A ⊔ D), by simpa, v.field.perm_mem g (Class.sup _ fa (v.const_le cd)), o true, o false, (e true).le.trans' (by simpa),
    (e false).ge.trans (by simp), ?_, ?_, by simpa⟩
  · simpa using congrArg (perm g ·) i.inf_eq_bot
  · simpa using congrArg (perm g ·) i.sup_eq_top

theorem mul_le_excess (m : p ∈ v.frames) (f : S.Fits p E) (c : R.Countable) (d : Disjoint p.sites R) (w : On R W) (z : On R Z) (b : On R B) (fb : v.field B)
    (cn : v.const N) (fa : v.field A) (n : On (p.sites ∪ R)ᶜ N) (a : On (p.sites ∪ R)ᶜ A) :
    exc (W ⊓ p.space) (Z ⊔ v.jets p E B) * exc N A ≤ exc (W ⊓ p.space ⊓ N) (Z ⊔ v.jets p E B ⊔ v.jets p E A) := by
  obtain ⟨C, A', cc, fa', oc, a', l, l', i, s, r⟩ := exists_compl v (p.countable.union c) cn fa n a
  have db : v.dom p B := ⟨fb, On.compl b d⟩
  have da : v.dom p A' := ⟨fa', On.mono a' (by simp)⟩
  have dc : v.dom p C := v.dom_const cc (On.mono oc (by simp))
  have ou := v.on_jets m f da a'
  have h₁ : Z ⊓ p.space = Z ⊓ v.jets p E A' ⊔ Z ⊓ v.jets p E C := by
    rw [← Indep.inf_sup (by sites) (by sites [v.on_jets m f dc oc]), ← v.jets_sup m f da dc, s, v.jets_top m f, pow_unit]
  have h₂ : v.jets p E B = v.jets p E B ⊓ v.jets p E A' ⊔ v.jets p E B ⊓ v.jets p E C := by
    rw [← v.jets_inf m f db da, ← v.jets_inf m f db dc, ← v.jets_sup m f (Class.inf _ db da) (Class.inf _ db dc), ← Indep.inf_sup (by sites) (by sites), s,
      inf_top_eq]
  have le (X : Ω.Sub Unit) : v.jets p E X ≤ p.space := by simpa using v.jets_le p E X
  have h : (Z ⊔ v.jets p E B ⊔ v.jets p E A') ⊓ p.space ≤ (Z ⊔ v.jets p E B) ⊓ v.jets p E C ⊔ v.jets p E A' := by
    rw [sup_assoc, sup_comm Z, sup_inf_assoc_of_le _ (sup_le (le _) (le _))]
    exact sup_le (sup_le (h₂.le.trans (by order)) le_sup_right) (h₁.le.trans (by order))
  replace h := inf_le_inf_right (v.jets p E C) h
  rw [sup_inf_assoc_of_le _ inf_le_right, ← v.jets_inf m f da dc, i, v.jets_bot m f, inf_assoc, inf_of_le_right (le C)] at h
  replace h := h.trans (sup_le inf_le_left ((v.K_le_jets p E B).trans le_sup_right))
  have k : W ⊓ p.space ⊓ C ≤ v.jets p E C := by rw [v.jets_const m f cc dc.2, Frame.mark, pow_unit, pow_unit]; order
  rw [← r, ← excess_inf_eq_mul_rk₂ (S := p.sites ∪ R) (by sites [p.on_space]) (by sites [v.on_jets m f db b]) oc]
  refine (excess_mono₃ le_rfl h).trans ?_
  rw [Jets.excess_inf_of_le₈ k]
  exact excess_mono₃ (inf_le_inf_left _ l) (sup_le_sup_left (v.jets_mono m f ⟨fa, On.mono a (by simp)⟩ da l') _)

variable (S) in
def FitsWideFrames (u : ℝ) (φ : Profile G) : Prop := tsupport φ ⊆ S.nhd ∧ S.bound * φ.peak ≤ u

variable (S) in
structure Cells (u : ℝ) (β ψ β' E : Profile G) : Prop where
  first : FitsWideFrames S u β
  step : FitsWideFrames S u ψ
  last : FitsWideFrames S u β'
  star : FitsWideFrames S u β'.star
  all : FitsWideFrames S u E
  margin : ∃ C, FitsWideFrames S u C ∧ Margin ψ β C ∧ Margin β'.star C E

structure Chain (u : ℝ) (T T' p : Frame Ω G P) : Prop where
  first : T ∈ v.frames ∧ u ≤ T.width
  second : T' ∈ v.frames ∧ u ≤ T'.width
  third : p ∈ v.frames ∧ u ≤ p.width
  apart : Disjoint T.sites T'.sites
  off : Disjoint (T.sites ∪ T'.sites) p.sites

variable {v}

omit [IsRich Ω] in
theorem FitsWideFrames.fits (s : FitsWideFrames S u φ) (h : T ∈ v.frames ∧ u ≤ T.width) : S.Fits T φ := ⟨v.subset h.1, s.1, s.2.trans h.2⟩

namespace Chain

variable (h : Chain v u T T' p) (c : Cells S u β ψ β' E)
include h

omit [IsRich Ω] in
theorem translate (g : G) : Chain v u T (T'.translate g) (p.translate g) :=
  ⟨h.first, ⟨v.translate_mem h.second.1 g, h.second.2⟩, ⟨v.translate_mem h.third.1 g, h.third.2⟩, h.apart, h.off⟩

include c

theorem excess_chain_eq : exc (T.space ⊓ T'.space ⊓ p.space) (T.K v.pt β ⊔ T.D T' ψ ⊔ p.D T' β') = T.unit * β.area * (T'.unit * ψ.area * (p.unit * β'.area)) := by
  obtain ⟨a, a', b, d, o⟩ := h
  have o' := (Set.disjoint_union_left.1 o).2
  have e := v.excess_inf_space_jets₂ a'.1 (c.step.fits a') (v.dom_K b.1 o' β'.star) (v.const_space b.1) (On.compl p.on_space o')
  rw [v.jets_K a'.1 (c.step.fits a') b.1 o' (c.star.fits a') (c.star.fits b), S.exc_K (c.star.fits b), Divisor.area_star, Frame.D_star, pow_unit] at e
  have cd := v.const_D b.1 a'.1 o'.symm (c.last.fits b) (c.last.fits a')
  have od : On T.sitesᶜ (p.D T' β') := by sites [p.on_D T' β']
  have f := c.first.fits a
  rw [← e, ← v.excess_inf_space_jets₂ a.1 f (Class.sup _ (v.dom_const cd od) (v.dom_K a'.1 d ψ)) (Class.inf _ (v.const_space b.1) (v.const_space a'.1))
    (by sites [p.on_space, T'.on_space]), v.jets_sup a.1 f (v.dom_const cd od) (v.dom_K a'.1 d ψ), v.jets_const a.1 f cd od,
    v.jets_K a.1 f a'.1 d (c.step.fits a) (c.step.fits a'), ← Jets.excess_inf_of_le₈ (inf_le_left.trans inf_le_left), sup_inf_assoc_of_le _ (by simp), Frame.mark,
    pow_unit, pow_unit]
  congr 1 <;> ac_rfl

theorem excess_chain_jets : exc (T.space ⊓ T'.space ⊓ p.space) (T.K v.pt β ⊔ T.D T' ψ ⊔ v.jets p E (T'.K v.pt β')) =
    T.unit * β.area * (T'.unit * ψ.area * (p.unit * β'.area)) := by
  rw [← h.excess_chain_eq c]
  obtain ⟨a, a', b, d, o⟩ := h
  obtain ⟨C, s, m, m'⟩ := c.margin
  have o' := (Set.disjoint_union_left.1 o).2
  have k := S.le_D_sup (A := 0) (c.step.fits a) (c.step.fits a') d (c.first.fits a) v.pt (by simpa using m)
  have k' := S.le_D_sup (A := 0) (c.star.fits a') (c.star.fits b) o' (s.fits a') v.pt (by simpa using m')
  rw [Frame.K_zero] at k k'
  rw [Frame.D_star] at k'
  have := T.on_space; have := T'.on_space; have := p.on_space; have := p.on_K v.pt E; have := p.on_D T' β'
  replace k' := inf_le_inf_right T.space (k'.trans (sup_le_sup_left inf_le_left _))
  rw [Indep.sup_inf (by sites) (by sites [T'.on_K v.pt C]), inf_comm T'.space, inf_comm (T'.K ..)] at k'
  rw [v.jets_K b.1 (c.all.fits b) a'.1 o'.symm (c.last.fits b) (c.last.fits a'), ← sup_assoc,
    ← exc_sup_inf_of_indep (T.D T' ψ ⊔ p.D T' β') (T.K v.pt β) (inf_le_left.trans inf_le_right) (by ac_rfl) (by simp) (by sites [T.on_K v.pt β]) (by sites),
    ← exc_sup_inf_of_indep _ _ (inf_le_left.trans inf_le_left) rfl (by simp) (by sites) (by sites), sup_of_le_left]
  exact k'.trans (sup_le (inf_le_left.trans le_sup_right) (k.trans (by order)))

theorem le_excess_chain_jets (cn : v.const N) (fa : v.field A) (n : On (p.sites ∪ (T.sites ∪ T'.sites))ᶜ N) (a : On (p.sites ∪ (T.sites ∪ T'.sites))ᶜ A) :
    T.unit * β.area * (T'.unit * ψ.area * (p.unit * β'.area)) * exc N A ≤
      exc (T.space ⊓ T'.space ⊓ (p.space ⊓ N)) (T.K v.pt β ⊔ T.D T' ψ ⊔ v.jets p E (T'.K v.pt β' ⊔ A)) := by
  have f := c.all.fits h.third
  rw [← h.excess_chain_jets c, v.jets_sup h.third.1 f (v.dom_K h.second.1 (by sites [h.off]) _) ⟨fa, On.mono a (by simp)⟩, ← sup_assoc, ← inf_assoc]
  exact mul_le_excess v h.third.1 f (T.countable.union T'.countable) h.off.symm (Class.inf _ (On.inl T.on_space) (On.inr T'.on_space))
    (Class.sup _ (On.inl (T.on_K ..)) (T.on_D ..)) (On.inr (T'.on_K ..)) (v.field_K h.second.1 _) cn fa n a

end Chain

end SteinbergRankThree.Picard.Modules.Lower
