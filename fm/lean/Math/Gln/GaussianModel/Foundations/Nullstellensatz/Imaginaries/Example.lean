import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.Covers
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Example
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Example
import Gln.GaussianModel.Foundations.Nullstellensatz.Corollaries
import Gln.GaussianModel.Foundations.Integers.Nonvacuity

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Integers Set Mean

theorem exists_system {K : Lin} [Tensor K] [Complete K] (rich : Rich K) (E : Extension K) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (lie : NoSmallSubgroups G) (γ : Galois.Action G E.Ω) (f : γ.Faithful) (fix : γ.fixed = E.j.range) {g : G} (ne : g ≠ 1) :
    ∃ (s : ClosedSystem K) (ρ : _), s.Solves E.j ρ ∧ ∀ ρ, ¬s.Solves (.id K) ρ := by
  borelize G
  obtain ⟨P, u, spin⟩ := lieGaloisExtensionHypotheses_holds G lie K E γ rich f fix
  obtain ⟨n, π, c, inj⟩ := (example73 G lie).1
  obtain ⟨β, h⟩ := theorem73 G n π c inj
  obtain ⟨C, t, -, br⟩ := h β le_rfl K E.Ω P E.j γ u rich spin
  obtain ⟨ρ, m⟩ := br.nonempty
  obtain ⟨b, k⟩ := m.1.bounded
  refine ⟨⟨P, {b}, by simp, {entropy ρ}, Unit, fun _ => 2, fun _ => C, fun _ => t, fun _ => Flag.pair (P.statePower ρ 2) (img E.j.toEmb C)⟩, ρ,
    ⟨m.1, fun _ e => e ▸ k.mono Icc_subset_Iic_self, fun _ e => e.le, fun _ => le_rfl⟩, fun y s => ne (f g fun ι _ X => ?_)⟩
  replace s := s.image E.j
  have e := br.generates _ ⟨s.state, fun F x k => (m.2 F x k).trans (add_le_add (s.entropy _ rfl) (s.pair ()))⟩
  exact γ.fixed_apply.1 ((e.ge.trans ((sup_le le_rfl (iSup_le fun t => SubField.single_le.2 (E.j.range_self (y t)))).trans fix.ge)) trivial) g

theorem coversExample : CoversExample := by
  obtain ⟨L, _, _, Θ, F, ⟨Γ, _, _, _, _, _, ⟨A⟩⟩, lt⟩ := Integers.proper_cover
  have r : Θ.field.Rich := Integers.rich le_sup_left
  obtain ⟨γ, ne⟩ : ∃ γ : Γ, γ ≠ 1 := by
    by_contra! h; exact lt.not_ge fun _ _ X x => A.fixed_iff.2 ⟨x, fun g => h g ▸ A.one_apply x⟩
  obtain ⟨G, _, _, _, -, -, π, lie, c, onto, ker⟩ := exists_lie Γ (compl_singleton_mem_nhds ne.symm)
  have := onto.compactSpace c
  obtain ⟨N, E, -⟩ := A.quotient π c onto
  refine ⟨L, _, inferInstance, inferInstance, ‹_›, Θ, ?_, ?_⟩
  · borelize G
    obtain ⟨u, S, -, n⟩ := (Theory.out L).exists_normal E r countable_empty
    obtain ⟨g, d⟩ := Site.exists_disjoint n.countable n.countable
    obtain ⟨c, m, x, sol⟩ := (E.normalFacts r n).cocycle d
    obtain ⟨c, rfl⟩ := Label.exists_image Θ.field.incl.toEmb fun V => Θ.field.exists_incl (m V)
    refine ⟨G, _, _, ‹_›, ‹_›, _, ‹_›, c, u, S, g, lie, sol, fun m => ker γ (Label.translate_injective (u := u) (Label.ext fun V v => ?_)) rfl, fun δ p => ?_⟩
    · simp [v, ← n.normal _ v, E.fixes _ (m V)]
    obtain ⟨η, q, k⟩ := Rough.isCocycle_ofLabel (x.of_image _) p
    obtain ⟨f, near⟩ := exists_rounding G (lt_min q p)
    simp only [le_min_iff, forall_and] at near
    exact ⟨_, k f near.1, fun V v => by
      simpa only [Rough.ofLabel_apply, c.map_apply v.measurableSet, c.map_apply Metric.isClosed_cthickening.measurableSet] using within_round c f.measurable near.2 V v⟩
  obtain ⟨c, e⟩ := exists_fEmb_lift Θ.field.incl (constants L).incl fun _ _ X => Θ.field.exists_incl (SubField.sup_left ((constants L).incl_mem X))
  obtain ⟨i, q⟩ := exists_fEmb_lift N.incl Θ.field.incl fun _ _ X => N.exists_incl (E.le (Θ.field.incl_mem X))
  have k : i.range.image N.incl = Θ.field := by rw [SitedFieldEmbedding.range, SubField.image_image, q]; exact SubField.range_incl _
  obtain ⟨s, ρ, h, no⟩ := exists_system (.of_image Θ.field.incl (by convert r; exact Θ.field.range_incl)) ⟨N.lin, i⟩ lie E.action E.faithful_action
    (E.fixed_action.trans ((congrArg _ k.symm).trans (SubField.preimage_image _))) (g := π γ) (ker γ · rfl)
  exact ⟨s, c, _, _, _, ⟨_, _, h⟩, no, e, h.approximate c⟩

end GaussianFoundations.Nullstellensatz.Imaginaries
