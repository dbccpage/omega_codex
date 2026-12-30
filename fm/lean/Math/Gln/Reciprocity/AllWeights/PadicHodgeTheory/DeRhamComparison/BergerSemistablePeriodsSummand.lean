import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.SemistablePeriodsQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Defs
import Gln.Reciprocity.FontaineMazur.Comparison.DeRham.Fontaine

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {H : Subgroup (PadicHodge.Γ p)} {L : PadicHodge.LRep p r}

theorem BergerDeRhamPotSemistable.action_eq (g : PadicHodge.Γ p) : ⇑(action (ℓ := p) g) = FontaineMazurTheory.DeRham.Kummer.action p g := rfl

theorem BergerDeRhamPotSemistable.sst (h : Summand (action (ℓ := p)) (H : Set (PadicHodge.Γ p)) L) (rep : PadicHodge.IsRepL H L) {α} (hα : LocalGlobalCompatibility.IsToFontaine (ℓ := p) α) :
    ∃ H' ≤ H, PadicHodge.SSt H' L := by
  obtain ⟨d, R, R', π, s, cont, adm, one, comm, near⟩ := h
  have mem : ∀ᶠ g in nhds 1, g ∈ H := rep.1.mem_nhds H.one_mem
  obtain ⟨U', det', hU'⟩ := adm.dual (R' := FontaineMazurTheory.DeRham.Kummer.dual R) fun g _ => by
    rw [FontaineMazurTheory.DeRham.Kummer.dual_apply, Matrix.transpose_transpose, ← map_mul, inv_mul_cancel, map_one]
  obtain ⟨U, det, hU⟩ := adm
  simp only [BergerDeRhamPotSemistable.action_eq] at hU hU'
  obtain ⟨M, A, hA⟩ := BergerDeRhamPotSemistable.exists_isPeriods (ρ := R') R cont det (hU · trivial) one (mem.mono fun g hg => (comm g hg).2)
  obtain ⟨M', A', hA'⟩ := BergerDeRhamPotSemistable.exists_isPeriods (ρ := fun g => (R' g⁻¹).transpose) (FontaineMazurTheory.DeRham.Kummer.dual R)
    (cont.comp continuous_inv).matrix_transpose det' (hU' · trivial) (π := s.transpose) (s := π.transpose)
    (by rw [← Matrix.transpose_mul, one, Matrix.transpose_one])
    (((continuous_inv.tendsto' 1 1 inv_one).eventually near).mono fun g e => by
      rw [FontaineMazurTheory.DeRham.Kummer.dual_apply, ← Matrix.transpose_mul, e, Matrix.transpose_mul])
  obtain ⟨V, unit, fixes⟩ := hA.exists_fixes (hA.isUnit_det hA' (mem.mono fun g hg => DeR.inv_mul one (fun g hg => (comm g hg).2) hg))
  obtain ⟨H', le, op', fixes⟩ := DeR.exists_subgroup rep.1 fixes
  obtain ⟨W, e⟩ := ((Matrix.isUnit_iff_isUnit_det V).2 unit).map α.mapMatrix
  refine ⟨H', le, ⟨op', fun a ha b hb => rep.2.1 a (le ha) b (le hb), rep.2.2.mono le⟩, W, fun g hg => ?_⟩
  rw [PadicHodge.act, (comm g (le hg)).1, e]
  refine Eq.trans ?_ ((map_mul α.mapMatrix _ _).symm.trans (congrArg α.mapMatrix (fixes g hg)))
  exact congrArg₂ _ (Matrix.ext fun i j => (α.commutes _).symm) (Matrix.ext fun i j => (hα.act g _).symm)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
