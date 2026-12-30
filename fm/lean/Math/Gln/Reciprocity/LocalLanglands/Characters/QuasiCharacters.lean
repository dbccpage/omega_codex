import Gln.Reciprocity.LocalLanglands.Compatibility.Interface
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters

open NumberField Filter Matrix Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory.Chars
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf isobaricSupport localComponentClass sat tens)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt}
theorem q_eq (x : Pt) : (x.q : ℂ) = (SymplecticTransfer.qv x.v : ℂ) := by
  have h := (LocalCoefficients.wlf.weil.phi x).2.2.2
  show _ = ((Ideal.absNorm x.v.asIdeal : ℝ) : ℂ)
  rw [← h]; simp
theorem nu_unif (s : ℂ) : (nu x s (SymplecticTransfer.unif x.v) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
  rw [E.coe_normQuasicharacter, show E.F.od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x, q_eq]; simp
theorem ex_exp (x : Pt) (c : ℂˣ) : ∃ z : ℂ, nu x z (SymplecticTransfer.unif x.v) = c := by
  have q0 : (SymplecticTransfer.qv x.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ x.v)
  have l0 : Complex.log (SymplecticTransfer.qv x.v) ≠ 0 := by
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  refine ⟨-(Complex.log c / Complex.log (SymplecticTransfer.qv x.v)), Units.ext ?_⟩
  rw [nu_unif, Complex.cpow_def_of_ne_zero q0, neg_neg, mul_div_cancel₀ _ l0, Complex.exp_log (Units.ne_zero _)]
theorem ker_nhds {ω : Chr x} (h : Continuous ω) : ∀ᶠ b in 𝓝 1, ω b = 1 := by
  have : Continuous (GeneralLinearGroup.scalar (Fin 1) : (AdelicSymplecticBasics.Fv x.k x.v)ˣ → AutomorphicComparison.GLv (Fin 1) x.v) :=
    Continuous.units_map _ (continuous_matrix fun i j => by
      simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using continuous_id')
  filter_upwards [(this.tendsto' 1 1 (map_one _)).eventually
    (AutomorphicRepresentationsGL.Loc.char_open (ω.comp GeneralLinearGroup.det) (h.comp det_cont))] with z hz
  exact Units.ext (by simpa using hz)
theorem quasi (ω : Chr x) (h : Continuous ω) : ∃ (ξ : Chr x) (z : ℂ), Continuous ξ ∧ IsOfFinOrder ξ ∧ ω = ξ * nu x z := by
  obtain ⟨z, hz⟩ := ex_exp x (ω (SymplecticTransfer.unif x.v))
  have c : Continuous (ω * nu x (-z)) := h.mul (nu_cont _)
  refine ⟨ω * nu x (-z), z, c, ?_, by rw [mul_assoc, ← nu_add, neg_add_cancel, nu_zero, mul_one]⟩
  have u : (ω * nu x (-z)) (SymplecticTransfer.unif x.v) = 1 := by
    rw [nu_neg, MonoidHom.mul_apply, MonoidHom.inv_apply, hz, mul_inv_cancel]
  generalize ω * nu x (-z) = ξ at c u
  obtain ⟨m, m0, hm⟩ := R.exists_pow_units_mem_of_isOpen (v := x.v) (U := ξ.ker) (Subgroup.isOpen_of_mem_nhds _ (g := 1) (ker_nhds c))
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, MonoidHom.ext fun a => ?_⟩
  have : ξ ((a * SymplecticTransfer.unif x.v ^ (-F.od a)) ^ m) = 1 := hm _ (F.mem_completionUnits_iff_ord.2 (by
    rw [F.completion_ord_mul, F.completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer]; simp))
  rw [map_pow, map_mul, map_zpow, u, _root_.one_zpow, mul_one] at this
  exact this
theorem chQ_nu_eq_triv_mul_nrm (x : Pt) (z : ℂ) : chQ x (nu x z) = WeilDeligneTheory.triv x.W * nrm x.k x.P z := by
  have := E.character_mul_normQuasicharacter (x := x) LocalCoefficients.wlf.rc 1 z
  rw [one_mul] at this
  exact this
end LocalLanglandsTheory.Chars
