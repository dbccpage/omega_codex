import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.HeckeCosets

noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Spectrum Automorphic.Existence
open Automorphic hiding GA
open Matrix.GeneralLinearGroup (upperRightHom)
open RankTwoForms.Statement (diagonalGL Eigenform)
variable {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA 2 E → ℂ} {α : Fin 2 → ℂ} {ϖ : (v.adicCompletion E)ˣ}

namespace Spectrum

theorem localLevel_top : localLevel v ⊤ = maximalCompact 2 v := by
  ext; simp only [mem_localLevel_top, Bounded.mem_maximalCompact, mem_integers, forall_and]

theorem orbit_eq (u : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹) :
    MulAction.orbit (maximalCompact 2 v) (QuotientGroup.mk (heckeMatrix ϖ 1) : _ ⧸ maximalCompact 2 v) = .range fun i => QuotientGroup.mk (coset ϖ i) := by
  rw [show heckeMatrix ϖ 1 = diagonalGL ϖ 1 from Units.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)]
  have mem (i) : QuotientGroup.mk (coset ϖ i) ∈ MulAction.orbit (maximalCompact 2 v) (QuotientGroup.mk (diagonalGL ϖ 1) : _ ⧸ maximalCompact 2 v) := by
    obtain _ | b := i
    · have m : Matrix.GeneralLinearGroup.swap _ 0 1 ∈ maximalCompact 2 v := ⟨_, Matrix.GeneralLinearGroup.map_swap ..⟩
      refine ⟨⟨_, m⟩, .trans (congrArg QuotientGroup.mk (Units.ext ?_)) (QuotientGroup.mk_mul_of_mem _ m)⟩
      ext1 i j; fin_cases i <;> fin_cases j <;> simp [coset, Subgroup.smul_def, Matrix.mul_apply, Matrix.swap, Matrix.vecMul, dotProduct]
    · exact ⟨⟨_, localLevel_top.le (upper_mem_localLevel (x := digit b) ((norm_int_le ..).trans (by simp)))⟩, rfl⟩
  refine subset_antisymm ?_ (Set.range_subset_iff.2 mem)
  rw [← MulAction.orbit_eq_iff.2 (mem none)]
  rintro _ ⟨k, rfl⟩
  obtain ⟨σ, h⟩ := exists_perm u (localLevel_top.ge k.2)
  exact ⟨_, QuotientGroup.eq.2 (localLevel_top.le (h none))⟩

theorem hecke_two (s : HasSatake v φ α) (p : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (g) :
    ∑ᶠ b : 𝓞 E ⧸ v.asIdeal, φ (g * upperRightHom (RankTwoForms.Statement.adeleAt v (digit b)) * diagonalGL (atFin v ϖ) 1) +
      φ (g * diagonalGL 1 (atFin v ϖ)) = √(pnorm v : ℝ) * (α 0 + α 1) * φ g := by
  have u := (norm_eq_zpow p).trans (zpow_neg_one _)
  have := Fintype.ofFinite (𝓞 E ⧸ v.asIdeal)
  have e (h) : φ (g * matrixAt v (QuotientGroup.mk h : _ ⧸ maximalCompact 2 v).out) = φ (g * localGL v h) := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact 2 v) h
    rw [e, map_mul, ← mul_assoc, s.1 k k.2]
    refine congrArg (fun x => φ (g * x)) (Cusp.GA.ext ((compArch_matrixAt h).trans (arch_localGL h).symm) fun w => ?_)
    obtain rfl | ne := eq_or_ne w v
    exacts [(comp_matrixAt h).trans (ev_localGL h).symm, (comp_matrixAt_ne ne h).trans (ev_localGL_ne ne h).symm]
  have h := s.hecke ϖ p 1 le_rfl one_le_two g
  rw [orbit_eq u, finsum_mem_range fun _ _ h => coset_inj u (localLevel_top.ge (QuotientGroup.eq.1 h)), finsum_eq_sum_of_fintype,
    Fintype.sum_option, add_comm] at h
  simp only [e, coset, Option.elim, map_mul, localGL_upper, localGL_diagonal, map_one, ← mul_assoc] at h
  rw [finsum_eq_sum_of_fintype, h]; simp [Finset.powersetCard_one]

theorem constant_two (h : IsCuspForm φ) (g) : ∫ x in domain E, φ (upperRightHom x * g) = 0 := by
  have e (x : Fin 2 → Fin 2 → Adele E) : unipotent 1 x = upperRightHom (x 0 1) :=
    Units.ext <| Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [unipotent_apply]
  have m := (measurePreserving_eval (fun _ : Fin 2 => volume.restrict (domain E)) 1).comp (measurePreserving_eval (fun _ : Fin 2 => Tate.cell E (Fin 2)) 0)
  rw [← m.map_eq, integral_map m.aemeasurable (h.2.comp' (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const g)).aestronglyMeasurable]
  simpa only [e] using! (isCuspidal_iff h.2 h.left).1 h.cuspidal 1 one_pos one_lt_two g

theorem cuspidal_two (h : IsCuspForm φ) [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] (μ : Measure (AdeleClass E)) [μ.IsAddHaarMeasure]
    (g : GA 2 E) : ∫ x, φ (upperRightHom x.out * g) ∂μ = 0 := by
  have p : Tate.Periodic fun x : Adele E => φ (upperRightHom x * g) := fun a x => by
    dsimp only; rw [AddChar.map_add_eq_mul, mul_assoc, ← map_upper, h.left]
  obtain ⟨ν, _, e⟩ := p.exists_haar (h.2.comp' (Matrix.GeneralLinearGroup.continuous_upperRightHom.mul_const g))
  rw [μ.isAddInvariant_eq_smul_of_compactSpace ν, integral_smul_nnreal_measure, e.trans (constant_two h g), smul_zero]

theorem exists_ideal (v : Place E) {N : ℕ} (ne : N ≠ 0) :
    ∃ 𝔫 : Ideal (𝓞 E), 𝔫 ≠ ⊥ ∧ ¬v.asIdeal ∣ 𝔫 ∧ ∀ w ≠ v, absAt w 𝔫 = ‖(N : w.adicCompletion E)‖ := by
  obtain ⟨m, 𝔫, d, e⟩ := WfDvdMonoid.max_power_factor (a₀ := Ideal.span {(N : 𝓞 E)}) (by simpa) v.irreducible
  have z : 𝔫 ≠ ⊥ := by rintro rfl; exact d (dvd_zero _)
  refine ⟨𝔫, z, d, fun w h => ?_⟩
  have e := congrArg (absAt w) e
  rw [absAt_mul (pow_ne_zero _ v.ne_bot) z, absAt_eq_one (𝔫 := _ ^ m) fun d => h <| IsDedekindDomain.HeightOneSpectrum.ext <|
    (prime_dvd_prime_iff_eq w.prime v.prime).1 (w.prime.dvd_of_dvd_pow d), absAt_span (by simpa)] at e
  simpa using e.symm

end Spectrum

theorem exists_eigenform (h : IsCuspForm φ) (s : HasSatake v φ α) : ∃ f : Eigenform E, ¬v.asIdeal ∣ f.level ∧ f.α v = α 0 ∧ f.β v = α 1 := by
  obtain ⟨N, ne, ψ, h, s, ⟨ω, central⟩, level, eigen⟩ := exists_hasLevel h s
  obtain ⟨𝔫, ne, prime, size⟩ := exists_ideal v ne
  have this (w : Place E) : ∃ β, (w = v → β = α) ∧ (¬w.asIdeal ∣ 𝔫 → HasSatake w ψ β) := by
    obtain rfl | ne := eq_or_ne w v
    · exact ⟨α, fun _ => rfl, fun _ => s⟩
    by_cases d : w.asIdeal ∣ 𝔫
    exacts [⟨α, (absurd · ne), absurd d⟩, (eigen w (size w ne ▸ absAt_eq_one d)).imp fun _ s => ⟨(absurd · ne), fun _ => s⟩]
  choose β same satake using this
  have diagonal (z : Idele E) : diagonalGL z z = centre z := Units.ext <| Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  refine ⟨{
    φ := ψ, ω, level := 𝔫, α := (β · 0), β := (β · 1), level_ne_bot := ne, ne_zero := h.1, continuous := h.2, bounded := h.3, left := h.4
    central := fun z => diagonal z ▸ central z, right := fun g k m => ?_, cuspidal := cuspidal_two h
    hecke := fun w ϖ d => hecke_two (satake w d), det := fun w ϖ d u => ?_ }, prime, by simp [same v rfl]⟩
  · have m := mem_congruence.1 ((mem_congruence_iff ne).2 m)
    rw [← s.1 _ (inv_mem (localLevel_top.le (localLevel_eq_top (absAt_eq_one prime) ▸ m.2 v) : comp v k ∈ _)), mul_assoc]
    refine congr($(level _ (mem_principal.2 ⟨by simpa using! m.1, fun w => ?_⟩)) g)
    obtain rfl | ne := eq_or_ne w v
    · simp
    · rw [MonoidHom.map_mul, comp_matrixAt_ne ne, mul_one, Spectrum.Near, Spectrum.Near, ← size w ne]; exact mem_localLevel.1 (m.2 w)
  · obtain ⟨g, ne⟩ : ∃ g, ψ g ≠ 0 := Function.ne_iff.1 h.1
    exact mul_right_cancel₀ ne (by rw [← central, apply_uniformiser (satake w d) u, Fin.prod_univ_two])

end RamanujanBound.Cusp
