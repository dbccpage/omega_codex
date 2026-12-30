import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CommonEigenvector

namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement Spectrum
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ} {α : Fin n → ℂ} {ϖ : (v.adicCompletion E)ˣ}

theorem Spectrum.centre_atFin : centre (atFin v ϖ) = matrixAt v (heckeMatrix (n := n) ϖ n) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [matrixAt_apply, show heckeMatrix ϖ n i j = if i = j then (if i < n then ϖ else 1).1 else 0 from rfl,
    show centre (atFin v ϖ) i j = if i = j then (atFin v ϖ).1 else 0 from rfl, ite_eq_left i.2]
  split_ifs
  · refine Adele.ext ((arch_eq_one_iff.2 fun _ => inf_atFin ϖ).trans (by simp)) fun w => ?_
    obtain rfl | ne := eq_or_ne w v
    · rw [← fin_eq_ev, fin_self]; simp
    · rw [← fin_eq_ev, fin_ne ne]; simp [ne]
  · simp

theorem Spectrum.apply_uniformiser (s : HasSatake v φ α) (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (g) :
    φ (centre (atFin v ϖ) * g) = (∏ i, α i) * φ g := by
  rw [commute_centre, centre_atFin, ← latFun_smul_std s.1, heckeMatrix_smul v u]
  simpa [-Lat.diag_zero, Lat.scale_diag, show latFun v φ (.diag _ _ 0) = φ by simp [latFun_std s.1]] using congrFun (sum_down s n (.diag _ _ 0)) g

theorem Spectrum.exists_hasLevel (h : IsCuspForm φ) (s : HasSatake v φ α) : ∃ N ≠ 0, ∃ ψ : Fn n E, IsCuspForm ψ ∧ HasSatake v ψ α ∧
    HasCentralCharacter ψ ∧ HasLevel N ψ ∧ ∀ u : Place E, ‖(N : u.adicCompletion E)‖ = 1 → ∃ β, HasSatake u ψ β := by
  obtain ⟨N, ne, φ, h, s, level⟩ := exists_level h s
  obtain ⟨ϖ, u, e⟩ : ∃ ϖ : (v.adicCompletion E)ˣ, ϖ.1 = algebraMap E _ (uniformiser v) ∧ primeIdele v = atFin v ϖ := ⟨.mk0 _ _, rfl, rfl⟩
  have u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) := by rw [u, valued_algebraMap, v.valuation_of_algebraMap, intValuation_uniformiser]
  obtain ⟨ψ, like, cusp, central, eigen⟩ := exists_eigen (z := primeIdele v) (c := ∏ i, α i) (φ := φ)
    ((Real.log_pos (one_lt_pnorm' v)).trans_eq (pos_primeClass v).symm)
    (DFunLike.ext _ _ fun g => by rw [rightBy_apply, ← commute_centre, e, apply_uniformiser s u]; rfl) h ne level
  exact ⟨N, ne, ψ, cusp, satake_iff.2 ⟨like.2.2.1 v s.1, fun j => like.2.2.2 _ (.hecke v j s.1) _ ((satake_iff.1 s).2 j)⟩, central, like.2.1,
    fun u e => eigen u (level.isUnramified e)⟩

theorem exists_central {φ : GA n E → ℂ} {α} (h : IsCuspForm φ) (s : HasSatake v φ α) :
    ∃ ψ : GA n E → ℂ, IsCuspForm ψ ∧ HasSatake v ψ α ∧ HasCentralCharacter ψ ∧ ∀ᶠ u in Filter.cofinite, ∃ β, HasSatake u ψ β :=
  have ⟨_, ne, ψ, a, b, c, _, e⟩ := exists_hasLevel h s
  ⟨ψ, a, b, c, (eventually_norm_nat E ne).mono e⟩

end RamanujanBound.Cusp
