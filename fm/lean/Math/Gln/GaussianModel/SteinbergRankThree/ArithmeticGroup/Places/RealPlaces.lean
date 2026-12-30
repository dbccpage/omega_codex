import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.FiniteCompletion

noncomputable section

namespace SteinbergRankThree.Places

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Function

variable [Datum]

open Polynomial in
theorem nonempty_real [Algebra E ℝ] : Nonempty (Alg ℝ ≃ₐ[ℝ] M3 ℝ) := by
  by_contra n
  refine absurd (finrank_le_one (R := ℝ) (1 : Alg ℝ) fun x => ?_) (by simp [Module.finrank_eq_card_basis (Alg.basis ℝ)])
  have d : (X ^ 3 + C (trd x) * X ^ 2 + C (reducedMiddleCoeff x) * X + C (reducedNorm₂ x)).natDegree = 3 := by compute_degree!
  by_contra! k
  refine absurd (d ▸ (irreducible_of_degree_le_three_of_not_isRoot (by rw [d]; simp) fun t z => n ?_).natDegree_le_two) (by simp)
  refine Alg.nonempty_algEquiv (x := algebraMap ℝ _ t + x) (fun e => k (-t) ?_) (by simpa [reducedNorm_algebraMap_add] using z)
  rw [eq_neg_of_add_eq_zero_right e, neg_smul, Algebra.algebraMap_eq_smul_one]

theorem inf_ext {a b : mixedEmbedding.mixedSpace E} (h : ∀ w, a.1 ⟨w, IsTotallyReal.isReal w⟩ = b.1 ⟨w, IsTotallyReal.isReal w⟩) : a = b :=
  Prod.ext (funext fun w => h w) (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)).elim)

theorem exists_realSplit (w : {w : InfinitePlace E // w.IsReal}) : ∃ s : Split ℝ, ∀ r, s.val r = (Away.inf r).1 w := by
  classical
  let φ : Scal →+* ℝ := (Pi.evalRingHom _ w).comp ((RingHom.fst _ _).comp Away.inf)
  let := (φ.comp (algebraMap E _)).toAlgebra
  let f : Scal.Factor ℝ := {
    val := ⟨φ, fun _ => rfl⟩
    single a := Away.proj lam (withArch (Pi.single w a, 0) 0)
    val_single := by simp [φ]
    single_val r := Scal.ext (by simp [φ, Prod.ext_iff, ← Pi.single_mul_left]) (by simp)
    continuous_val := (continuous_apply w).comp Away.continuous_inf.fst
    continuous_single := Away.continuous_proj.comp (continuous_withArch ((continuous_single (A := fun _ => ℝ) w).prodMk continuous_const) continuous_const) }
  exact ⟨f.split nonempty_real.some, fun _ => rfl⟩

theorem reducedNorm_surjective_addr : Surjective (reducedNorm₂ (R := Scal)) := fun r => by
  have q (v : Place E) (h : v ≠ lam) : ∃ x, reducedNorm₂ x = Away.fin v h r ∧ ((∃ y, reducedNorm₂ y = Away.fin v h r ∧ ‖Alg.coords y‖ ≤ 1) → ‖Alg.coords x‖ ≤ 1) := by
    by_cases k : ∃ y, reducedNorm₂ y = Away.fin v h r ∧ ‖Alg.coords y‖ ≤ 1
    exacts [k.imp fun _ e => ⟨e.1, fun _ => e.2⟩, (reducedNorm_surjective_completion v _).imp fun _ e => ⟨e, (k · |>.elim)⟩]
  choose a e l using q
  have q (t : ℝ) : ∃ u : ℝ, u ^ 3 = t := by
    obtain p | p := le_total 0 t
    · exact ⟨_, Real.rpow_inv_natCast_pow p three_ne_zero⟩
    · exact ⟨-(-t) ^ ((3 : ℕ) : ℝ)⁻¹, by rw [Odd.neg_pow (by decide), Real.rpow_inv_natCast_pow (by simpa) three_ne_zero, neg_neg]⟩
  choose u c using q
  obtain ⟨x, i, f⟩ := Addr.exists_fin_eq (algebraMap Scal _ (Away.proj lam (withArch (u ∘ (Away.inf r).1, 0) 0))) a <| by
    filter_upwards [eventually_algEquiv, eventually_norm_le (Away.adele r)] with v ⟨ρ, k⟩ b h
    refine l v h ⟨ρ.symm (.diagonal (Pi.mulSingle 0 (Away.fin v h r))), by simp [← det_algEquiv ρ], (k ..).2 fun i j => ?_⟩
    rw [ρ.apply_symm_apply, Matrix.diagonal_apply, Pi.mulSingle_apply]; split_ifs
    exacts [b, norm_one.le, by simp]
  refine ⟨x, Scal.ext (inf_ext fun w => ?_) fun v h => by rw [← Addr.reducedNorm_fin, f, e]⟩
  simpa [reducedNorm_smul, c] using congrArg (fun x => (Away.inf (reducedNorm₂ x)).1 ⟨w, IsTotallyReal.isReal w⟩) i

theorem unitNrd_surjective : Surjective unitReducedNorm₂ := fun r =>
  (reducedNorm_surjective_addr r).elim fun _ e => ⟨(isUnit_reducedNorm.1 (e ▸ r.isUnit)).unit, Units.ext e⟩

theorem isOpenMap_unitNrd : IsOpenMap unitReducedNorm₂ := unitReducedNorm₂.isOpenMap_of_sigmaCompact unitNrd_surjective continuous_unitNrd

end SteinbergRankThree.Places
