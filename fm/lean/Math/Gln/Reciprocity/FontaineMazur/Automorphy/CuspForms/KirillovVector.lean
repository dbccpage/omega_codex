import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.FourierCoefficient

open NumberField Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (jG tG jG_tG_eq_self)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk emb_val upperLeftEmbedMatrix_apply)
open SymplecticTransfer (UniT IntegralGLSubgroup)

namespace FontaineMazurTheory.Automorphy.Bridges

variable {K : Type} [Field K] [NumberField K] {n k N : ℕ} {v : Place K} {τ : Place K → Fin n → ℂ}

theorem emb_mem_integralGLSubgroup (le : k ≤ n) {κ : GL (Fin k) (v.adicCompletion K)} (h : κ ∈ IntegralGLSubgroup v (Fin k)) : emb le κ ∈ IntegralGLSubgroup v (Fin n) := by
  have key {g : GL (Fin k) (v.adicCompletion K)} (hg : SymplecticTransfer.IsIntegralMatrix₃ v g.val) : SymplecticTransfer.IsIntegralMatrix₃ v (emb le g).val := fun i j => by
    rw [emb_val, upperLeftEmbedMatrix_apply, one_apply]
    split_ifs
    exacts [hg _ _, by simp, by simp]
  rw [SymplecticTransfer.mem_integralGLSubgroup] at h ⊢
  exact ⟨key h.1, map_inv (emb le) κ ▸ key h.2⟩

theorem exists_local_vector {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} {ψ} (S : RankinSelbergTheory.IsIrreducibleGeneric₂ ρ ψ) (lt : k < n) :
    ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, W 1 = 1 ∧ ∀ g, W (emb lt.le g) ≠ 0 → ∃ u, UniT u ∧ ∃ κ ∈ IntegralGLSubgroup v (Fin k), g = u * κ := by
  obtain ⟨Λ, S⟩ := S
  induction k with
  | zero =>
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 S.ne
    exact ⟨_, ⟨Λ, S.w, (Λ y)⁻¹ • y, rfl⟩, by simpa using inv_mul_cancel₀ hy,
      fun g _ => ⟨g, fun i => i.elim0, 1, one_mem _, (mul_one g).symm⟩⟩
  | succ k ih =>
    obtain ⟨W, mem, one, supp⟩ := ih lt.le
    obtain ⟨j, fix, pos⟩ := ((LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_eventually_congruence_invariant S.s mem lt.le).and (eventually_gt_atTop 0)).exists
    obtain ⟨W', mem', eq⟩ := (LocalHarmonicAnalysis.WhittakerTypeLFactors.absorb S.c S.c1 S.s lt mem).1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.bl (SymplecticTransfer.eA _ _) (-j))
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ballIndicator_apply] at eq
    refine ⟨W', mem', ?_, fun g ne => ?_⟩
    · have := eq 1
      rwa [map_one, one, Units.val_one, vecMul_one, sub_self, norm_zero, if_pos (by unfold SymplecticTransfer.qv; positivity), mul_one] at this
    rw [eq, mul_ne_zero_iff, ite_ne_right_iff] at ne
    obtain ⟨κ, hκ, row⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.trK pos ne.2.1
    obtain ⟨g', x, e⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.mirabolic_decomposition₂ (p := g * κ⁻¹) (by
      rw [Units.val_mul, ← vecMul_vecMul, ← row, vecMul_vecMul, ← Units.val_mul]; simp)
    rw [mul_inv_eq_iff_eq_mul] at e
    obtain ⟨u, hu, κ', hκ', rfl⟩ := supp g' fun zero => ne.1 <| by
      rw [e, fix κ hκ, map_mul, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_xk', LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
      obtain ⟨Λ', hΛ, y, rfl⟩ := mem
      simp only [map_mul, Module.End.mul_apply, hΛ _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _), zero, mul_zero]
    exact ⟨xk k.lt_succ_self x * emb k.le_succ u,
      unitriangular_iff_mem_unipotent.2 (mul_mem (unitriangular_iff_mem_unipotent.1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ _)) (unitriangular_iff_mem_unipotent.1 (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hu))), emb k.le_succ κ' * κ,
      mul_mem (emb_mem_integralGLSubgroup _ hκ') (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ j hκ), by simp only [e, map_mul, mul_assoc]⟩

structure IsVector (le : k ≤ n) (N : ℕ) (τ : Place K → Fin n → ℂ) (φ : RankinSelbergTheory.G K n → ℂ) (f : RankinSelbergTheory.ArchimedeanGL₃ K k → ℂ)
    (W : ∀ v : Place K, GL (Fin n) (v.adicCompletion K) → ℂ) : Prop where
  smooth : RankinSelbergTheory.IsSmoothBoundedCuspidal φ
  eq : ∀ g, coeff 1 φ (emb le g) = f (tG g).1 * ∏ᶠ v, W v (emb le (component v g))
  arch_one : f 1 = 1
  arch_support : ∀ h, f h ≠ 0 → ∃ u ρ, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u ∧ displacement (jG (ρ, 1) : G K k) ≤ 1 / 2 ∧ h = u * ρ
  one : ∀ v, W v 1 = 1
  level : ∀ v, ∃ j, ∀ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin k) j, ∀ g, W v (emb le (g * κ)) = W v (emb le g)
  support : ∀ v, Divides v N → ∀ g, W v (emb le g) ≠ 0 → ∃ u, UniT u ∧ ∃ κ ∈ IntegralGLSubgroup v (Fin k), g = u * κ
  spherical : ∀ v, ¬Divides v N → ∃ α, AutomorphicRepresentationsGL.ms α = AutomorphicRepresentationsGL.ms (τ v) ∧ SymplecticTransfer.IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) α (W v)

theorem eventually_exists_vector (h : IsCuspidal τ) (lt : k < n) : ∀ᶠ N in divisible, ∃ φ f W, IsVector lt.le N τ φ f W := by
  have hn : 0 < n := by omega
  obtain ⟨π, α, unit, sat⟩ := h.exists_cusp hn
  obtain ⟨loc, same, w, -, w1, -, fac⟩ := RankinSelbergTheory.Main.facEx K n π true hn unit
  have gw (v) : RankinSelbergTheory.IsIrreducibleGeneric₂ (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) := RankinSelbergTheory.isIrreducibleGeneric_of_generic (loc v).1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) (loc v).2.2
  filter_upwards [eventually_off (sat.and LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram), eventually_ge_nat 1] with N good pos
  have (v : Place K) : ∃ W ∈ AutomorphicRepresentationsGL.Wh (π.loc v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v), W 1 = 1 ∧
      (Divides v N → ∀ g, W (emb lt.le g) ≠ 0 → ∃ u, UniT u ∧ ∃ κ ∈ IntegralGLSubgroup v (Fin k), g = u * κ) ∧
      (¬Divides v N → SymplecticTransfer.IsCasselmanShalika (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (α v) W) := by
    by_cases hv : Divides v N
    · obtain ⟨W, mem, one, supp⟩ := exists_local_vector (gw v) lt
      exact ⟨W, mem, one, fun _ => supp, fun k => absurd hv k⟩
    · obtain ⟨W, mem, cs⟩ := RankinSelbergTheory.sph_cs (loc v).1 (good v hv).1.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (good v hv).2 (loc v).2.2
      exact ⟨W, mem, RankinSelbergTheory.cs_one cs, fun k => absurd k hv, fun _ => cs⟩
  choose W mem one supp cs using this
  obtain ⟨φ, -, hφ, eq⟩ := fac π unit same W ⟨mem, (eventually_not_divides pos).mono fun v hv =>
    ⟨one v, fun _ => RankinSelbergTheory.cs_K (cs v hv)⟩⟩
  obtain ⟨f, T, -, f1, -, small, op, kir, -⟩ := RankinSelbergTheory.kirillov_holds K k n lt true {ρ | displacement (jG (ρ, 1) : G K k) ≤ 1 / 2}
    (((continuous_displacement.comp (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.comp (Continuous.prodMk_left 1))).tendsto 1).eventually_le_const
      (by simp [Prod.mk_one_one, displacement_one]))
  refine ⟨_, f, W, (op 0).sc φ hφ, fun g => ?_, f1, fun h ne => ?_, one,
    fun v => (LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerModel_eventually_congruence_invariant (gw v).choose_spec.s (mem v) lt.le).exists, supp, fun v hv => ⟨_, (good v hv).1.2, cs v hv⟩⟩
  · have arch (g : G K k) : (tG (emb lt.le g)).1 = (fun w => emb lt.le ((tG g).1.1 w), fun w => emb lt.le ((tG g).1.2 w)) :=
      Prod.ext (funext fun w => map_emb _ _ g) (funext fun w => map_emb _ _ g)
    have := kir 0 φ hφ (tG g).1 (tG (emb lt.le g)).2
    rw [show RankinSelbergTheory.archimedeanEmbedding lt.le (tG g).1 = (tG (emb lt.le g)).1 from (arch (jG ((tG g).1, 1))).trans (arch g).symm, eq] at this
    refine this.trans ?_
    simp only [RankinSelbergTheory.pW, w1, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one, one_mul]
    exact congrArg _ (finprod_congr fun v => congrArg _ (map_emb (at_ v) _ g))
  · obtain ⟨u, hu, ρ, hρ, e, -⟩ := small h ne
    exact ⟨u, ρ, hu, hρ, e⟩

end FontaineMazurTheory.Automorphy.Bridges
