import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.Smoothing

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Vectors
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {φ φ' : Fn F}

structure IsCusp (𝔫 : Ideal (𝓞 F)) (φ : Fn F) : Prop where
  left (γ : GL (Fin 2) F) (g) : φ (rationalToAdelicGL2 γ * g) = φ g
  central (z : Idele F) (g) : φ (diagonalGL z z * g) = φ g
  cuspidal (g) : constTerm φ g = 0
  right (g) {k} : k ∈ congruence 𝔫 → φ (g * k) = φ g

theorem exists_cusps (𝔫 : Ideal (𝓞 F)) : ∃ M : Submodule ℂ (Fn F), IsClosed (M : Set (Fn F)) ∧ {φ | IsCusp 𝔫 φ} = M := by
  obtain ⟨T, e⟩ := exists_mean (F := F) (continuous_const (y := 1))
  replace e (φ : Fn F) (g) : constTerm φ g = T φ g := by simp [e, constTerm]
  have i (φ) : IsCusp 𝔫 φ ↔ _ ∧ _ ∧ _ ∧ _ := ⟨fun e => ⟨e.1, e.2, e.3, e.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
  simp only [e] at i
  refine ⟨⟨⟨⟨{φ | IsCusp 𝔫 φ}, ?_⟩, by simp [i]⟩, ?_⟩, show IsClosed {φ | IsCusp 𝔫 φ} from ?_, rfl⟩
  · exact fun {φ φ'} p q => (i _).2 ⟨by simp [p.1, q.1], by simp [p.2, q.2], fun g => by rw [map_add]; simp [← e, p.3, q.3],
      fun g k m => by simp [p.4 g m, q.4 g m]⟩
  · exact fun c φ p => (i _).2 ⟨by simp [p.1], by simp [p.2], fun g => by rw [map_smul]; simp [← e, p.3], fun g k m => by simp [p.4 g m]⟩
  · simp only [i, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | exact isClosed_eq (by fun_prop) (by fun_prop) | apply IsClosed.inter | refine isClosed_iInter fun _ => ?_

def cusps (𝔫 : Ideal (𝓞 F)) : Submodule ℂ (Fn F) := (exists_cusps 𝔫).choose.copy {φ | IsCusp 𝔫 φ} (exists_cusps 𝔫).choose_spec.2

theorem isClosed_cusps : IsClosed (cusps 𝔫 : Set (Fn F)) := by rw [cusps, Submodule.copy_eq]; exact (exists_cusps 𝔫).choose_spec.1

theorem exists_net {V : Set (GA F)} (m : V ∈ 𝓝 1) : ∃ t : Finset (GA F), ∀ {φ ε}, IsCusp 𝔫 φ → (∀ g, ∀ h ∈ V, ‖φ (g * h) - φ g‖ ≤ ε) →
    (∀ p ∈ t, ‖φ p‖ ≤ ε) → ∀ g, ‖φ g‖ ≤ 2 * ε := by
  obtain ⟨Ω, c, red⟩ := reduction F
  have near : ∀ᶠ x : Adele F in 𝓝 0, ∀ k ∈ Ω, k⁻¹ * upperRightHom x * k ∈ V := c.eventually_forall_of_forall_eventually fun k _ =>
    Continuous.tendsto' (f := fun p : Adele F × GA F => p.2⁻¹ * upperRightHom p.1 * p.2) (by fun_prop) _ _ (by rw [AddChar.map_zero_eq_one]; simp) m
  have : Filter.Tendsto (realIdele F) .atTop (fine F) := Filter.tendsto_comap_iff.2 (Real.tendsto_exp_neg_atTop_nhds_zero.congr (by simp))
  obtain ⟨T, high⟩ := (this.eventually (exists_round near)).exists_forall_of_atTop
  obtain ⟨t, -, cover⟩ := (((isCompact_Icc (a := 0) (b := T)).image (continuous_diagonalGL (continuous_realIdele.comp continuous_neg)
    (continuous_const (y := 1)))).mul c).elim_nhds_subcover (fun p => (p⁻¹ * ·) ⁻¹' V) fun p _ => (continuous_const_mul _).tendsto' _ _ (by simp) m
  refine ⟨t, fun {φ ε} e l small g => ?_⟩
  obtain ⟨γ, s, t, pos, k, m', rfl⟩ := red g
  rw [e.left, e.central]
  obtain h | h := le_total t T
  · obtain ⟨p, a, b⟩ := Set.mem_iUnion₂.1 (cover ⟨_, ⟨t, ⟨pos, h⟩, rfl⟩, k, m', rfl⟩)
    exact (norm_le_insert' _ (φ p)).trans (two_mul ε ▸ add_le_add (small p a) (by simpa using l p _ b))
  obtain ⟨a, round, -⟩ := high t h 0
  set g := diagonalGL (realIdele F (-t)) 1 * k
  have (x : Adele F) : ‖φ (upperRightHom x * g) - φ g‖ ≤ ε := by
    refine le_of_eq_of_le ?_ (l g _ (round (realIdele F t * x) k m'))
    rw [← e.left (upperRightHom (a (realIdele F t * x))) (g * _), map_upper]
    simp only [g, ← mul_assoc, mul_inv_cancel_right]
    rw [mul_assoc _ _ (upperRightHom _), diagonalGL_mul_upper, ← mul_assoc, ← AddChar.map_add_eq_mul]
    exact congrArg (fun x => ‖φ (upperRightHom x * diagonalGL (realIdele F (-t)) 1 * k) - φ g‖) (by simp [site, realIdele_neg, mul_sub])
  have b := norm_integral_le_of_norm_le_const (μ := volume.restrict (domain F)) (.of_forall this)
  rw [integral_sub (Tate.integrableOn_domain (φ.continuous.comp' (continuous_upperRightHom.mul_const g))) (integrable_const _),
    show ∫ x in domain F, φ (upperRightHom x * g) = 0 from e.cuspidal g, integral_const, probReal_univ] at b
  simp at b; linarith [norm_nonneg (φ g)]

theorem isCompactOperator {T : Fn F →L[ℂ] Fn F} (s : Steady T) (n : 𝔫 ≠ ⊥) (e : ∀ φ, IsCusp 𝔫 φ → IsCusp 𝔫 (T φ)) :
    IsCompactOperator (T ∘L (cusps 𝔫).subtypeL) := by
  refine Spectral.isCompactOperator_of_finset _ fun ε pos => ?_
  have : Continuous fun h : GA F => map arch h := .units_map _ (continuous_id.matrix_map continuous_arch)
  refine (exists_net (𝔫 := 𝔫) ((level_mem_nhds n).and ((this.tendsto' 1 1 (map_one _)).eventually (s _ (half_pos pos))))).imp fun t net φ l small =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 (net (e φ φ.2) (fun g h m => ?_) small)
  change ‖T φ _ - _‖ ≤ _
  rw [← mul_inv_cancel_left (archGL (map arch h)) h, ← mul_assoc, (e φ φ.2).right _ (mem_congruence.2 (by simpa using m.1))]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ g).trans ((m.2 φ).trans (by grw [Submodule.norm_coe, l]; simp))

structure Keeps (𝔫 : Ideal (𝓞 F)) (T : Fn F →L[ℂ] Fn F) : Prop where
  cusp (φ : Fn F) : IsCusp 𝔫 φ → IsCusp 𝔫 (T φ)
  finite (v : Place F) (k : GAt v) (φ : Fn F) : T (rightBy (localGL v k) φ) = rightBy (localGL v k) (T φ)

theorem Keeps.comp {S T} (s : Keeps 𝔫 S) (t : Keeps 𝔫 T) : Keeps 𝔫 (S ∘L T) := ⟨fun _ e => s.1 _ (t.1 _ e), by simp [s.2, t.2]⟩

theorem IsCusp.isAutomorphic (e : IsCusp 𝔫 φ) : IsAutomorphic 1 φ := ⟨φ.continuous, ⟨_, φ.norm_coe_le_norm⟩, e.left, by simp [e.central]⟩

section Smear
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (h : C(X, (Mat F)ˣ)) (k : C(X, ℂ))

theorem keeps_smear : Keeps 𝔫 (smear μ h k) := by
  refine ⟨fun φ e => ⟨by simp [smear_apply, mul_assoc, e.left], by simp [smear_apply, mul_assoc, e.central], fun g => ?_, fun g a m => ?_⟩, fun v a φ => ?_⟩
  · have := e.cuspidal
    simp only [constTerm, smear_apply, mul_assoc] at this ⊢
    rw [swap_compact μ k _ (fun y x => φ (upperRightHom y * (g * archGL (h x))))
      (φ.continuous.comp' (continuous_upperRightHom.fst'.mul ((continuous_archGL.comp h.2).snd'.const_mul g))) fun _ _ => φ.norm_coe_le_norm _]
    simp only [this, mul_zero, integral_zero]
  · have (y : (Mat F)ˣ) : φ (g * a * archGL y) = φ (g * archGL y) := by rw [mul_assoc, ← archGL_comm (mem_congruence.1 m).1, ← mul_assoc, e.right _ m]
    simp only [smear_apply, this]
  · ext1 g; simp only [smear_apply, rightBy_apply, mul_assoc, localGL_comm (ev_archGL _)]

theorem IsCusp.adjoint (e : IsCusp 𝔫 φ) (e' : IsCusp 𝔫 φ') : petersson (smear μ h k φ) φ' = petersson φ (smear μ h⁻¹ (star k) φ') := by
  rw [← conj_petersson _ φ, petersson_smear, petersson_smear, ← integral_conj]
  refine congrArg _ (funext fun x => ?_)
  rw [map_mul, conj_petersson, ← e.isAutomorphic.petersson_mul (e'.isAutomorphic.mul _) (archGL (h x))]; simp

end Smear

theorem IsCusp.exists_smoothing (e : IsCusp 𝔫 φ) {g} (n : φ g ≠ 0) : ∃ S, Keeps 𝔫 S ∧ Steady S ∧ petersson (S φ) φ ≠ 0 ∧
    ∀ φ φ', IsCusp 𝔫 φ → IsCusp 𝔫 φ' → petersson φ (S φ') = petersson (S φ) φ' := by
  obtain ⟨K, (_ : CompactSpace K), _, (_ : BorelSpace K), μ, _, (κ : Mat F → C(K, ℂ)), s, ne, move⟩ :=
    Spectral.exists_kernel (A := Mat F) (φ.continuous.comp' ((continuous_archGL.comp' continuous_inv).const_mul g)) (by simpa)
  let h : C(K, (Mat F)ˣ) := ⟨_, continuous_subtype_val⟩
  obtain ⟨T, c, ne, adj⟩ : ∃ T, Keeps 𝔫 T ∧ T φ g ≠ 0 ∧
      ∀ {φ φ'}, IsCusp 𝔫 φ → IsCusp 𝔫 φ' → petersson (smear μ h (κ 1) φ) φ' = petersson φ (T φ') :=
    ⟨_, keeps_smear μ h⁻¹ (star (κ 1)), (smear_apply ..).trans_ne ne, IsCusp.adjoint μ h (κ 1)⟩
  refine ⟨_, (keeps_smear μ h (κ 1)).comp c, (steady_of_contDiffAt (S := fun A => smear μ h (κ A) ∘L T) ?_ (move.mono fun y e φ => ?_)).1,
    fun z => ne (congrFun ((c.cusp _ e).isAutomorphic.eq_zero ((adj (c.cusp _ e) e).symm.trans z)) g), fun φ φ' e e' => ?_⟩
  · exact ((contDiff_comp_const (B := Fn F) (C := C(K, ℂ)) (smear μ h) T).restrict_scalars ℝ).comp_contDiffAt 1 s
  · ext1 g
    simpa only [rightBy_apply, ContinuousLinearMap.comp_apply, smear_apply, map_mul, mul_assoc] using! (e fun x => T φ (g * archGL x)).symm
  · simp only [ContinuousLinearMap.comp_apply]
    rw [← conj_petersson, adj (c.cusp _ e') e, adj (c.cusp _ e) e', conj_petersson]

open Module.End in
theorem IsCusp.exists_admissible (e : IsCusp 𝔫 φ) (n : 𝔫 ≠ ⊥) {g} (ne : φ g ≠ 0) : ∃ M : Submodule ℂ (Fn F), M ⊓ cusps 𝔫 ≠ ⊥ ∧
    FiniteDimensional ℂ ↥(M ⊓ cusps 𝔫) ∧ ∀ v k, ∀ φ ∈ M, rightBy (localGL v k) φ ∈ M := by
  obtain ⟨S, c, steady, ne, symm⟩ := e.exists_smoothing ne
  have compact := isCompactOperator steady n c.cusp
  have : CompleteSpace (cusps 𝔫) := isClosed_cusps.completeSpace_coe
  obtain ⟨μ, n, v⟩ := Spectral.exists_eigenvalue (B := cusps 𝔫) (S := S.restrict c.cusp)
    (compact.codRestrict (fun φ => c.cusp φ.1 φ.2) isClosed_cusps) (BoundedContinuousFunction.toLp 2 (glLaw F) ℂ ∘L (cusps 𝔫).subtypeL)
    (fun x y => (BoundedContinuousFunction.inner_toLp ..).trans ((symm y x y.2 x.2).trans (BoundedContinuousFunction.inner_toLp ..).symm))
    (x := ⟨_, e⟩) ((BoundedContinuousFunction.inner_toLp ..).trans_ne ne)
  obtain ⟨φ, v⟩ := v.exists_hasEigenvector
  obtain ⟨M, mem⟩ : ∃ M : Submodule ℂ (Fn F), ∀ φ, φ ∈ M ↔ μ⁻¹ • S φ = φ := ⟨eigenspace S.1 μ, fun _ => mem_eigenspace_iff.trans (inv_smul_eq_iff₀ n).symm⟩
  refine ⟨M, (Submodule.ne_bot_iff _).2 ⟨φ, ⟨(mem _).2 ((inv_smul_eq_iff₀ n).2 (congrArg Subtype.val v.apply_eq_smul)), φ.2⟩, by simpa using v.2⟩,
    .of_isCompactOperator_id ?_, fun v k φ m => by rw [mem, c.finite, ← map_smul, (mem φ).1 m]⟩
  have : IsCompactOperator (Subtype.val : ↥(M ⊓ cusps 𝔫) → _) := by
    convert (compact.comp_clm ((M ⊓ cusps 𝔫).subtypeL.codRestrict _ (·.2.2))).smul μ⁻¹ using 1
    exact funext fun φ => ((mem _).1 φ.2.1).symm
  exact this.codRestrict (V := M ⊓ cusps 𝔫) (·.2) (.inter ((Set.ext mem : (M : Set (Fn F)) = {φ | _}) ▸ isClosed_eq (by fun_prop) continuous_id) isClosed_cusps)

end Automorphic.Existence
