import Gln.Reciprocity.FontaineMazur.Model.LocalPermutations
import Gln.Reciprocity.FontaineMazur.Registers.Pushforward
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws

noncomputable section

open Filter Topology Discrete Discrete.PartitionProfile ValuedModule RankModule MetricLattice

namespace FontaineMazurTheory.Model

theorem eventually_smul_ofCoeffs (f : ℕ ↪ ℕ) (ξ : Site →₀ ℝ) :
    ∀ᶠ k in relabelFilter f, k • ofCoeffs ξ = ofCoeffs (ξ.embDomain (relabelSite f)) := by
  refine eventually_smul_eq_of_relabel f fun t ω ω' => ?_
  simp only [ofCoeffs_iff]
  constructor
  · exact fun h => ⟨fun n hn => h (relabelSite f n) (by simpa using hn),
      fun ht n hn => h n (by rwa [Finsupp.embDomain_notin_range _ _ _ hn])⟩
  · rintro ⟨h, h'⟩ n hn
    by_cases mem : n ∈ Set.range (relabelSite f)
    · obtain ⟨m, rfl⟩ := mem
      exact h m (by simpa using hn)
    · exact h' (by rwa [Finsupp.embDomain_notin_range _ _ _ mem] at hn) n mem

theorem eventually_smul_frame (f : ℕ ↪ ℕ) (p : LocalPerm) (ξ : Site →₀ ℝ) :
    ∀ᶠ k in relabelFilter f,
      k • p • ofCoeffs ξ = pushPerm f p • ofCoeffs (ξ.embDomain (relabelSite f)) := by
  filter_upwards [eventually_smul_ofCoeffs f ξ, eventually_pushPerm_eq_conj f p] with k h h'
  simp [← h, h', mul_smul]

variable {K ι : Type} [Field K] [Fintype ι] (X : GaussianModel K) (f f' : ℕ ↪ ℕ)

theorem action_step (g : Symmetry) (x a) :
    (X.action g).app ((X.filtration x).step a) = (X.filtration (g • x)).step a := by
  rw [X.filtration_smul]; rfl

theorem smul_step (g : LocalPerm) (x a) : g • (X.filtration x).step a = (X.filtration (g • x)).step a :=
  action_step X (.ofLocalPerm g) x a

theorem smul_eq_app (g : LocalPerm) (S : X.M.Sub ι) : g • S = (X.action (.ofLocalPerm g)).app S := rfl

theorem step_mem (x a) : (X.filtration x).step a ∈ X.definableSubspaces Unit := by
  simpa [GaussianModel.step, GaussianModel.definableSubspaces] using mem_definableFrom X.step (x, -a)

variable {X} in
theorem smul_mem {S : X.M.Sub ι} (h : S ∈ X.definableSubspaces ι) (g : LocalPerm) :
    g • S ∈ X.definableSubspaces ι :=
  definableFrom_subset (U := X.step) ((X.action (.ofLocalPerm g)).isClosedUnderMatrices_preimage
    (isClosedUnderMatrices_definableFrom X.step)) (fun p => by
      rw [Set.mem_preimage, GaussianModel.step, action_step]; exact step_mem X _ _) h

variable {X} in
theorem exists_eventually_smul_eq {S : X.M.Sub ι} (h : S ∈ X.definableSubspaces ι) :
    ∃ T, ∀ᶠ k in relabelFilter f, k • S = T := by
  refine definableFrom_subset (U := X.step) (𝒲 := fun _ _ => {S | ∃ T, ∀ᶠ k in relabelFilter f, k • S = T})
    ⟨fun _ _ => ⟨⊥, .of_forall fun k => Reduction.app_bot _⟩, ?_, ?_⟩ (fun ⟨x, a⟩ => ?_) h
  · rintro _ _ _ _ A ⟨A', hA⟩ t B ⟨B', hB⟩
    exact ⟨A'.mapSup t B', by filter_upwards [hA, hB]; rintro k rfl rfl; exact Hom.app_mapSup ..⟩
  · rintro _ _ _ _ A ⟨A', hA⟩ t B ⟨B', hB⟩
    exact ⟨A'.infComap t B', by filter_upwards [hA, hB]; rintro k rfl rfl; exact Hom.app_infComap ..⟩
  · obtain ⟨_, p, -, ξ, -, rfl⟩ := x.eventually_exists_eq.exists
    exact ⟨_, (eventually_smul_frame f p ξ).mono fun k h => by rw [GaussianModel.step, smul_step, h]⟩

variable [gen : X.IsGenerated]

theorem exists_tendsto_smul (S : X.M.Sub ι) : ∃ T, Tendsto (· • S) (relabelFilter f) (𝓝 T) := by
  refine cauchy_map_iff_exists_tendsto.1 <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε pos => ?_⟩
  obtain ⟨A, mem, lt⟩ := (gen.dense ι).exists_dist_lt S (half_pos pos)
  obtain ⟨T, h⟩ := exists_eventually_smul_eq f mem
  refine ⟨Metric.ball T (ε / 2), h.mono fun k eq => by simpa [← eq] using lt, fun x hx y hy => ?_⟩
  linarith [dist_triangle_right x y T, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]

def rename : X.M.Hom X.M where
  app S := (exists_tendsto_smul X f S).choose
  app_infComap A t B := tendsto_nhds_unique (exists_tendsto_smul X f _).choose_spec <|
    (((continuous_infComap t).tendsto _).comp ((exists_tendsto_smul X f A).choose_spec.prodMk_nhds
      (exists_tendsto_smul X f B).choose_spec)).congr fun k => (Hom.app_infComap ..).symm
  val_sub {ι} _ A B := by
    have (S : X.M.Sub ι) : val (exists_tendsto_smul X f S).choose = val S :=
      tendsto_nhds_unique ((continuous_val.tendsto _).comp (exists_tendsto_smul X f S).choose_spec)
        (tendsto_const_nhds.congr fun k => (IsValuedAction.val_smul k S).symm)
    rw [this, this]

theorem tendsto_rename (S : X.M.Sub ι) : Tendsto (· • S) (relabelFilter f) (𝓝 ((rename X f).app S)) :=
  (exists_tendsto_smul X f S).choose_spec

attribute [irreducible] rename

variable {X f} in
theorem rename_eq {S T : X.M.Sub ι} (h : ∀ᶠ k in relabelFilter f, k • S = T) : (rename X f).app S = T :=
  tendsto_nhds_unique (tendsto_rename X f S) (tendsto_nhds_of_eventually_eq h)

variable {X} in
theorem eventually_rename_eq {S : X.M.Sub ι} (h : S ∈ X.definableSubspaces ι) :
    ∀ᶠ k in relabelFilter f, k • S = (rename X f).app S := by
  obtain ⟨T, h⟩ := exists_eventually_smul_eq f h
  rwa [rename_eq h]

theorem rename_step (p : LocalPerm) (ξ a) : (rename X f).app ((X.filtration (p • ofCoeffs ξ)).step a) =
    (X.filtration (pushPerm f p • ofCoeffs (ξ.embDomain (relabelSite f)))).step a :=
  rename_eq <| (eventually_smul_frame f p ξ).mono fun k h => by rw [smul_step, h]

theorem hom_ext {φ ψ : X.M.Hom X.M} (h : ∀ (p : LocalPerm) ξ a,
    φ.app ((X.filtration (p • ofCoeffs ξ)).step a) = ψ.app ((X.filtration (p • ofCoeffs ξ)).step a)) :
    φ = ψ := by
  refine Hom.ext fun ι _ => congrFun <| φ.continuous_app.ext_on (gen.dense ι) ψ.continuous_app fun S => ?_
  refine @definableFrom_subset _ _ _ ι _ _ X.step (fun _ _ => {S | φ.app S = ψ.app S})
    ⟨by simp, ?_, ?_⟩ (fun ⟨x, a⟩ => ?_) S
  · simp +contextual [Hom.app_mapSup]
  · simp +contextual [Hom.app_infComap]
  · obtain ⟨_, p, -, ξ, -, rfl⟩ := x.eventually_exists_eq.exists
    exact h ..

@[simp] theorem rename_refl : rename X (.refl ℕ) = 1 := hom_ext X fun p ξ a => by
  have : relabelSite (.refl ℕ) = .refl _ := rfl
  simp [rename_step, this]

theorem rename_trans : rename X (f.trans f') = rename X f' * rename X f := hom_ext X fun p ξ a => by
  have : relabelSite (f.trans f') = (relabelSite f).trans (relabelSite f') := rfl
  simp only [Hom.mul_app, rename_step, pushPerm_pushPerm, this, Finsupp.embDomain_trans_apply]

theorem rename_indexCopy (b : Fin 2) : rename X (indexCopy b) = X.action (.copy b) :=
  hom_ext X fun p ξ a => rename_eq <| (eventually_smul_eq_copy b (p • ofCoeffs ξ)).mono fun k h => by
    rw [smul_step, h, action_step]; rfl

theorem rename_smul (g : LocalPerm) (S : X.M.Sub ι) :
    (rename X f).app (g • S) = pushPerm f g • (rename X f).app S := by
  have : rename X f * X.action (.ofLocalPerm g) = X.action (.ofLocalPerm (pushPerm f g)) * rename X f :=
    hom_ext X fun p ξ a => by
      simp only [Hom.mul_app, ← smul_eq_app, smul_step, smul_smul, rename_step, map_mul]
  exact congrArg (·.app S) this

variable {f f'} in
theorem pushPerm_smul_rename (h : ∀ m n, f m ≠ f' n) (g : LocalPerm) (S : X.M.Sub ι) :
    pushPerm f g • (rename X f').app S = (rename X f').app S := by
  have : X.action (.ofLocalPerm (pushPerm f g)) * rename X f' = rename X f' := hom_ext X fun p ξ a => by
    obtain ⟨D, p, hp, ξ, hξ, eq⟩ := (p • ofCoeffs ξ).eventually_exists_eq.exists
    obtain ⟨J, hg⟩ := LocalPerm.exists_mem_localPermsOn g
    rw [← eq]
    simp only [Hom.mul_app, ← smul_eq_app, smul_step, rename_step]
    rw [Release.smul_profile_of_off (pushPerm_mem f' hp) (by simpa using hξ) ⟨_, ?_, pushPerm_mem f hg⟩]
    simp only [Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨m, -, rfl⟩ ⟨n, -, e⟩
    exact h _ _ (congrArg Prod.snd e)
  exact congrArg (·.app S) this

instance small_sub : Small.{0} (X.M.Sub ι) := by
  let eval (w : Σ m n, (Fin m → PartitionProfile × ℝ) × Matrix (Fin n) (Fin m) K × Matrix ι (Fin m) K) :=
    ((Sub.box fun j => X.step (w.2.2.1 j)).infKer w.2.2.2.1).map w.2.2.2.2
  have dense : DenseRange eval := (gen.dense ι).mono fun S h => by
    obtain ⟨w, rfl⟩ := PositivePrimitiveFormula.exists_eval_eq (R := K) (U := X.step) X.bot_mem_range_step h
    let u := (Fintype.equivFin w.Var).symm
    let v := (Fintype.equivFin w.Eqn).symm
    have move {κ μ : Type} (t : Matrix κ w.Var K) (e : μ → κ) (x : w.Var → X.M.Carrier) :
        (t.submatrix e u).onTuples _ (x ∘ u) = t.onTuples _ x ∘ e :=
      funext fun i => by simpa [Matrix.onTuples_apply] using u.sum_comp fun j => t (e i) j • x j
    refine ⟨⟨_, _, w.label ∘ u, w.eqn.submatrix v u, w.out.submatrix id u⟩, Sub.ext fun y => ?_⟩
    rw [PositivePrimitiveFormula.mem_eval, Sub.mem_map, u.injective.surjective_comp_right.exists]
    refine exists_congr fun x => ?_
    simp [move, and_assoc, u.surjective.forall, funext_iff, v.surjective.forall]
  refine small_of_injective (f := fun S w => dist S (eval w)) fun S T h => ?_
  simpa using congrFun (dense.equalizer (g := dist S) (h := dist T) (by fun_prop) (by fun_prop) h) T

end FontaineMazurTheory.Model
