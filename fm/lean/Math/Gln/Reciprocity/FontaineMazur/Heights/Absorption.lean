import Gln.Reciprocity.FontaineMazur.Heights.Basic

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

open CenteredFamily EuclideanCone.Ultralimit

theorem represents_condProj {I : Type*} {𝒰 : Ultrafilter I} {Y : I → Type*} [∀ i, CatZeroCone (Y i)]
    [∀ i, MulAction LocalPerm (Y i)] [∀ i, IsIsometricSMul LocalPerm (Y i)] [∀ i, SMulCommClass LocalPerm ℝ≥0 (Y i)]
    {α β : Type} {Z : SampleSpace → α} {R : SampleSpace → β} {x : ∀ i, Y i} {ξ : Ultralimit 𝒰 Y}
    (hx : Represents x ξ) (h : Independent R Z) (dep : ∀ i, DependsOnVar (x i) (pair Z R)) :
    Represents (fun i => condProj Z (x i)) (condProj Z ξ) := by
  obtain ⟨η, hη⟩ : ∃ η : Ultralimit 𝒰 Y, Represents (fun i => condProj Z (x i)) η :=
    ⟨_, hx.map (fun _ => lipschitzWith_condProj Z) fun _ => (DependsOnVar.zero Z).condProj_eq_self⟩
  have fixed : DependsOnVar η Z := fun g hg => (hη.group_smul g).unique hη fun i => dependsOnVar_condProj Z _ g hg
  have h1 : ‖η‖ ^ 2 ≤ ⟪condProj Z ξ, η⟫ :=
    (tendsto_nhds_unique (hη.tendsto_norm.pow 2) ((hx.tendsto_inner hη).congr fun i => inner_condProj_self ..)).trans_le
      (fixed.inner_le_inner_condProj ξ)
  let K := {w : Ultralimit 𝒰 Y | ∃ (γ : Type) (V : SampleSpace → γ) (u : ∀ i, Y i),
    IsLocal V ∧ Represents u w ∧ ∀ i, DependsOnVar (u i) V}
  have mem : condProj Z ξ ∈ closure K := by
    refine condProj_mem (fun v hv w hw a b _ => ?_) isClosed_closure (fun g _ w hw => ?_)
      (subset_closure ⟨_, _, x, h.right.prodMk h.left, hx, dep⟩)
    · refine map_mem_closure₂ (f := fun v w : Ultralimit 𝒰 Y => a • v ∔ b • w)
        ((continuous_fst.const_smul a).coneAdd (continuous_snd.const_smul b)) hv hw ?_
      rintro v ⟨_, V, u, hV, hu, d⟩ w ⟨_, V', u', hV', hu', d'⟩
      exact ⟨_, _, _, hV.prodMk hV', (hu.smul a).coneAdd (hu'.smul b), fun i =>
        (((d i).pair_left V').nnreal_smul a).coneAdd (((d' i).pair_right V).nnreal_smul b)⟩
    · refine map_mem_closure (isometry_smul _ g).continuous hw ?_
      rintro v ⟨_, V, u, hV, hu, d⟩
      exact ⟨_, _, _, hV.smul g, hu.group_smul g, fun i => (d i).smul g⟩
  have h2 : ∀ w ∈ K, ‖condProj Z ξ‖ ^ 2 ≤ ⟪η, w⟫ + ‖ξ‖ * dist (condProj Z ξ) w := by
    rintro w ⟨_, V, u, hV, hu, d⟩
    obtain ⟨g, hg, far⟩ := h.exists_fixing_smul_left hV
    have le : ⟪g • ξ, w⟫ ≤ ⟪η, w⟫ :=
      le_of_tendsto_of_tendsto' ((hx.group_smul g).tendsto_inner hu) (hη.tendsto_inner hu) fun i => by
        have := (dep i).smul g
        rw [LocalPerm.smul_pair, hg] at this
        simpa only [condProj_smul hg] using
          this.inner_le_of_independent far (factorsThrough_pair_left Z V) ((d i).pair_right Z)
    have eq := inner_condProj_self Z (g • ξ)
    have near := inner_sub_inner_le (g • ξ) (condProj Z ξ) w
    rw [condProj_smul hg] at eq
    rw [norm_group_smul] at near
    linarith
  have h3 := le_on_closure h2 continuousOn_const
    ((continuous_const.coneInner continuous_id).add (by fun_prop)).continuousOn mem
  rw [dist_self, EuclideanCone.inner_comm] at h3
  rwa [show condProj Z ξ = η from eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith)]

variable {α β : κ → DigitProfile} {φ ψ : Δ → κ → ℤ} {y z : CenteredFamily X Δ}

def AbsorbsOn (α : κ → DigitProfile) (φ : Δ → κ → ℤ) (D : SampleSpace → Δ) (w : X) : Prop :=
  ∃ z : ∀ k : Stage F, CenteredFamily (X.fibre k.2).M.Filtration Δ, Represents (z · D) (X.reduce w) ∧
    ∀ k, LeAlong (residuesAt k fun d i => (φ d i : 𝓞 F)) (X.digitFiltrationModP k α) (z k)

theorem AbsorbsOn.map {f : Γ → Δ} {E} {w : X} (h : AbsorbsOn α (φ ∘ f) E w) (hE : Uniform E) (hf : IsBalanced f) :
    AbsorbsOn α φ (f ∘ E) (condProj (f ∘ E) w) := by
  obtain ⟨z, hz, le⟩ := h
  refine ⟨fun k => (z k).map f hf, ?_, fun k => LeAlong.map_right (le k)⟩
  simp only [CenteredFamily.map_apply _ _ _ hE, map_condProj X.isConeEmbedding_reduce reduce_smul]
  obtain ⟨_, r, both⟩ := hf
  have joint : Uniform (pair (f ∘ E) (r ∘ E)) := hE.comp (.of_bijective both)
  exact represents_condProj hz joint.independent.symm fun k => ((z k).dependsOnVar hE).mono fun _ _ h => both.1 h

theorem absorbs_iff {D} (hD : Uniform D) : Absorbs α φ y ↔ AbsorbsOn α φ D (y D) := by
  have same {I : Finset Site} (p : Pattern I) : pattern I (ofPattern I p) = p := by
    obtain ⟨o, rfl⟩ := (uniform_pattern I).surjective p
    exact congrFun (comp_ofPattern_comp_pattern (dependsOn_pattern I)) o
  constructor
  · intro h
    obtain ⟨I, ⟨z, hz, le⟩, π, hπ, rfl⟩ := ((h D hD).and hD.eventually_exists_eq_comp_pattern).exists
    rw [← (y.dependsOnVar hD).condProj_eq_self]
    exact AbsorbsOn.map ⟨z, hz, fun k => (le k).congr fun p => by simp only [residuesAt, Function.comp_apply, same]⟩
      (uniform_pattern I) hπ
  · rintro ⟨z, hz, le⟩ D' hD'
    obtain ⟨g, hg⟩ := hD.exists_smul_eq hD'
    filter_upwards [hD'.eventually_exists_eq_comp_pattern] with I ⟨π, hπ, eq⟩
    refine ⟨fun k => (z k).comap π hπ, ?_, fun k => ((le k).comap_right hπ).congr fun p => by
      simp only [residuesAt, Function.comp_apply, same, eq]⟩
    simpa only [← reduce_smul, smul_apply_eq_apply_smul _ _ hD, hg, comap_apply _ _ _ (uniform_pattern I), ← eq]
      using hz.group_smul g

theorem Full.absorbs (h : Full X α φ) : Absorbs α φ (zeta X α φ) := fun D hD => by
  classical exact zeta_apply (X := X) α φ hD ▸ (h D hD).absorbsTranslation

theorem absorbs_infoComp {Θ : Type} {π : Δ → Θ} {c : ℝ≥0} (le : α ≤ c • 1)
    (h : ∀ k, α k ≠ 0 → ∀ d d', π d = π d' → φ d k = φ d' k) : Absorbs α φ (c • infoComp X π) := fun D hD => by
  classical
  rw [nnreal_smul_apply, infoComp_apply _ hD]
  refine (X.absorbsTranslation_info (V := fun o k => if α k = 0 then 0 else (φ (D o) k : 𝓞 F)) (hD.isLocal.comp π)
    (fun o o' eq => funext fun k => ?_) le).congr (by simp +contextual)
  by_cases zero : α k = 0
  · simp [zero]
  · simp [h k zero _ _ eq]

theorem absorbs_one {c : ℝ≥0} (le : α ≤ c • 1) : Absorbs α φ (c • 1 : CenteredFamily X Δ) :=
  absorbs_infoComp le fun k _ _ _ eq => congrArg (φ · k) eq

theorem Absorbs.zero {β : ι → DigitProfile} {ψ : Δ → ι → ℤ} (h : Absorbs β ψ y)
    (zero : ∀ k, α k ≠ 0 → ∀ d, φ d k = 0) : Absorbs α φ y := fun D hD => by
  classical exact (h D hD).zero.congr fun k ne o => by simp [zero k ne]

theorem Absorbs.mono (h : Absorbs α φ y) (le : β ≤ α) : Absorbs β φ y := fun D hD => by
  classical simpa using (h D hD).smul_of_le le 1

theorem Absorbs.smul (h : Absorbs α φ y) (t : ℝ≥0) : Absorbs (t • α) φ (t • y) := fun D hD => by
  simpa only [nnreal_smul_apply, X.isConeEmbedding_reduce.map_smul] using (h D hD).smul t

theorem Absorbs.coneAdd (h : Absorbs α φ y) (h' : Absorbs β φ z) : Absorbs (α + β) φ (y ∔ z) := fun D hD => by
  rw [CenteredFamily.add_apply, X.isConeEmbedding_reduce.map_coneAdd]
  filter_upwards [h D hD, h' D hD] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  refine ⟨fun k => z k ∔ z' k, by simpa using hz.coneAdd hz', fun k => ?_⟩
  rw [digitFiltrationModP, SpectralMeasure.piFiltration_add]
  exact (le k).leAlong_coneAdd (le' k)

theorem Absorbs.coneAdd_right (h : Absorbs α φ y) {β : ι → DigitProfile} {ψ : Δ → ι → ℤ} (h' : Absorbs β ψ z) :
    Absorbs α φ (y ∔ z) := by simpa using h.coneAdd (β := 0) (h'.zero (by simp))

theorem Absorbs.coneAdd_left (h : Absorbs α φ y) {β : ι → DigitProfile} {ψ : Δ → ι → ℤ} (h' : Absorbs β ψ z) :
    Absorbs α φ (z ∔ y) := coneAdd_comm y z ▸ h.coneAdd_right h'

theorem Absorbs.add (h : Absorbs α φ y) (h' : Absorbs α ψ y) : Absorbs α (φ + ψ) y := by
  classical
  rw [absorbs_iff (uniform_uniformVariable Δ)] at *
  obtain ⟨z, hz, le⟩ := h
  obtain ⟨z', hz', le'⟩ := h'
  refine ⟨fun k => (X.digitFiltrationModP k α).joinAlong (z k) (residuesAt k fun d i => (ψ d i : 𝓞 F)),
    hz'.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (dist_self (X.reduce _) ▸ hz.tendsto_dist hz')),
    fun k => (LeAlong.add ((le k).prod_snd.coneAdd_right _).map_right leAlong_joinAlong_left).congr fun d => ?_⟩
  · rw [dist_apply, dist_apply, dist_comm]
    exact le_of_sq_le_sq (by simpa using (le' k).dist_joinAlong_sq_le (X.digitFiltrationModP k α) (z k)) dist_nonneg
  · ext i
    simp

theorem Absorbs.mulVec (h : Absorbs α φ y) {β : ι → DigitProfile} (T : Matrix ι κ ℤ)
    (graded : ∀ i k, T i k ≠ 0 → β i ≤ α k) : Absorbs β (fun d => T *ᵥ φ d) y := fun D hD => by
  classical
  refine ((h D hD).comp (d := β) (T.map (Int.cast : ℤ → 𝓞 F)).toLin' fun i k ne => graded i k ?_).congr fun i _ o => ?_
  · simpa using ne
  · simp [Matrix.mulVec, dotProduct]

theorem Absorbs.comap (h : Absorbs α φ y) {f : Γ → Δ} (hf : IsBalanced f) :
    Absorbs α (φ ∘ f) (y.comap f hf) := fun _ hD => comap_apply y f hf hD ▸ h _ (hD.comp hf)

theorem Absorbs.map {f : Γ → Δ} {x : CenteredFamily X Γ} (h : Absorbs α (φ ∘ f) x) (hf : IsBalanced f) :
    Absorbs α φ (x.map f hf) := by
  have hE := uniform_uniformVariable Γ
  rw [absorbs_iff (hE.comp hf), CenteredFamily.map_apply _ _ _ hE]
  exact ((absorbs_iff hE).1 h).map hE hf

theorem isClosed_absorbs : IsClosed {y : CenteredFamily X Δ | Absorbs α φ y} := by
  obtain ⟨D, hD⟩ : ∃ D : SampleSpace → Δ, Uniform D := ⟨_, uniform_uniformVariable _⟩
  have closed := isClosed_setOf_exists_represents (E := Unit) (X := fun k : Stage F => (X.fibre k.2).M.Filtration)
    (tendsto_atTop.2 (eventually_le_depth F))
    (S := fun k x _ => ∃ z, LeAlong (residuesAt k fun d i => (φ d i : 𝓞 F)) (X.digitFiltrationModP k α) z ∧ z D = x)
    fun k => ⟨_, (), _, leAlong_joinAlong_left (z := 0), rfl⟩
  convert closed.preimage (f := fun y : CenteredFamily X Δ => (X.reduce (y D), ()))
    ((X.isConeEmbedding_reduce.comp (isConeEmbedding_apply D)).isometry.continuous.prodMk continuous_const)
  ext y
  refine (absorbs_iff hD).trans ⟨fun ⟨z, hz, le⟩ => ⟨_, fun _ => (), hz, tendsto_const_nhds, fun k => ⟨_, le k, rfl⟩⟩, ?_⟩
  rintro ⟨x, _, hx, -, h⟩
  choose z le eq using h
  exact ⟨z, by simpa only [eq] using hx, le⟩

theorem Absorbs.profileInner_le (h : Absorbs α φ y) (hα : ∀ k, (α k).IsCompactlySupported)
    (full : Full X β φ) : profileInner β α ≤ ⟪zeta X β φ, y⟫ := by
  classical
  have hD := uniform_uniformVariable Δ
  have := (full _ hD).profileInner_le_inner (h _ hD) hα
  rwa [← (full _ hD).reduce_digitPoint, X.isConeEmbedding_reduce.map_inner, ← zeta_apply _ _ hD, inner_apply] at this

end FontaineMazurTheory.Heights
