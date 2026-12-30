import Gln.GaussianModel.QuaternionForms.Disc.Potential.Variables
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Theorems
import Gln.GaussianModel.QuaternionForms.Zeros.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {s s' : ℝ}

theorem Vars.hasConst [HasConst B] (V : Vars c d ι) : HasConst R :=
  NHom.Serves.hasConst (φ := V.alg) <| NHom.serves_of_subring fun _ h k => V.mem h fun i a => k _ <| .of_comp (ψ := c) <| by
    convert ((VField.serves F).moves a).map (V.var i).hom using 1; ext; simp

instance Vars.hasConst_ext [HasConst B] : HasConst (Vars.Ext c) := (Vars.tensor c).hasConst

theorem Vars.continuousOn_move (V : Vars c d ι) (S : Scaling F D) :
    ContinuousOn (fun q : (ι → D) × Pt R => q.2.comap (V.move S q.1)) (univ ×ˢ V.spaces univ) :=
  (S.continuousOn_comap V.var (V.move S) (by simp) <| top_unique fun a _ =>
    V.mem (fun _ => Subring.subset_closure (.inl (by simp))) (fun i a => Subring.subset_closure (.inr (mem_iUnion.2 ⟨i, a, rfl⟩))) a).mono
      fun _ h i => (h.2.2 i).ne'

theorem Vars.isCompact_space (V : Vars c d ι) (h : 0 < s) : IsCompact {p ∈ V.space y | ∀ i, .ofReal s ≤ (V.var i).depthAt p} := by
  convert ((isClosed_eq (Pt.continuous_comap V.alg) (continuous_const (y := y))).inter
    (isClosed_iInter fun i => isClosed_le (continuous_const (y := .ofReal s)) (V.var i).continuous_depthAt)).isCompact using 1
  ext p
  simpa [mem_space] using fun k _ i => (ENNReal.ofReal_pos.2 h).trans_le (k i)

theorem Vars.isAnchored (V : Vars c d ι) [y.IsAnchored] {p} (h : p ∈ V.space y) : p.IsAnchored := .of_comap (y := y) h.1

theorem Point.isAnchored (z : Point c) (h : z.depthAt y ≠ 0) (k : z.depthAt y ≠ ∞) : y.IsAnchored :=
  (z.anchored (ENNReal.toReal_pos h k)).isAnchored (ENNReal.ofReal_toReal k).symm

namespace SeriesSpace

variable (T : SeriesSpace F)

theorem isParam_of_within {a : 𝒪 F} (h : 0 < s) (w : Within s s' (a : F)) : IsParam T.act (Point.id F).depthAt (len (a : F)).toNNReal a := by
  have l := ENNReal.coe_toNNReal (w.len_le.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨g, f⟩ := exists_apart_copy a T.frame
  obtain ⟨M, m, k⟩ := T.exists_cofinal
  have w' : Within s s' ((g • a : 𝒪 F) : F) := w.smul g
  refine ⟨⟨g, (T.act_apart f.symm).symm, ?_, ?_, ?_⟩, fun x => ?_⟩
  · obtain ⟨n, b⟩ := exists_nat_ge ((s' + 1) * M)
    exact ⟨n, (k _ n f).2 (w'.mono h.le (by rwa [le_sub_iff_add_le, le_div_iff₀ m]))⟩
  · obtain ⟨n, b⟩ := exists_nat_ge (M / s)
    exact ⟨n, by simpa [← T.act.coe_toRingHom, -Act.coe_toRingHom] using (k ((g • a) ^ n) 1 (by apart)).1 (le_v_of_le (w'.pow n).le (by simpa [div_le_iff₀ h] using b))⟩
  · exact (T.rk_eq f ⟨_, w'.mono h.le le_rfl⟩).trans (by simp [l])
  · rw [l, mul_comm, ← Pt.len_hom]; exact x.hom.len_depth (.inr w.unit)

private theorem exists_divisor : ∃ (ξ : ℕ → 𝒪 F) (n : ℕ → ℝ≥0), Tendsto n atTop (𝓝 1) ∧ ∀ j, IsParam T.act (Point.id F).depthAt (n j) (ξ j) ∧
    ξ j ⫫ T.act ∧ ξ j ⫫ ξ (j + 1) ∧ T.act (ξ j) ∣ T.act (ξ (j + 1)) ∧ ∀ x : Pt (𝒪 F), Precedes (x (ξ j)) (x (ξ (j + 1))) := by
  obtain ⟨r, m, p, t⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  choose a w using fun j => Valued.Depth.exists_int F (p j).1.le (m (lt_add_one j))
  obtain ⟨g, h, k⟩ := exists_separate_copies a T.act
  replace w (j) : Within (r j) (r (j + 1)) ((g j • a j : 𝒪 F) : F) := (w j).smul _
  refine ⟨_, _, ?_, fun j => ⟨T.isParam_of_within (p j).1 (w j), k.apply j, h.pairwise (by simp),
    map_dvd _ (𝒪.coe_divides.1 ((w j).divides (w _).le)), fun x => Valued.Depth.separated x.hom (w j) (w _).le⟩⟩
  have t := ENNReal.ofReal_one ▸ ENNReal.tendsto_ofReal t
  exact (ENNReal.tendsto_toNNReal ENNReal.one_ne_top).comp
    (t.squeeze (t.comp (tendsto_add_atTop_nat 1)) (fun j => le_len (w j).le) fun j => (w j).len_le)

variable [HasConst B] [HasConst B'] [Fintype ι]

@[simps] def line : Line (Const F) (𝒪 F) where
  act := T.act
  depth := (Point.id F).depthAt
  exists_divisor := T.exists_divisor

theorem exists_variety (V : Vars c d ι) : ∃ Z : Variety B R ι, Z.alg = V.alg ∧ Z.IsPower T.line c fun i => (V.var i).hom := by
  refine Variety.exists_isPower T.line (VField.serves F) (fun a (h : a ⫫ T.act) => ?_) c V.alg _ (by simp) V.generate fun A _ β φ e => ?_
  · exact Act.agrees_of_apart (ρ := T.act.comp (𝒪.ofConst F).toAct) (τ := (Series.constHom Unit _).toAct) T.frame (fun _ => T.const)
      (by apart) (by apart)
  · exact ⟨V.lift (e := β.comp c) β fun i => ⟨φ i, e i⟩, NHom.ext (V.lift_alg _ _ _), fun i => NHom.ext (V.lift_var _ _ _ i)⟩

def variety (V : Vars c d ι) : Variety B R ι := (T.exists_variety V).choose

section
variable (V : Vars c d ι)

@[simp] theorem variety_alg : (T.variety V).alg = V.alg := (T.exists_variety V).choose_spec.1
theorem isPower : (T.variety V).IsPower T.line c fun i => (V.var i).hom := (T.exists_variety V).choose_spec.2

@[simp] theorem variety_depth (i) : (T.variety V).depth i = (V.var i).depthAt :=
  funext fun p => ((T.isPower V).depth_eq i p).trans (Point.depthAt_comap ..)

@[simp] theorem variety_spaces (K) : (T.variety V).spaces K = V.spaces K := by simp [Variety.spaces, Vars.spaces]
@[simp] theorem variety_space : (T.variety V).space y = V.space y := T.variety_spaces V _

end

variable (V : Vars c d Unit) {u : Pt R → ℝ≥0∞}

def gauss (y : Pt B) (s : ℝ) : Measure (Pt R) := (T.variety V).gauss y fun _ => s.toNNReal

instance regular_gauss : (T.gauss V y s).Regular := Variety.regular_gauss ..
instance finite_gauss : IsFiniteMeasure (T.gauss V y s) := Variety.finite_zeros

variable [y.IsAnchored]

theorem isProbabilityMeasure_gauss (h : 0 < s) : IsProbabilityMeasure (T.gauss V y s) := ⟨Variety.gauss_univ (by simpa)⟩

theorem ae_gauss (h : 0 < s) : ∀ᵐ p ∂T.gauss V y s, p.comap V.alg = y ∧ V.t p = .ofReal s := by
  unfold gauss
  filter_upwards [Variety.ae_mem_space, Variety.ae_depth_gauss (by simpa)] with p m e
  exact ⟨by simpa using m.1, by simpa using! e ()⟩

theorem lintegral_gauss_le (h : 0 < s) (k : 0 < s') (p : IsPot (V.space y) u) :
    ∫⁻ p, u p ∂T.gauss V y s ≤ .ofReal (max 1 (s / s')) * ∫⁻ p, u p ∂T.gauss V y s' :=
  (Variety.lintegral_gauss_le (s' := fun _ => s'.toNNReal) (by simpa) (by simpa) (by simpa)).trans_eq <| by
    rw [Fintype.prod_unique, ENNReal.ofReal, Real.toNNReal_monotone.map_max, Real.toNNReal_div h.le, Real.toNNReal_one, gauss]

theorem map_gauss (V' : Vars c' d' Unit) (β : B →ᵣ B') (φ : R →ᵣ R') (a : ∀ b, φ (V.alg b) = V'.alg (β b)) (k : ∀ b, φ (V.var () b) = V'.var () b)
    {y' : Pt B'} (e : y'.comap β = y) (h : 0 < s) : (T.gauss V' y' s).map (Pt.comap φ) = T.gauss V y s := by
  have i : Injective V'.alg := (injective_iff_map_eq_zero _).2 fun b e => by
    obtain ⟨g, f⟩ := exists_apart_copy b (T.variety V').act
    simpa [e, smul_eq_zero_iff_eq] using congrArg MvPowerSeries.constantCoeff ((T.variety V').act_alg f).symm
  obtain ⟨π, rfl, rfl, -⟩ := (T.isPower V).exists_hom (T.isPower V') β φ (.refl _) (fun b => i (by simpa [← a] using k (𝒪.ofConst F b)))
    (by simpa) fun _ => k
  exact π.map_zeros_of_surjective (fun _ => ⟨(), rfl⟩) e (fun _ => isProper_min (by simpa)) fun _ _ _ => by rw [π.depth_eq]

theorem gauss_scale (h : 0 < s) (k : 0 < s') : T.gauss V (y.scale s') (s' * s) = (T.gauss V y s).map (Pt.scale s') := by
  lift s' to ℝ≥0 using k.le
  unfold gauss Variety.gauss
  rw [← Variety.zeros_scale (n := 1) (fun _ => isProper_min (by simpa)) k]
  congr 1; ext _ p
  rw [mul_min, ← ENNReal.ofReal_coe_nnreal (p := s'), ← Variety.depth_scale _ _ k, Pt.scale_scale k (by simpa using k)]
  simp [Real.toNNReal_mul, mul_inv_cancel₀ k.ne']

end SeriesSpace
end QuaternionForms
