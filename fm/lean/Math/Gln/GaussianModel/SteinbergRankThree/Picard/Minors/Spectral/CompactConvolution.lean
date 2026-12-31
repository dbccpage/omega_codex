import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.SymmetricWeights
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Spectral

open Filter Topology Function MeasureTheory BoundedContinuousFunction Wild
open scoped InnerProductSpace MatrixGroups Pointwise

variable [Datum] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : G → ℝ} (L : OpenSubgroup SL(3, ℚ_[ℓ]))

def conv (ψ : G → ℝ) (f : G → E) (g : G) : E := ∫ v, ψ v • f (g * v)

theorem continuous_conv (h : IsEven ψ) {f : G → E} (c : Continuous f) {C} (b : ∀ g, ‖f g‖ ≤ C) : Continuous (conv ψ f) :=
  Metric.continuous_iff'.2 fun g _ p => (h.eventually_near g C p).mono fun _ k => k f c.stronglyMeasurable b

theorem norm_conv (h : IsEven ψ) {f : G → E} {C} (b : ∀ g, ‖f g‖ ≤ C) (g) : ‖conv ψ f g‖ ≤ (∫ v, ‖ψ v‖) * C :=
  (norm_integral_le_of_norm_le (h.integrable.norm.mul_const C) (.of_forall fun _ => by grw [norm_smul, b])).trans_eq (integral_mul_const ..)

theorem integral_conv {K : Type} [RCLike K] (h : IsEven ψ) {μ : Measure G} [SFinite μ] {f k : G → K} (c : Continuous f) (d : Continuous k) {C}
    (b : ∀ g, ‖f g‖ ≤ C) (i : Integrable k μ) : ∫ g, conv ψ f g * k g ∂μ = ∫ v, ψ v • ∫ g, f (g * v) * k g ∂μ := by
  simp only [conv, ← integral_mul_const, ← integral_smul, smul_mul_assoc]
  refine integral_integral_swap (((i.norm.mul_prod h.integrable.norm).const_mul C).mono' ?_ (.of_forall fun x => ?_))
  · have := h.measurable; exact Measurable.aestronglyMeasurable (by fun_prop)
  · grw [uncurry, norm_smul, norm_mul, b]; exact le_of_eq (by ring)

def lattice : Subgroup G := (L.1.comap Γ.toSL).map Γ.toG

def forms : Submodule ℂ (G →ᵇ ℂ) where
  carrier := {F | ∀ (γ : lattice L) g, F (γ * g) = F g}
  zero_mem' _ _ := rfl
  add_mem' a b γ g := congr($(a γ g) + $(b γ g))
  smul_mem' c _ a γ g := congr(c • $(a γ g))

theorem isClosed_forms : IsClosed (forms L : Set (G →ᵇ ℂ)) := by
  show IsClosed {F : G →ᵇ ℂ | ∀ (γ : lattice L) g, F (γ * g) = F g}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

instance : CompleteSpace (forms L) := (isClosed_forms L).completeSpace_coe

theorem cocompact : ∃ C, IsCompact C ∧ ∀ g : G, ∃ γ : lattice L, γ * g ∈ C :=
  (Γ.exists_compact_G L.mem_nhds_one).imp fun _ => .imp_right fun k g => (k g 1).elim fun γ m => ⟨⟨_, γ, by simpa using m.2, rfl⟩, m.1⟩

theorem exists_operator (h : IsEven ψ) : ∃ T : forms L →L[ℂ] forms L, IsCompactOperator T ∧ (∀ F, ‖T F‖ ≤ (∫ v, ‖ψ v‖) * ‖F‖) ∧ ∀ F g, (T F).1 g = conv ψ F.1 g := by
  have i (F : G →ᵇ ℂ) (g) : Integrable fun v => ψ v • F (g * v) :=
    h.integrable.smul_bdd (f := fun v => F (g * v)) ‖F‖ (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => F.norm_coe_le_norm _)
  let S : forms L →ₗ[ℂ] forms L :=
    { toFun F := ⟨ofNormedAddCommGroup _ (continuous_conv h F.1.continuous F.1.norm_coe_le_norm) _ (norm_conv h F.1.norm_coe_le_norm),
        fun γ g => by simp only [coe_ofNormedAddCommGroup, conv, mul_assoc, F.2 γ]⟩
      map_add' F F' := by ext g; exact .trans (by simp only [← smul_add]; rfl) (integral_add (i F g) (i F' g))
      map_smul' c F := by ext g; exact .trans (by simp only [smul_comm c]; rfl) (integral_smul c fun v => ψ v • F.1 (g * v)) }
  have l (F) : ‖S F‖ ≤ (∫ v, ‖ψ v‖) * ‖F‖ := (norm_le (by positivity)).2 (norm_conv h F.1.norm_coe_le_norm)
  refine ⟨S.mkContinuous _ l, ?_, l, fun _ _ => rfl⟩
  refine (_root_.Automorphic.Vectors.Spectral.isCompactOperator_of_finset ((forms L).subtypeL ∘L S.mkContinuous _ l) fun ε p => ?_).codRestrict
    (V := forms L) (fun F => (S F).2) (isClosed_forms L)
  obtain ⟨C, c, k⟩ := cocompact L
  obtain ⟨t, -, cover⟩ := c.elim_nhds_subcover _ fun g _ => h.eventually_near (E := ℂ) g 2 p
  refine ⟨t, fun F l small => (norm_le (by positivity)).2 fun g => ?_⟩
  obtain ⟨γ, m⟩ := k g
  obtain ⟨z, m, near⟩ := Set.mem_iUnion₂.1 (cover m)
  refine (congrArg _ ((S F).2 γ g)).ge.trans ((norm_le_norm_add_const_of_dist_le
    (near F.1 F.1.continuous.stronglyMeasurable fun _ => (F.1.norm_coe_le_norm _).trans l).le).trans ?_)
  exact two_mul ε ▸ add_le_add_left (small z m) ε

variable {L} (c : IsCompact (L : Set SL(3, ℚ_[ℓ])))
include c

theorem exists_mean : ∃ (μ : Measure G) (_ : IsFiniteMeasure μ), ∀ F ∈ forms L, (∀ a, ∫ g, F (g * a) ∂μ = ∫ g, F g ∂μ) ∧ (F =ᵐ[μ] 0 → F = 0) := by
  have : Countable (lattice L) := ((Set.to_countable _).image Γ.toG).to_subtype
  obtain ⟨C, d, k⟩ := cocompact L
  obtain ⟨s, l, m, u⟩ := Haar.exists_domain (lattice L).subtype Subtype.val_injective (fun C d =>
    (((Γ.finite d c).image Γ.toG).preimage Subtype.val_injective.injOn).subset (by rintro ⟨_, γ, p, rfl⟩ q; exact ⟨γ, ⟨q, p⟩, rfl⟩)) d k
  have dom : IsFundamentalDomain (lattice L) s := .mk' m.nullMeasurableSet u
  refine ⟨volume.restrict s, isFiniteMeasure_restrict.2 (measure_ne_top_of_subset l d.measure_ne_top), fun F h => ⟨fun a => ?_, fun z => ?_⟩⟩
  · rw [dom.setIntegral_eq (t := (· * a) ⁻¹' s) (.mk' (measurable_mul_const a m).nullMeasurableSet fun g => by
      simpa only [Set.mem_preimage, smul_mul_assoc] using! u (g * a)) fun γ g => (congrArg F (mul_assoc ..)).trans (h γ _),
      (measurePreserving_mul_right volume a).setIntegral_preimage_emb (measurableEmbedding_mulRight a)]
  · refine DFunLike.ext' ((F.continuous.ae_eq_iff_eq volume continuous_zero).1 (dom.measure_zero_of_invariant _ (fun γ => ?_) ((Measure.restrict_apply' m).symm.trans z)))
    ext g
    exact Set.mem_smul_set_iff_inv_smul_mem.trans (iff_of_eq congr($(h γ⁻¹ g) ≠ 0))

theorem exists_inner (h : IsEven ψ) : ∃ (μ : Measure G) (j : forms L →L[ℂ] Lp ℂ 2 μ), Injective j ∧
    ∀ T : forms L → forms L, (∀ F g, (T F).1 g = conv ψ F.1 g) → ∀ F F', ⟪j (T F), j F'⟫_ℂ = ⟪j F, j (T F')⟫_ℂ := by
  obtain ⟨μ, _, k⟩ := exists_mean c
  refine ⟨μ, toLp 2 μ ℂ ∘L (forms L).subtypeL, (injective_iff_map_eq_zero _).2 fun F z =>
    Subtype.ext ((k _ F.2).2 ((coeFn_toLp 2 μ ℂ F.1).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 z))), fun T e F F' => ?_⟩
  have swap (F F' : G →ᵇ ℂ) := integral_conv h F.continuous F'.continuous F.norm_coe_le_norm (F'.integrable μ)
  refine (inner_toLp μ _ _).trans (.trans ?_ (inner_toLp μ _ _).symm)
  calc _ = ∫ g, conv ψ (star F.1 : G →ᵇ ℂ) g * F'.1 g ∂μ := by simp [e, conv, ← integral_conj, mul_comm]
    _ = ∫ g, conv ψ F'.1 g * (star F.1 : G →ᵇ ℂ) g ∂μ := by
      rw [swap, swap, ← integral_inv_eq_self]
      congr! 2 with v
      rw [h.symm]
      exact congrArg _ (by simpa [mul_comm] using ((k ((star F.1).compContinuous (.mulRight v⁻¹) * F'.1) fun γ g => by simp [mul_assoc, F.2 γ, F'.2 γ]).1 v).symm)
    _ = _ := by simp [e]

end SteinbergRankThree.Picard.Minors.Spectral
