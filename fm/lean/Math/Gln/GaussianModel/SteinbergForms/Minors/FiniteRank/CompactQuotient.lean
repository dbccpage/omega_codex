import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.BallVolume
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.AutomorphicKernel
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InfinitePlaces
import Mathlib.Analysis.Matrix.Normed

noncomputable section
namespace SteinbergForms.Minors
open MeasureTheory Filter Topology Set Function
open scoped Pointwise Matrix.Norms.Operator MatrixGroups

variable [Datum]

def realRep : G →* (NumberField.InfinitePlace F → Mat ℂ) := ⟨⟨fun g w => (G.realPart g w).1, by ext1; simp⟩, fun _ _ => by ext1; simp⟩

def awayPart : G →* G := .mk' (fun g => (G.real (G.realPart g))⁻¹ * g) fun a b => by
  have := G.conj_real a (G.realPart b)⁻¹
  rw [mul_inv_eq_iff_eq_mul, map_inv] at this
  rw [mul_assoc _ a, ← mul_assoc a, this]; simp [mul_assoc]

theorem exists_small_gauge {U : Set G} (h : U ∈ 𝓝 1) {M} (ne : M ≠ 0) : ∃ w : Gauge G, (∀ g ∈ support w.weight, awayPart g ∈ NormOneGroup.level _ _ M) ∧
    Integrable w.bump ∧ 0 ≤ w.bump ∧ 0 < ∫ g, w.bump g ∧ support w.bump ⊆ U := by
  obtain ⟨V, v, mul⟩ := exists_nhds_one_split h
  obtain ⟨N, z, level⟩ := G.exists_level_subset v
  have emb : IsClosedEmbedding fun (g : ArchimedeanGroup) w => (g w).1 := .piMap fun _ => Matrix.SpecialLinearGroup.isClosedEmbedding_val
  obtain ⟨r, p, near⟩ := (emb.isInducing.basis_nhds (x := 1) Metric.nhds_basis_closedBall).mem_iff.1 (G.continuous_real.tendsto' 1 1 (map_one G.real) v)
  let O : OpenSubgroup G := ⟨(NormOneGroup.level _ _ N ⊓ NormOneGroup.level _ _ M).comap awayPart, Subgroup.isOpen_of_mem_nhds _ ((G.eventually_level z).and (G.eventually_level ne))⟩
  have cont : Continuous realRep := emb.continuous.comp G.continuous_realPart
  have c := continuous_length realRep cont
  have le {r g} (l : length realRep g ≤ r) : realRep g ∈ Metric.closedBall 1 (Real.exp r - 1) := mem_closedBall_iff_norm.2 <| by
    grw [← l, exp_length, add_sub_cancel_left]; exact le_sup_left
  have compact (r) : IsCompact (lengthBall realRep O r) :=
    (((emb.isCompact_preimage (isCompact_closedBall 1 (Real.exp r - 1))).image (G.continuous_real (B := D') (S := lams))).mul
      (G.isCompact_level (N := N))).of_isClosed_subset (O.isClosed.inter (isClosed_le c continuous_const))
        fun g m => ⟨_, ⟨G.realPart g, le m.2, rfl⟩, _, m.1.1, mul_inv_cancel_left ..⟩
  have q : 0 < Real.log (1 + r) := Real.log_pos (by simpa)
  obtain ⟨w, within, e⟩ := exists_gauge realRep O cont compact q
  have sub : support w.bump ⊆ lengthBall realRep O (Real.log (1 + r)) := by simp +contextual [e, lengthBall, subset_def, le_of_lt]
  have a : Continuous w.bump := e ▸ O.isClopen.continuous_indicator (by fun_prop)
  have b := HasCompactSupport.of_support_subset_isCompact (compact _) sub
  have pos : 0 ≤ w.bump := e ▸ indicator_nonneg fun _ _ => le_sup_right
  refine ⟨w, fun _ m => (within m).2, a.integrable_of_hasCompactSupport b, pos, a.integral_pos_of_hasCompactSupport_nonneg_nonzero b pos (x := 1) (by simpa [e] using q), fun g m => ?_⟩
  have k := le (sub m).2
  rw [Real.exp_log (by positivity), add_sub_cancel_left] at k
  exact mul_inv_cancel_left (G.real (G.realPart g)) g ▸ mul _ (@near (G.realPart g) k) _ (level (sub m).1.1)

def deepToG : deep.1.comap Γ.toSL →* G := Γ.toG.comp (Subgroup.subtype _)

instance : IsLattice deepToG where
  injective := (Injective.of_comp (f := G.toGc) Γ.toGc_injective).comp Subtype.val_injective
  finite c := ((Γ.finite c isCompact_deep).preimage Subtype.val_injective.injOn).subset fun γ h => ⟨h, γ.2⟩
  cocompact := (Γ.exists_compact_G deep.mem_nhds_one).imp fun _ => .imp_right fun h g => let ⟨γ, a, b⟩ := h g 1; ⟨⟨γ, by simpa using b⟩, a⟩

theorem Gauge.exists_space (w : Gauge G) (bump : Integrable w.bump) {ε : ℝ} (p : 0 < ε) : ∃ (f : G → ℝ) (V : Submodule ℝ (G → ℝ)),
    Integrable f ∧ support f ⊆ support w.weight ∧ ∫ g, |f g - w.bump g| ≤ ε ∧
    FiniteDimensional ℝ V ∧ ∀ φ : G → ℝ, Continuous φ → IsLattice.Periodic deepToG φ → (fun x => ∫ g, f g * φ (x * g)) ∈ V := by
  let _ := borel (G ⧸ deepToG.range)
  have : BorelSpace (G ⧸ deepToG.range) := ⟨rfl⟩
  let q (g : G) : G ⧸ deepToG.range := ↑g⁻¹
  have cont : Continuous q := QuotientGroup.continuous_mk.comp continuous_inv
  have per (γ g) : q (deepToG γ * g) = q g := QuotientGroup.eq.2 (by simp)
  have act (a g : G) : a • q g = q (g * a⁻¹) := by simp [q]
  obtain ⟨C, c, move⟩ := IsLattice.cocompact (d := deepToG)
  replace move (y) : y ∈ q '' C := QuotientGroup.induction_on y fun g => let ⟨γ, h⟩ := move g⁻¹; ⟨_, h, (per ..).trans (by simp [q])⟩
  have : CompactSpace (G ⧸ deepToG.range) := ⟨eq_univ_of_forall move ▸ c.image cont⟩
  let μ := (IsLattice.prob deepToG).map q
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply cont.measurable]⟩
  have : SMulInvariantMeasure G _ μ := ⟨fun a s m => by
    have e {s} (m : MeasurableSet s) : μ.real s = ∫ g, s.indicator 1 (q g) ∂IsLattice.prob deepToG :=
      (map_measureReal_apply cont.measurable m).trans (integral_indicator_one (cont.measurable m)).symm
    rw [← measureReal_eq_measureReal_iff, e m, e ((continuous_const_smul a).measurable m),
      ← IsLattice.Periodic.integral_mul_right (f := fun g => s.indicator (1 : G ⧸ deepToG.range → ℝ) (q g)) (fun γ g => by simp only [per]) a⁻¹]
    simp only [← act]; rfl⟩
  have : μ.IsOpenPosMeasure := ⟨fun _ o z => (measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero G isCompact_univ (by simp) o z).ne'⟩
  obtain ⟨f, k, int, within, near, rank⟩ := w.exists_near μ ⟨_, c.inv.mul c, fun x y => by
    obtain ⟨⟨a, s, rfl⟩, b, t, rfl⟩ := And.intro (move x) (move y)
    exact ⟨_, mul_mem_mul (inv_mem_inv.2 s) t, by simp [act]⟩⟩ p
  obtain ⟨S, sub, span, ind⟩ := exists_linearIndependent ℂ (range fun (φ : C(G ⧸ deepToG.range, ℂ)) y => ∫ g, f g * φ (g⁻¹ • y))
  have := FiniteDimensional.span_of_finite ℂ <| not_infinite.1 fun (i : S.Infinite) => by
    choose φ e using fun j : Fin k => sub (i.natEmbedding _ j).2
    exact rank φ (by convert ind.comp _ ((i.natEmbedding _).injective.comp (Fin.val_injective (n := k))) using 1; exact funext e)
  have : FiniteDimensional ℝ ((Submodule.span ℂ S).restrictScalars ℝ) := Module.Finite.iff_fg.2 (Module.Finite.iff_fg.1 this).restrictScalars
  refine ⟨_, ((Submodule.span ℂ S).restrictScalars ℝ).map (.pi fun g => Complex.reLm ∘ₗ .proj (q g)), int.re, (support_comp_subset (g := Complex.re) rfl f).trans within,
    le_trans ?_ near, inferInstance, fun φ c h => ?_⟩
  · exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (int.sub' bump.ofReal).norm (.of_forall fun g => by simpa using (f g - w.bump g).abs_re_le_norm)
  let ψ : C(G ⧸ deepToG.range, ℂ) := ⟨Quotient.lift (fun g => φ g⁻¹) fun a b r => by
    obtain ⟨γ, e⟩ := QuotientGroup.leftRel_apply.1 r; simpa [e] using h γ b⁻¹, .quotient_lift (by fun_prop) _⟩
  refine ⟨_, span.ge (Submodule.subset_span ⟨ψ, rfl⟩), funext fun x => (integral_re (int.mul_bdd (g := fun g => ψ (g⁻¹ • q x))
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => ψ.norm_coe_le_norm _))).symm.trans ?_⟩
  simp [act, show ∀ g, ψ (q g) = φ g⁻¹⁻¹ from fun _ => rfl]

end SteinbergForms.Minors
