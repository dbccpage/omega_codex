import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.Convolution
import Gln.GaussianModel.SteinbergForms.Minors.FiniteRank.FiniteRankApproximation

noncomputable section
namespace SteinbergForms.Definite.Tests
open MeasureTheory Filter Topology Set Function Minors
open scoped InnerProductSpace Pointwise

theorem exists_fixed {E H ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : ι → E →L[ℂ] H) (x y : E) {k} (rank : ∀ s : Fin k → ι, ¬LinearIndependent ℂ fun j => Φ (s j) y) :
    ∃ (z : E) (V : Submodule ℂ H), FiniteDimensional ℂ V ∧ ‖z - x‖ ≤ ‖y - x‖ ∧ (∀ i, Φ i z ∈ V) ∧
      ∀ A : E →ₗᵢ[ℂ] E, A x = x → (∀ i, ∃ j, ∀ z, Φ i (A z) = Φ j z) → A z = z := by
  obtain ⟨S, sub, span, ind⟩ := exists_linearIndependent ℂ (range (Φ · y))
  have := FiniteDimensional.span_of_finite ℂ <| not_infinite.1 fun (i : S.Infinite) => by
    choose φ e using fun j : Fin k => sub (i.natEmbedding _ j).2
    exact rank φ (by convert ind.comp _ ((i.natEmbedding _).injective.comp (Fin.val_injective (n := k))) using 1; exact funext e)
  let W := ⨅ i, (Submodule.span ℂ S).comap (Φ i).toLinearMap
  have mem {z} : z ∈ W ↔ ∀ i, Φ i z ∈ Submodule.span ℂ S := Submodule.mem_iInf _
  have : CompleteSpace W := IsClosed.completeSpace_coe (s := (W : Set E)) (hs := by
    rw [Submodule.coe_iInf]; exact isClosed_iInter fun i => (Submodule.span ℂ S).closed_of_finiteDimensional.preimage (Φ i).continuous)
  obtain ⟨z, m, o⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := W) x
  have key {u} (h : u ∈ W) : ‖u - x‖ ^ 2 = ‖u - z‖ ^ 2 + ‖z - x‖ ^ 2 := by
    simpa [o _ (sub_mem h m), norm_sub_rev x] using norm_sub_sq (𝕜 := ℂ) (u - z) (x - z)
  refine ⟨z, _, ‹_›, le_of_sq_le_sq (by simp [key (mem.2 fun i => span.ge (Submodule.subset_span ⟨i, rfl⟩))]) (norm_nonneg _), mem.1 m, fun A e h => ?_⟩
  have := key (u := A z) (mem.2 fun i => (h i).elim fun j e => e z ▸ mem.1 m j)
  rw [← A.norm_map (z - x), map_sub, e] at this
  simpa [sub_eq_zero] using this

variable {G : Type} [Group G] [TopologicalSpace G] [MeasureSpace G] (w : Gauge G)

structure IsSymmetry (α : G ≃ₜ* G) : Prop where
  preserving : MeasurePreserving α
  weight (g) : w.weight (α g) = w.weight g
  bump (g) : w.bump (α g) = w.bump g
  ball (j) : α ⁻¹' w.ball j = w.ball j

variable [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [(volume : Measure G).IsHaarMeasure]
  [(volume : Measure G).IsInvInvariant] [(volume : Measure G).IsMulRightInvariant] {ε : ℝ}

theorem exists_invariant {Y : Type} [MeasurableSpace Y] [MulAction G Y] (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure G Y μ]
    [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [ContinuousSMul G Y] [μ.IsOpenPosMeasure]
    (trans : ∃ C : Set G, IsCompact C ∧ ∀ x y : Y, ∃ g ∈ C, g • y = x) (p : 0 < ε) :
    ∃ (f : G → ℂ) (V : Submodule ℂ (Y → ℂ)), Integrable f ∧ f.support ⊆ w.weight.support ∧ ∫ g, ‖f g - w.bump g‖ ≤ ε ∧
      (∀ α, IsSymmetry w α → ∀ᵐ g, f (α g) = f g) ∧ V.FG ∧ ∀ F : C(Y, ℂ), (fun y => ∫ g, f g * F (g⁻¹ • y)) ∈ V := by
  choose K near smooth eq using w.exists_weighted
  obtain ⟨C, few⟩ := w.exists_weyl μ trans
  obtain ⟨δ, q, small⟩ := w.exists_close p
  obtain ⟨y, k, close, rank⟩ := exists_finite_rank (K := (1 - K ·)) (x := w.memLp_div.toLp _) (D := w.bound * ‖(w.memLp.ofReal (K := ℂ)).toLp _‖)
    (fun j => isPositive_mean (ν := w.uniform j)) (fun j => by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact near j)
    (fun j => by rw [sub_apply, one_apply_eq_self, norm_sub_rev, mul_right_comm]; exact smooth j) (fun _ => isPositive_mean) few q
  choose Φ val comm using fun v : {v : BoundedContinuousFunction G (Lp ℂ 2 μ) //
    ∀ j h g, ⟪h, meanWith (w.uniform j) μ 1 (v g)⟫_ℂ = ∫ b, ⟪h, v (b * g)⟫_ℂ ∂w.uniform j} => w.exists_intertwiner v.1
  obtain ⟨z, V, _, le, mem, fixed⟩ := exists_fixed Φ (w.memLp_div.toLp _) y fun s => rank _ fun i j => comm (s i) (eq j) ((s i).2 j)
  have int : Integrable fun g => z g * w.weight g := (Lp.memLp z).integrable_mul (w.memLp.ofReal (K := ℂ))
  have inj := ContinuousMap.toLp_injective μ (E := ℂ) (𝕜 := ℂ) (p := 2)
  have mean := w.inner_translates μ
  generalize ContinuousMap.toLp (E := ℂ) 2 μ ℂ = L at inj mean
  refine ⟨_, (V.comap L.toLinearMap).map (ContinuousMap.coeFnLinearMap ℂ), int, by simp +contextual [Set.subset_def], small z (le.trans close), fun α s => ?_,
    .map _ (Submodule.fg_of_fg_map_injective L.toLinearMap inj (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (V.map_comap_le _)))), fun F => ?_⟩
  · have emb := α.toHomeomorph.measurableEmbedding
    obtain ⟨A, coe⟩ : ∃ A : Lp ℂ 2 (volume : Measure G) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure G), ∀ f, ∀ᵐ g, A f g = f (α g) :=
      ⟨Lp.compMeasurePreservingₗᵢ ℂ _ s.preserving, fun f => Lp.coeFn_compMeasurePreserving f s.preserving⟩
    refine (coe z).mono fun g e => ?_
    rw [s.weight, ← e, fixed A (Lp.ext _) fun v => _]
    · filter_upwards [coe (w.memLp_div.toLp _), w.memLp_div.coeFn_toLp, s.preserving.quasiMeasurePreserving.ae w.memLp_div.coeFn_toLp] with g a b c
      rw [a, b, c, s.weight, s.bump]
    refine fun v => ⟨⟨v.1.compContinuous ⟨α.symm, map_continuous _⟩, fun j h g => (v.2 j h _).trans ?_⟩, fun f => ext_inner_left ℂ fun h => ?_⟩
    · have : MeasurePreserving α (w.uniform j) (w.uniform j) := .smul_measure (by simpa only [s.ball] using s.preserving.restrict_preimage (w.measurableSet j)) _
      exact .trans (by simp) (this.integral_comp emb _)
    · rw [val, val]
      exact .trans (integral_congr_ae ((coe f).mono fun g e => by simp [e, s.weight])) (s.preserving.integral_comp emb _)
  have k : Integrable fun g => (z g * w.weight g) • Gauge.translates F g := int.smul_bdd _ (Gauge.translates _).continuous.aestronglyMeasurable
    (.of_forall (Gauge.translates F).norm_coe_le_norm)
  refine ⟨_, show L _ ∈ V from ?_, funext (ContinuousMap.integral_apply k)⟩
  convert mem ⟨L.compLeftContinuousBounded G (Gauge.translates F), mean F⟩ using 1
  exact ext_inner_left ℂ fun h => .trans (by simpa [inner_smul_right] using ((innerSL ℂ h ∘L L).integral_comp_comm k).symm) (val ..).symm

theorem exists_finiteOn [T2Space G] {Λ : Type} [Group Λ] [Countable Λ] (d : Λ →* G) [IsLattice d] (bump : Integrable w.bump) (p : 0 < ε) :
    ∃ f : G → ℝ, Integrable f ∧ support f ⊆ support w.weight ∧ ∫ g, |f g - w.bump g| ≤ ε ∧ (∀ α, IsSymmetry w α → ∀ᵐ g, f (α g) = f g) ∧ FiniteOn d f := by
  let _ := borel (G ⧸ d.range)
  have : BorelSpace (G ⧸ d.range) := ⟨rfl⟩
  let q (g : G) : G ⧸ d.range := ↑g⁻¹
  have cont : Continuous q := QuotientGroup.continuous_mk.comp continuous_inv
  have per (γ g) : q (d γ * g) = q g := QuotientGroup.eq.2 (by simp)
  have act (a g : G) : a • q g = q (g * a⁻¹) := by simp [q]
  obtain ⟨C, c, move⟩ := IsLattice.cocompact (d := d)
  replace move (y) : y ∈ q '' C := QuotientGroup.induction_on y fun g => let ⟨γ, h⟩ := move g⁻¹; ⟨_, h, (per ..).trans (by simp [q])⟩
  have : CompactSpace (G ⧸ d.range) := ⟨eq_univ_of_forall move ▸ c.image cont⟩
  let μ := (IsLattice.prob d).map q
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply cont.measurable]⟩
  have : SMulInvariantMeasure G _ μ := ⟨fun a s m => by
    have e {s} (m : MeasurableSet s) : μ.real s = ∫ g, s.indicator 1 (q g) ∂IsLattice.prob d :=
      (map_measureReal_apply cont.measurable m).trans (integral_indicator_one (cont.measurable m)).symm
    rw [← measureReal_eq_measureReal_iff, e m, e ((continuous_const_smul a).measurable m),
      ← IsLattice.Periodic.integral_mul_right (f := fun g => s.indicator (1 : G ⧸ d.range → ℝ) (q g)) (fun γ g => by simp only [per]) a⁻¹]
    simp only [← act]; rfl⟩
  have : μ.IsOpenPosMeasure := ⟨fun _ o z => (measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero G isCompact_univ (by simp) o z).ne'⟩
  obtain ⟨f, V, int, within, near, fixed, fg, mem⟩ := exists_invariant w μ ⟨_, c.inv.mul c, fun x y => by
    obtain ⟨⟨a, s, rfl⟩, b, t, rfl⟩ := And.intro (move x) (move y)
    exact ⟨_, mul_mem_mul (inv_mem_inv.2 s) t, by simp [act]⟩⟩ p
  have : FiniteDimensional ℝ (V.restrictScalars ℝ) := Module.Finite.iff_fg.2 fg.restrictScalars
  refine ⟨_, int.re, (support_comp_subset (g := Complex.re) rfl f).trans within, le_trans ?_ near, fun α s => (fixed α s).mono fun _ => congrArg _,
    (V.restrictScalars ℝ).map (.pi fun g => Complex.reLm ∘ₗ .proj (q g)), inferInstance, fun φ ⟨c, _⟩ h => ?_⟩
  · exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (int.sub' bump.ofReal).norm (.of_forall fun g => by simpa using (f g - w.bump g).abs_re_le_norm)
  let ψ : C(G ⧸ d.range, ℂ) := ⟨Quotient.lift (fun g => φ g⁻¹) fun a b r => by
    obtain ⟨γ, e⟩ := QuotientGroup.leftRel_apply.1 r; simpa [e] using h γ b⁻¹, .quotient_lift (by fun_prop) _⟩
  refine ⟨_, mem ψ, funext fun x => (integral_re (int.mul_bdd (g := fun g => ψ (g⁻¹ • q x))
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => ψ.norm_coe_le_norm _))).symm.trans ?_⟩
  simp [slide, act, show ∀ g, ψ (q g) = φ g⁻¹⁻¹ from fun _ => rfl]

end SteinbergForms.Definite.Tests
