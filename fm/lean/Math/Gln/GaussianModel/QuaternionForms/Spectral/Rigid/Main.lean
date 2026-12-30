import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.ValuedHull
import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Types
import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Adjoin
import Gln.GaussianModel.QuaternionForms.Spectral.Actions
import Gln.GaussianModel.QuaternionForms.Spectral.Points.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Depth.Results

namespace QuaternionForms
open GaussianFoundations.Laurent Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace Rigid

theorem exists_probability {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {C : Set C(X, ℝ)}
    (c : Convex ℝ C) (o : 0 ∈ C) (h : ∀ f ∈ C, ∃ x, f x ≤ 0) : ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧ ∀ f ∈ C, ∫ x, f x ∂μ ≤ 0 := by
  obtain ⟨L, u, A, B⟩ := geometric_hahn_banach_open (s := {f : C(X, ℝ) | MapsTo f univ (Ioi 0)}) (fun f p g q a b i j k x m => convex_Ioi 0 (p m) (q m) i j k)
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi) c (disjoint_right.2 fun f m k => let ⟨_, l⟩ := h f m; l.not_gt (k trivial))
  have U : u ≤ 0 := by simpa using B 0 o
  have one : L 1 < 0 := (A 1 fun _ _ => by simp).trans_le U
  have pos (f : C(X, ℝ)) (p : ∀ x, 0 ≤ f x) : L f ≤ u := le_of_forall_pos_lt_add fun ε e => by
    simpa [one.ne] using A (f + (-ε / L 1) • 1) fun x _ => by simpa using add_pos_of_nonneg_of_pos (p x) (div_pos_of_neg_of_neg (neg_neg_of_pos e) one)
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := .mk₀ ⟨⟨fun f => L f.1 / L 1, fun f g => by rw [← add_div, ← map_add]; rfl⟩,
    fun a f => (congrArg (· / L 1) (L.map_smul a f.1)).trans (mul_div_assoc ..)⟩ fun f p => div_nonneg_of_nonpos ((pos f.1 p).trans U) one.le
  have I (f : C(X, ℝ)) : ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L f / L 1 := RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  exact ⟨RealRMK.rieszMeasure Λ, inferInstance, isProbabilityMeasure_iff_real.2 (by simpa [one.ne] using I 1),
    fun f m => I f ▸ div_nonpos_of_nonneg_of_nonpos (by simpa using (pos 0 (by simp)).trans (B f m)) one.le⟩

variable {E R : Type} [VField E] [NRing R]

theorem exists_measure [Powers R] [HasConst R] {t} (m : t ∈ types R) (pure : Pure t) : ∃ μ : Measure (Pt R), μ.Regular ∧ IsProbabilityMeasure μ ∧
    ∀ (s : ℝ≥0) a, s - t s a ≤ ∫ x, x.lenTo s a ∂μ ∧ .ofReal (∫ x, x.lenTo s a ∂μ) ≤ length a t := by
  obtain ⟨μ, r, p, h⟩ := exists_probability (X := Pt R)
    (C := {f | ∃ G c, Cost G ∧ 0 ≤ c ∧ G t = .ofReal c ∧ ∀ x : Pt R, .ofReal (f x + c) ≤ G fun s a => s - x.lenTo s a})
    (fun f ⟨G, c, p, q, r, s⟩ g ⟨H, d, p', q', r', s'⟩ a b i j _ => ⟨_, a * c + b * d, (p.mul a).add (p'.mul b), by positivity,
      by rw [r, r', ← ENNReal.ofReal_mul i, ← ENNReal.ofReal_mul j, ENNReal.ofReal_add] <;> positivity, fun x => by
        grw [← s, ← s', ← ENNReal.ofReal_mul i, ← ENNReal.ofReal_mul j, ← ENNReal.ofReal_add_le]; exact ENNReal.ofReal_le_ofReal (by simp; linarith)⟩)
    ⟨0, 0, ⟨lowerSemicontinuous_const, by simp⟩, by simp⟩ fun f ⟨G, c, p, q, e, l⟩ => by
      obtain ⟨u, ⟨E, _, σ, g, o⟩, r, k⟩ := p.exists_rigid m pure
      obtain ⟨x, h⟩ := r.exists_point g (by simp [o])
      rw [show u = _ from funext₂ h] at k
      exact ⟨x, by linarith [(ENNReal.ofReal_le_ofReal_iff q).1 ((l x).trans (k.trans e.le))]⟩
  refine ⟨μ, r, p, fun s a => ?_⟩
  have I : Integrable (fun x : Pt R => x.lenTo s a) μ := (Pt.continuous_lenTo ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · obtain ⟨E, _, σ, g, o⟩ := m
    suffices ∫ x, s - t s a - x.lenTo s a ∂μ ≤ 0 by rw [integral_sub (integrable_const _) I, sub_nonpos] at this; simpa using this
    exact h ⟨fun x => s - t s a - x.lenTo s a, by fun_prop⟩
      ⟨_, t s a, cost_typeFunctional_ofReal_apply s a, by simpa [g.vol, o] using vol_nonneg s (σ a), rfl, fun x => ENNReal.ofReal_le_ofReal (by simp; linarith)⟩
  · refine (eq_or_ne (length a t) ∞).elim (· ▸ le_top) fun n => ENNReal.ofReal_le_of_le_toReal ?_
    suffices ∫ x, x.lenTo s a - (length a t).toReal ∂μ ≤ 0 by simpa [integral_sub I] using this
    exact h ⟨fun x => x.lenTo s a - (length a t).toReal, by fun_prop⟩ ⟨_, (length a t).toReal, cost_typeFunctional_length a, by simp, by simp [n],
      fun x => by simpa [length, Pt.len] using x.lenTo_le_len s a⟩

theorem ae_above {ι : 𝒪 E →ᵣ R} {μ : Measure (Pt R)} [IsFiniteMeasure μ] (h : ∀ s s', 0 < s → s < s' → ∃ c : 𝒪 E, Within s s' (c : E) ∧
    μ.real univ * s ≤ ∫ x, x.lenTo s (ι c) ∂μ ∧ ∫⁻ x, x.len (ι c) ∂μ ≤ μ univ * len (c : E)) : ∀ᵐ x ∂μ, x ∈ Pt.above ι := by
  have D (x : Pt R) {s s'} {c : 𝒪 E} (w : Within s s' (c : E)) : x.len (ι c) = (x.hom.comp ι).depth * len (c : E) := by
    simpa using (x.hom.comp ι).len_depth (.inr w.unit)
  have A (n : ℕ) : ∀ᵐ x : Pt R ∂μ, .ofReal ((n + 1 : ℕ) / ((n + 1 : ℕ) + 1)) ≤ (x.hom.comp ι).depth := by
    have p : (0 : ℝ) < (n + 1 : ℕ) / ((n + 1 : ℕ) + 1) := by positivity
    obtain ⟨c, w, l, -⟩ := h _ 1 p (by bound)
    have I s : Integrable (fun x : Pt R => x.lenTo s (ι c)) μ := (Pt.continuous_lenTo ..).integrable_of_hasCompactSupport (.of_compactSpace _)
    filter_upwards [(integral_eq_iff_of_ae_le (I _) (integrable_const _) (.of_forall fun x => x.lenTo_le p.le _)).1
      ((integral_mono (I _) (integrable_const _) fun x => x.lenTo_le p.le _).antisymm (by simpa using l))] with x e
    grw [le_len ((le_v_iff_lenTo p).2 ((x.lenTo_hom ..).trans e)), x.len_hom, D x w, w.len_le]; simp
  replace A : ∀ᵐ x : Pt R ∂μ, 1 ≤ (x.hom.comp ι).depth := (ae_all_iff.2 A).mono fun x h => by
    simpa using le_of_tendsto' (ENNReal.tendsto_ofReal ((tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_div_add_atTop 1))) h
  obtain ⟨c, w, -, l⟩ := h 1 2 one_pos one_lt_two
  have n := w.hasMean.len
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le (f := fun _ => len (c : E)) (A.mono fun x h => (le_mul_of_one_le_left' h).trans (D x w).ge)
    (by rw [lintegral_const]; finiteness) (Pt.measurable_len (ι c)).aemeasurable (by simpa [mul_comm] using l)] with x e
  rw [D x w, eq_comm, ENNReal.mul_eq_right (lt_of_lt_of_le (by simp) (le_len w.le)).ne' n] at e
  exact (x.comap_eq ι).trans ((NHom.pt_eq_iff_depth ..).2 (by simpa))

theorem exists_eigenvalues [HasConst R] (ρ : R →ₙ+* 𝒪 E) : ∃ μ : Measure (Pt R), μ.Regular ∧ μ univ = .ofReal ‖(ρ 1 : E)‖ ∧
    ∀ a, (∀ s, lenTo s (ρ a + (1 - ρ 1) : E) ≤ ∫ x, x.lenTo s a ∂μ) ∧ len (ρ a + (1 - ρ 1) : E) = ∫⁻ x, x.len a ∂μ := by
  obtain z | o := eq_zero_or_norm_pos (ρ 1 : E)
  · exact ⟨0, inferInstance, by simp [z], fun a => by rw [← unit_mul, 𝒪.coe_mul]; simp [z]⟩
  obtain ⟨F, _, σ, n, e, p⟩ := Adjoin.exists_extension ρ
  obtain ⟨μ, _, _, h⟩ := exists_measure ((good σ).mem (n ▸ o)) fun s r => by rw [typeOf, p, n]; field_simp
  have g : Good (fun s a => typeOf σ s (Adjoin.of a)) ρ := ⟨fun s a => by rw [← e, ← n, (good σ).vol]⟩
  have c := Pt.continuous_comap (Adjoin.of (R := R))
  have := Measure.InnerRegular.map_of_continuous (μ := μ) c
  refine ⟨‖(ρ 1 : E)‖₊ • μ.map (Pt.comap Adjoin.of), inferInstance, by simp [Measure.map_apply c.measurable, enorm], fun a => ⟨fun s => ?_, ?_⟩⟩
  · obtain l | l := le_total s 0
    · exact (lenTo_of_nonpos l _).trans_le (integral_nonneg fun x => x.lenTo_nonneg ..)
    lift s to ℝ≥0 using l
    grw [g.lenTo_pad, integral_smul_nnreal_measure, integral_map c.aemeasurable (by fun_prop), (h s _).1]; rfl
  · rw [g.len_pad, lintegral_smul_measure, lintegral_map (by fun_prop) c.measurable]
    refine congrArg (‖(ρ 1 : E)‖ₑ * ·) (.trans ?_ (lintegral_iSup (f := fun (n : ℕ) (x : Pt _) => .ofReal (x.lenTo n (Adjoin.of a)))
      (fun _ => by fun_prop) fun _ _ l x => ENNReal.ofReal_le_ofReal (x.lenTo_mono _ (Nat.cast_le.2 l))).symm)
    have I s a := ofReal_integral_eq_lintegral_ofReal (μ := μ) ((Pt.continuous_lenTo s a).integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun x => x.lenTo_nonneg ..)
    simp only [← I]
    exact (iSup_mono fun n : ℕ => ENNReal.ofReal_le_ofReal (h n _).1).antisymm (iSup_le fun n => (h n _).2)

end Rigid

theorem Act.exists_eigenvalues {E R : Type} [VField E] [NRing R] (ρ : Act R (𝒪 E)) {ι : 𝒪 E →ᵣ R} (h : (ι.comp (𝒪.ofConst E)).Serves) {z : Frame}
    (e : ∀ c, c ⫫ z → ρ (ι c) = c * ρ 1) : ∃ μ : Measure (Pt R), μ.Regular ∧ μ univ = .ofReal ‖(ρ 1 : E)‖ ∧ (∀ᵐ x ∂μ, x ∈ Pt.above ι) ∧
      ∀ a, a ⫫ ρ → (∀ s, lenTo s (ρ.pad a : E) ≤ ∫ x, x.lenTo s a ∂μ) ∧ len (ρ.pad a : E) = ∫⁻ x, x.len a ∂μ := by
  have : HasConst R := ⟨_, _, _, h⟩
  obtain ⟨μ, r, m, k⟩ := Rigid.exists_eigenvalues ρ.toNonUnitalRingHom
  simp only [Act.coe_toNonUnitalRingHom] at m k
  refine ⟨μ, r, m, Rigid.ae_above fun s s' p l => ?_, fun a _ => k a⟩
  obtain ⟨c, w, q⟩ := exists_within_apart E l (z, (ρ 1 : E))
  lift c to 𝒪 E using le_v_of_le (r := 0) w.le p.le
  rw [apart_prod] at q
  have i : (ρ 1 * ρ 1 : E) = ρ 1 := congrArg 𝒪.val Act.unit_mul_apply
  specialize k (ι c)
  rw [e c (by simpa using q.1), 𝒪.coe_mul, q.2.comm, ← mul_one (1 - _ : E)] at k
  refine ⟨c, w, le_trans ?_ (k.1 s), ?_⟩
  · rw [lenTo_mix i (by simp) q.2.symm (by apart), lenTo_eq_self p.le w.le]; simp [Measure.real, m]
  · rw [← k.2, len_mix i (by simp) q.2.symm (by apart)]; simp [m]

end QuaternionForms
