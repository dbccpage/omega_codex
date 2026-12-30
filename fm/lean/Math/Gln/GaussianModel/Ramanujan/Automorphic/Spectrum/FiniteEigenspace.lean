import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.OrbitMean
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.Equicontinuity
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Topology Filter ComplexConjugate Automorphic.Vectors
open mixedEmbedding (mixedSpace)
open scoped Classical Pointwise
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {z : Idele E} {c : ℂ} {φ ψ : Fn n E}

theorem norm_rightBy (k) : ‖rightBy k φ‖ = ‖φ‖ := by
  simp only [BoundedContinuousFunction.norm_eq_iSup_norm]; exact (Equiv.mulRight k).iSup_comp (g := (‖φ ·‖))

theorem norm_eigenvalue {k} (ne : φ ≠ 0) (e : rightBy k φ = c • φ) : ‖c‖ = 1 := by simpa [norm_rightBy, norm_smul, ne] using congr(‖$e‖).symm

theorem apply_centre (e : rightBy (centre z) φ = c • φ) (g) : φ (centre z * g) = c * φ g := by rw [commute_centre]; exact congr($e g)

theorem exists_net (p : 0 < pos (z : Class E)) {V : Set (GA n E)} (m : V ∈ 𝓝 1) : ∃ t : Finset (GA n E), ∀ {φ ε}, IsCusp φ →
    (∀ g, ‖φ (centre z * g)‖ = ‖φ g‖) → (∀ g, ∀ h ∈ V, ‖φ (g * h) - φ g‖ ≤ ε) → (∀ p ∈ t, ‖φ p‖ ≤ ε) → ∀ g, ‖φ g‖ ≤ 2 * ε := by
  obtain ⟨K, a, core⟩ := exists_core m
  obtain ⟨Z, b, red⟩ := exists_cocompact p
  obtain ⟨t, -, cover⟩ := ((b.image continuous_centre).mul a).elim_nhds_subcover (fun p => (p⁻¹ * ·) ⁻¹' V)
    fun p _ => (continuous_const_mul _).tendsto' _ _ (by simp) m
  refine ⟨t, fun {φ ε} cusp central l small g => ?_⟩
  obtain ⟨γ, y, k, m, rfl⟩ | h := core g
  · obtain ⟨a, i, mem⟩ := red y
    obtain ⟨p, q, r⟩ := Set.mem_iUnion₂.1 (cover (Set.mul_mem_mul ⟨_, mem, rfl⟩ m))
    have := (norm_le_insert' _ (φ p)).trans (add_le_add (small p q) (l p _ r))
    simpa only [mul_inv_cancel_left, map_mul, centre_diag, mul_assoc, cusp.1, map_zpow, invariant_zpow (F := (‖φ ·‖)) central, two_mul] using this
  · linarith [h φ ε cusp l, norm_nonneg (φ g)]

theorem eventually_steady {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] {V : Set G} (c : IsCompact V) (C : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ y in 𝓝 1, ∀ f : G → ℂ, Continuous f → (∀ x, ‖f x‖ ≤ C) → ‖∫ x in V, f (y * x) ∂.haar - ∫ x in V, f x ∂.haar‖ ≤ ε := by
  have t := (((ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_smul_sdiff_isCompact_isClosed (μ := .haar) c c.isClosed)).const_mul
    C).eventually_le_const (u := ε / 2) (by simpa)
  filter_upwards [t, (continuous_inv.tendsto' 1 1 inv_one).eventually t] with y a b f cont l
  have key {A B : Set G} (a : IsCompact A) (b : IsCompact B) : dist (∫ x in A, f x ∂.haar) (∫ x in A ∩ B, f x ∂.haar) ≤ C * (Measure.haar (A \ B)).toReal := by
    rw [← integral_inter_add_sdiff b.measurableSet (cont.continuousOn.integrableOn_compact a), dist_self_add_left]
    exact norm_setIntegral_le_of_norm_le_const ((measure_mono Set.sdiff_subset).trans_lt a.measure_lt_top) fun x _ => l x
  rw [← (measurePreserving_mul_left .haar y).setIntegral_image_emb (measurableEmbedding_mulLeft y), ← dist_eq_norm, ← add_halves ε]
  refine (dist_triangle_right ..).trans (add_le_add ((key (c.smul y) c).trans a) ?_)
  grw [Set.inter_comm, key c (c.smul y), ← measure_smul _ y⁻¹, Set.smul_set_sdiff, inv_smul_smul]
  exact b

structure Keeps (T : Fn n E →L[ℂ] Fn n E) : Prop where
  cusp {φ : Fn n E} : IsCusp φ → IsCusp (T φ)
  commute {k} : (∀ y, Commute (archGL y) k) → Commute T (rightBy k)

theorem Keeps.mul {S T : Fn n E →L[ℂ] Fn n E} (s : Keeps S) (t : Keeps T) : Keeps (S * T) := ⟨fun e => s.1 (t.1 e), fun h => (s.2 h).mul_left (t.2 h)⟩

section
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure (GA n E)) [IsFiniteMeasure ν]

theorem keeps_smear {h : X → GL (Fin n) (mixedSpace E)} (m : Measurable fun x => archGL (h x)) : Keeps (smear μ m) :=
  ⟨(·.smear ..), fun c => commute_smear μ m fun _ => c _⟩

def petersson (φ ψ : Fn n E) : ℂ := inner ℂ (BoundedContinuousFunction.toLp 2 ν ℂ φ) (BoundedContinuousFunction.toLp 2 ν ℂ ψ)

theorem petersson_eq : petersson ν φ ψ = ∫ g, (ψ * star φ) g ∂ν := BoundedContinuousFunction.inner_toLp ..
theorem conj_petersson : conj (petersson ν φ ψ) = petersson ν ψ φ := inner_conj_symm ..

theorem petersson_smear {h : X → GA n E} (m : Measurable h) : petersson ν φ (smear μ m ψ) = ∫ x, petersson ν φ (rightBy (h x) ψ) ∂μ := by
  simp only [petersson_eq, BoundedContinuousFunction.mul_apply, smear_apply, ← integral_mul_const]
  exact integral_integral_swap ((integrable_comp (ν.prod μ) (measurable_fst.mul (m.comp measurable_snd)) ψ).mul_bdd
    (integrable_comp _ measurable_fst (star φ)).1 (.of_forall fun _ => (star φ).norm_coe_le_norm _))

end

def Steady (T : Fn n E →L[ℂ] Fn n E) : Prop := ∀ C, ∀ ε > 0, ∀ᶠ y in 𝓝 1, ∀ φ g, ‖φ‖ ≤ C → ‖T φ (g * archGL y) - T φ g‖ ≤ ε

theorem IsCusp.rightBy (h : IsCusp φ) (k) : IsCusp (rightBy k φ) :=
  ⟨by simp [mul_assoc, h.1], fun j a b g => by simpa only [rightBy_apply, mul_assoc] using h.2 j a b _⟩

theorem exists_petersson (p : 0 < pos (z : Class E)) (unit : ‖c‖ = 1) (b : GA n E) : ∃ (ν : Measure (GA n E)) (_ : IsFiniteMeasure ν),
    ∀ {φ ψ}, IsCusp φ ∧ rightBy (centre z) φ = c • φ → IsCusp ψ ∧ rightBy (centre z) ψ = c • ψ → (petersson ν φ φ = 0 → φ b = 0) ∧
      ∀ (h : GA n E) y, h.det = y ^ n → petersson ν φ (rightBy h ψ) = petersson ν (rightBy h⁻¹ φ) ψ := by
  obtain ⟨ν, _, mean⟩ := exists_mean p b
  have key {φ ψ : Fn n E} (a : IsCusp φ ∧ rightBy (centre z) φ = c • φ) (b : IsCusp ψ ∧ rightBy (centre z) ψ = c • ψ) :=
    mean (ψ * star φ) (by simp [a.1.1, b.1.1]) fun g => by simp [apply_centre a.2, apply_centre b.2, mul_mul_mul_comm c, Complex.mul_conj', unit]
  refine ⟨ν, ‹_›, fun {φ ψ} a b => ⟨fun e => ?_, fun h y e => ?_⟩⟩
  · have e := (BoundedContinuousFunction.coeFn_toLp 2 ν ℂ φ).symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (inner_self_eq_zero.1 e))
    simpa using (key a a).1 (e.mono (by simp))
  · rw [petersson_eq, petersson_eq, ← (key ⟨a.1.rightBy h⁻¹, by rw [← swap (commute_rightBy (commute_centre ..)), a.2, map_smul]⟩ b).2 h y e]
    simp

variable (p : 0 < pos (z : Class E)) {B : Submodule ℂ (Fn n E)} (cusp : ∀ φ ∈ B, IsCusp φ ∧ rightBy (centre z) φ = c • φ)
  (stable : ∀ {T}, Keeps T → ∀ φ ∈ B, T φ ∈ B)
include p cusp stable

theorem exists_symmetric (m : φ ∈ B) (ne : φ ≠ 0) : ∃ (ν : Measure (GA n E)) (_ : IsFiniteMeasure ν) (S : _), Keeps S ∧ Steady S ∧
    petersson ν φ (S φ) ≠ 0 ∧ ∀ φ ∈ B, ∀ ψ ∈ B, petersson ν (S φ) ψ = petersson ν φ (S ψ) := by
  obtain ⟨b, nz⟩ : ∃ g, φ g ≠ 0 := DFunLike.ne_iff.1 ne
  obtain ⟨ν, _, mean⟩ := exists_petersson p (norm_eigenvalue ne (cusp φ m).2) b
  obtain ⟨W, near, nz⟩ := exists_nhds_smear nz
  let := borel (GL (Fin n) (mixedSpace E))
  have : BorelSpace (GL (Fin n) (mixedSpace E)) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (mixedSpace E)) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → _))
  obtain ⟨V, mem, small, compact⟩ := local_compact_nhds (inter_mem eventually_det ((continuous_archGL.comp' continuous_inv).tendsto' 1 _ (by simp) near))
  let μ := Measure.haar.restrict V
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 compact.measure_ne_top
  have : NeZero μ := ⟨mt Measure.restrict_eq_zero.1 (Measure.measure_pos_of_mem_nhds _ mem).ne'⟩
  have s := (continuous_archGL (n := n) (E := E)).measurable
  have t := ((continuous_archGL (n := n) (E := E)).comp' continuous_inv).measurable
  have keep := stable (keeps_smear μ t)
  have adj {φ ψ} (a : φ ∈ B) (b : ψ ∈ B) : petersson ν φ ((smear μ s * smear μ t) ψ) = petersson ν (smear μ t φ) (smear μ t ψ) := by
    rw [mul_apply_eq_comp, petersson_smear, ← conj_petersson, petersson_smear, ← integral_conj]
    refine setIntegral_congr_fun compact.measurableSet fun x m => (small m).1.elim fun y e => ?_
    exact ((mean (cusp _ a) (cusp _ (keep _ b))).2 _ y e).trans (by rw [conj_petersson, map_inv])
  refine ⟨ν, ‹_›, smear μ s * smear μ t, (keeps_smear μ (h := id) s).mul (keeps_smear μ t), fun C ε p => ?_, fun e => ?_, fun φ a ψ b => ?_⟩
  · filter_upwards [eventually_steady compact (‖smear μ t‖ * C) p] with y h φ g l
    simpa only [mul_apply_eq_comp, smear_apply μ s, MonoidHom.map_mul, mul_assoc] using h (fun x => smear μ t φ (g * archGL x)) (by fun_prop)
      fun x => (BoundedContinuousFunction.norm_coe_le_norm ..).trans ((smear μ t).le_opNorm_of_le l)
  · exact nz μ t (ae_restrict_of_forall_mem compact.measurableSet fun x m => (small m).2)
      ((mean (cusp _ (keep _ m)) (cusp _ m)).1 ((adj m m).symm.trans e))
  · rw [← conj_petersson, adj b a, adj a b, conj_petersson]

theorem Steady.isCompactOperator {T : Fn n E →L[ℂ] Fn n E} (s : Steady T) (k : Keeps T) (unit : ‖c‖ = 1) (ne : N ≠ 0)
    (level : ∀ φ ∈ B, HasLevel N φ) : IsCompactOperator (T ∘L B.subtypeL) := by
  refine Spectral.isCompactOperator_of_finset _ fun ε pos => ?_
  refine (exists_net p ((eventually_principal ne).and ((continuous_compArch.tendsto' 1 1 (map_one _)).eventually (s 2 ε pos)))).imp fun t net φ l small => ?_
  have m := stable k φ φ.2
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 (net (cusp _ m).1 (by simp [apply_centre (cusp _ m).2, unit]) (fun g h a => ?_) small)
  change ‖T φ _ - _‖ ≤ _
  rw [← mul_inv_cancel_left (archGL (compArch h)) h, ← mul_assoc, ← rightBy_apply, level _ m _ a.1]
  exact a.2 φ g l

open Module.End in
theorem exists_finite (closed : IsClosed (B : Set (Fn n E))) (m : φ ∈ B) (ne : φ ≠ 0) (nz : N ≠ 0) (level : ∀ φ ∈ B, HasLevel N φ) :
    ∃ M : Submodule ℂ (Fn n E), M ⊓ B ≠ ⊥ ∧ FiniteDimensional ℂ ↥(M ⊓ B) ∧ ∀ A, (∀ T, Keeps T → Commute T A) → ∀ φ ∈ M, A φ ∈ M := by
  obtain ⟨ν, _, S, k, steady, pos, symm⟩ := exists_symmetric p cusp stable m ne
  have compact := steady.isCompactOperator p cusp stable k (norm_eigenvalue ne (cusp φ m).2) nz level
  have : CompleteSpace B := closed.completeSpace_coe
  obtain ⟨μ, nz, v⟩ := Spectral.exists_eigenvalue (B := B) (S := S.restrict (stable k)) (compact.codRestrict (fun φ => stable k φ.1 φ.2) closed)
    (BoundedContinuousFunction.toLp 2 ν ℂ ∘L B.subtypeL) (fun x y => symm x x.2 y y.2) (x := ⟨_, m⟩) pos
  obtain ⟨φ, v⟩ := v.exists_hasEigenvector
  obtain ⟨M, mem⟩ : ∃ M : Submodule ℂ (Fn n E), ∀ φ, φ ∈ M ↔ μ⁻¹ • S φ = φ :=
    ⟨eigenspace S.1 μ, fun _ => mem_eigenspace_iff.trans (inv_smul_eq_iff₀ nz).symm⟩
  refine ⟨M, (Submodule.ne_bot_iff _).2 ⟨φ, ⟨(mem _).2 ((inv_smul_eq_iff₀ nz).2 (congrArg Subtype.val v.apply_eq_smul)), φ.2⟩, by simpa using v.2⟩,
    .of_isCompactOperator_id ?_, fun A h φ m => by rw [mem, ← swap (h S k), ← map_smul, (mem φ).1 m]⟩
  have : IsCompactOperator (Subtype.val : ↥(M ⊓ B) → _) := by
    convert (compact.comp_clm ((M ⊓ B).subtypeL.codRestrict _ (·.2.2))).smul μ⁻¹ using 1
    exact funext fun φ => ((mem _).1 φ.2.1).symm
  exact this.codRestrict (V := M ⊓ B) (·.2) (.inter ((Set.ext mem : (M : Set (Fn n E)) = {φ | _}) ▸ isClosed_eq (by fun_prop) continuous_id) closed)

end RamanujanBound.Cusp.Spectrum
