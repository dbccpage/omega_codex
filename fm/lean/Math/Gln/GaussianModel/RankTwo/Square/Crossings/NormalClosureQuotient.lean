import Gln.GaussianModel.RankTwo.Square.Crossings.ArithmeticNormalClosure
import Gln.GaussianModel.RankTwo.Square.Kernels.Flow
import Gln.GaussianModel.RankTwo.Square.NormalClosure.ProfilePullback

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Real (exp log)
open Zeros (corr)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {v : L.Place} {φ ψ : Posn → ℝ} {θ z : Q.O.Z}
  {ι : Type} [Finite ι] {X : L.Sub ι}

theorem mem_of_alg_big (a : Q.normal.big.Alg X) : Q.O.N.field X :=
  Q.normal.big.alg_le Q.O.N.field.closed (fun _ _ _ c => Q.O.le (Θ.neutral_mem (Q.normal.big.C.neutral c)))
    (fun g _ => Q.O.N.field.perm_mem g (Q.normal.field_eq ▸ fieldOf_self _ _)) a

theorem act_eq_tr_proj (m : z ∈ Q.O.part.S) (x : Θ.field X) : Q.O.N.act z X = Θ.tr (Q.O.proj z) X :=
  fieldOf_ext (Q.O.N.act z) (Θ.tr _) Q.O.le le_rfl (fun n => (Q.O.N.act.const z n).trans (Θ.tr_neutral _ n).symm)
    (fun t => (Q.O.act_proj m t).trans (Θ.tr_code _ t).symm) x

theorem mem_stab_big (h : z ∈ Q.O.N.act.periods v) : z ∈ Q.normal.big.stab v := Q.normal.big.mem_stab.2 fun _ _ B b =>
  Q.normal.tr_eq z b ▸ h _ B (Q.mem_of_alg_big b)

theorem proj_mem_stab (m : z ∈ Q.O.part.S) (h : z ∈ Q.normal.big.stab v) : posFlow.of (Q.O.proj z) ∈ Q.curve.stab v := Q.curve.mem_stab.2 fun _ _ B b => by
  rw [← Q.tr_eq_curve_tr _ b, ← Q.act_eq_tr_proj m (Q.mem_of_alg b), ← Q.normal.tr_eq z (Q.normal.alg_le b)]
  exact h B (Q.normal.alg_le b)

theorem crossTail_eq_big (p : Profile φ) (q : Profile ψ) :
    Q.curve.crossTail (φ ∘ posFlow.out) (ψ ∘ posFlow.out) = Q.normal.big.crossTail (Q.O.pull φ) (Q.O.pull ψ) := by
  have e : Rules.mass (φ ∘ posFlow.out ⊔ ψ ∘ posFlow.out) = Rules.mass (Q.O.pull φ ⊔ Q.O.pull ψ) := by
    rw [← Q.O.pull_sup, Q.O.mass_pull (p.sup q)]; exact mass_comp_out (φ := φ ⊔ ψ)
  ext v a
  have key {Z} (c : Curve L Z) {B C} (b : IsProfile B) (q : IsProfile C) (k : ℕ) (l : Rules.mass (B ⊔ C) ≤ k) :
      c.crossTail B C v a = Rules.mass B - excessAtDepth (c.K k C) (c.K k B) v a := by
    have := excAt_curve (c := c) (k := k) .zero b q (by simpa) v a
    rw [zero_add, zero_add] at this; linarith
  obtain ⟨k, l⟩ := exists_nat_ge (Rules.mass (φ ∘ posFlow.out ⊔ ψ ∘ posFlow.out))
  rw [key _ p.raw q.raw k l, key _ (Q.O.isProfile_pull p) (Q.O.isProfile_pull q) k (e ▸ l), Q.normal.K_eq _ p.raw, Q.normal.K_eq _ q.raw, mass_comp_out, Q.O.mass_pull p]

private theorem corr_pull_eq_classDeg_mul (b : Continuous φ) (c : Continuous ψ) (m : z ∈ Q.O.part.S) :
    corr (Q.O.pull φ) (Q.O.pull ψ) z = classDeg * corr (φ ∘ posFlow.out) (ψ ∘ posFlow.out) (posFlow.of (Q.O.proj z)) := by
  refine .trans ?_ (congrArg _ (posFlow.integral_out fun σ => exp σ.1 * φ σ * ψ (σ + Q.O.proj z)).symm)
  rw [← Q.O.integral_pull (Continuous.aestronglyMeasurable (by fun_prop)), ← integral_const_mul, corr]
  congr 1 with σ
  by_cases k : σ ∈ Q.O.part.S
  · simp only [Q.O.pull_of_mem k, Q.O.pull_of_mem (mul_mem k m), Q.O.proj_mul k m, Q.O.proj_fst k, Flow.exp]; ring
  · simp [Q.O.pull_of_notMem k]

variable {Q} (a : Q.curve.IsLocal v (Q.curve.κ v)) (b : Q.normal.big.IsLocal v (Q.normal.big.κ v)) (e : Q.normal.big.stab v = .zpowers θ)
  (m : θ ∈ Q.O.part.S) (pos : 0 < Q.O.Z.pos θ)

theorem _root_.GaussianFoundations.Curve.IsLocal.ae_zpow {Z} {c : Curve L Z} {κ θ} (h : c.IsLocal v κ) (e : c.stab v = .zpowers θ) :
    ∀ᵐ z ∂κ, ∃ n : ℤ, n ≠ 0 ∧ z = θ ^ n := by
  filter_upwards [h.ae_mem, show {1}ᶜ ∈ ae κ from h.radon.null] with z m ne
  obtain ⟨n, rfl⟩ := e ▸ m
  exact ⟨n, by rintro rfl; simp at ne, rfl⟩

include a b e m pos

theorem κ_eq_map : Q.curve.κ v = (classDeg : ℝ≥0∞) • (Q.normal.big.κ v).map fun z => posFlow.of (Q.O.proj z) := by
  have f : Continuous fun z => posFlow.of (Q.O.proj z) := by fun_prop
  have s : ∀ᵐ z ∂Q.normal.big.κ v, z ∈ Q.O.part.S := (b.ae_zpow e).mono fun _ ⟨n, _, e⟩ => e ▸ zpow_mem m n
  refine Q.curve.square.energy.measure_ext a.radon (radon_of ?_ fun K k one => ?_) fun B C x y d => ?_
  · rw [Measure.smul_apply, Measure.map_apply f.measurable (.singleton _), measure_eq_zero_iff_ae_notMem.2, smul_zero]
    filter_upwards [b.ae_zpow e, s] with z ⟨n, ne, e⟩ m (h : Q.O.proj z = 0)
    have := Q.O.proj_fst m
    rw [h] at this; simp [e, ne, pos.ne'] at this
  · obtain ⟨R, r⟩ := k.exists_bound_of_continuousOn posFlow.continuous_pos.continuousOn
    rw [Measure.smul_apply, Measure.map_apply f.measurable k.measurableSet]
    refine ENNReal.mul_lt_top (by simp) ((measure_mono_ae (s.mono fun z m h => ?_)).trans_lt
      (b.radon.finite ((Q.O.Z.isCompact_setOf_pos_mem_Icc (-R) R).inter_right (k.isClosed.preimage f)) fun z h (e : z = 1) => one h.2 (by simp [e])))
    exact ⟨abs_le.1 (by simpa [Q.O.proj_fst m] using r _ h), h⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : Posn → ℝ, φ ∘ posFlow.out = B := ⟨B, rfl⟩
  obtain ⟨ψ, rfl⟩ : ∃ φ : Posn → ℝ, φ ∘ posFlow.out = C := ⟨C, rfl⟩
  have p := isProfile_comp_out.1 x.self.profile; have q := isProfile_comp_out.1 y.self.profile
  have c : Continuous φ := x.continuous; have c' : Continuous ψ := y.continuous
  rw [← a.len (x.within (subset_univ _)) (y.within d.subset_compl_left) |>.trans (show _ = ∫ z, corr _ _ z ∂_ from rfl), Curve.crossLen, Q.crossTail_eq_big p q]
  refine (b.len ⟨Q.O.continuous_pull c, Q.O.hasCompactSupport_pull p.3, Q.O.pull_nonneg p.1, subset_univ _⟩
    ⟨Q.O.continuous_pull c', Q.O.hasCompactSupport_pull q.3, Q.O.pull_nonneg q.1, fun z h k =>
      disjoint_left.1 d (Q.O.tsupport_pull k).2 (Q.O.tsupport_pull h).2⟩).trans ?_
  rw [integral_smul_measure, integral_map f.aemeasurable (x.self.corr y.self).1.aestronglyMeasurable, ← integral_smul]
  exact integral_congr_ae (s.mono fun z m => (Q.corr_pull_eq_classDeg_mul c c' m).trans (by simp))

theorem level_eq_big (t) : (Q.curve.κ v).real (level posFlow t) = classDeg * (Q.normal.big.κ v).real (level Q.O.Z t) := by
  rw [κ_eq_map a b e m pos, measureReal_ennreal_smul_apply, map_measureReal_apply (by fun_prop) (measurableSet_level _), ENNReal.toReal_natCast]
  exact congrArg _ (measureReal_congr (eventuallyEqSet_iff.2 ((b.ae_zpow e).mono fun z ⟨n, _, e⟩ => by simp [Q.O.proj_fst (e ▸ zpow_mem m n : z ∈ _)])))

theorem stab_eq_proj : Q.curve.stab v = .zpowers (posFlow.of (Q.O.proj θ)) := by
  refine le_antisymm (fun z h => ?_) (Subgroup.zpowers_le.2 (Q.proj_mem_stab m (e ▸ Subgroup.mem_zpowers _)))
  obtain rfl | ne := eq_or_ne z 1
  · exact one_mem _
  have closed : IsClosed (range fun n : ℤ => posFlow.of (Q.O.proj θ) ^ n) := (Metric.isClosedEmbedding_of_pairwise_le_dist pos fun i j n => by
    refine le_trans ?_ (posFlow.abs_pos_sub_le ..)
    simp only [Flow.pos_zpow, ← sub_mul, abs_mul]
    simpa [Q.O.proj_fst m, abs_of_pos pos, pos] using (mod_cast Int.one_le_abs (sub_ne_zero.2 n) : (1 : ℝ) ≤ |(i - j : ℝ)|)).isClosed_range
  refine Measure.support_subset_of_isClosed closed ?_ ((a.support ne).2 h)
  rw [κ_eq_map a b e m pos]
  refine Measure.smul_absolutelyContinuous.ae_le ((mem_ae_map_iff (by fun_prop) (countable_range _).measurableSet).2 ((b.ae_zpow e).mono fun z ⟨n, _, e⟩ => ⟨n, ?_⟩))
  simp only [e, Q.O.proj_zpow m]; rfl

end RankTwoForms.Square
