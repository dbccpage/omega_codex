import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.NontemperedPart
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.CuspidalPart
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n m : ℕ} {E : Type} [Field E] [NumberField E] {u v : Place E} {κ : GA n E → ℝ} {a : E} {h : Hecke n} {S : Finset (Place E)} {w : L2 n E} {ε : ℝ}

theorem integralOff_mem_nhds : (integralOff n S : Set (GA n E)) ∈ 𝓝 1 :=
  (Spectrum.eventually_principal one_ne_zero).mono fun g o => mem_integralOff.2 fun p _ => by simpa using Spectrum.comp_mem o p

variable (n E) in
theorem exists_cutoff : ∃ b : GA n E → ℝ, IsKernel b ∧ 0 ≤ b ∧ b 1 ≠ 0 ∧ (∀ g, b g ≠ 0 → ∀ p, comp p g ∈ maximalCompact n p) ∧
    ∀ p, ∀ k ∈ maximalCompact n p, ∀ g, b (g * matrixAt p k) = b g := by
  classical
  obtain ⟨β, c, pos, ne⟩ := exists_continuous_nonneg_pos (1 : GA n E)
  have o := Subgroup.isOpen_of_mem_nhds (integralOff n (E := E) ∅) integralOff_mem_nhds
  refine ⟨(integralOff n (E := E) ∅ : Set (GA n E)).indicator fun g => β (Spectrum.archGL (compArch g)),
    ⟨IsClopen.continuous_indicator ⟨Subgroup.isClosed_of_isOpen _ o, o⟩ (by fun_prop), .intro (IsCompact.mul c (Spectrum.isCompact_principal (N := 1)))
      fun g => not_imp_comm.1 fun z => ?_⟩, Set.indicator_nonneg fun _ _ => pos _, by simpa, fun g z => by simpa [mem_integralOff] using Set.mem_of_indicator_ne_zero z,
    fun p k m g => ?_⟩
  · obtain ⟨m, z⟩ := Set.indicator_apply_ne_zero.1 z
    have (p : Place E) {k} (m : k ∈ maximalCompact n p) : Spectrum.Near 1 k := fun i j => by
      simpa using (Spectrum.integral_sub_one k i j).1 (mem_maximalCompact.1 m i j).1
    refine ⟨_, subset_tsupport β z, _, Spectrum.mem_principal.2 ⟨by simp, fun p => ?_⟩, mul_inv_cancel_left ..⟩
    replace m := mem_integralOff.1 m p (by simp)
    simpa using And.intro (this p m) (this p (inv_mem m))
  · have : matrixAt p k ∈ integralOff n ∅ := mem_integralOff.2 fun q _ => by obtain rfl | ne := eq_or_ne q p <;> simp [*]
    simp [Set.indicator_apply, mul_mem_cancel_right this]

theorem whittaker_of_finite (dual : SelfDual (localAdditiveCharacter₂ a u)) (k : IsKernel κ) (o : ∀ g, κ g ≠ 0 → comp u g ∈ maximalCompact n u) (s : w ∈ spherical n u)
    (V : Submodule ℂ (L2 n E)) [FiniteDimensional ℂ V] (keep : ∀ h, flatOp u h 0 w ∈ V) (p : 0 < ε)
    (deep : ∀ t, Deep ε t → whittaker a (conv κ (fn w)) (flatAt u (Lat.torus t)) = 0) : ⟪vec a fun g => κ g, w⟫_ℂ = 0 := by
  obtain ⟨L, e⟩ : ∃ L : L2 n E →ₗ[ℂ] GL (Fin n) (Loc u) → ℂ, ∀ w x, L w x = whittaker a (conv κ (fn w)) (flatAt u x) :=
    ⟨.pi fun x => innerₛₗ ℂ (vec a fun g => κ ((flatAt u x)⁻¹ * g)), fun w x => inner_vec k (rep w) _⟩
  have c (w) := k.continuous_conv (locallyIntegrable_fn w)
  have r := rep_smooth k (rep w)
  have un := r.unramified (c w) (mem_of_commute (commute_smooth k fun g z => ((stable_spherical (U := κ.support) o).central.1 g z).1).symm s)
  have : IsWhittaker (localAdditiveCharacter₂ a u) (L w) := ⟨fun y g => by
    rw [e, e, map_mul, flatAt_apply, upper_at, detPos_upper, neg_zero, ray_zero, mul_one, whittaker_upper conv_global, addChar_simple_adeleAt], fun x m g => by
    simp only [e, map_mul, flatAt_eq (mem_compact.2 m), whittaker, ← mul_assoc, un x (mem_compact.2 m)]⟩
  replace := this.eq_zero_of_deep dual (Submodule.finiteDimensional_of_le (S₂ := V.map L) (Submodule.span_le.2 ?_)) p (by simpa only [e])
  · simpa [e, ← inner_vec k (rep w)] using congrFun this 1
  rintro _ ⟨h, rfl⟩
  refine ⟨_, keep h, funext fun g => ?_⟩
  replace r := r.flatOp (h := h) (m := 0) un
  rw [← mul_apply_eq_comp, (commute_smooth k fun g z => commute_flatOp (o g z)).eq, mul_apply_eq_comp] at r
  obtain ⟨s, z, sum, -⟩ := exists_sum h 0 (u.adicCompletionIntegers E) (Loc u)
  simp only [e, (rep_smooth k (rep _)).unique r (c _) (continuous_atOne (c w) _), sum, whittaker, Finset.sum_mul, mul_assoc, ← integral_const_mul, map_mul]
  exact integral_finsetSum _ fun x _ => (integrable_whittaker (c w)).const_mul _

theorem excess_vec [NeZero n] (C : SlowConstant n v) (K : SlowKuznetsov n v) (ne : a ≠ 0) (out : v ∉ S) (dual : ∀ p ∉ S, SelfDual (localAdditiveCharacter₂ a p))
    (small : Small (n * m) h) (pos : 0 ≤ flatOp v (square h) (2 * m : ℕ)) (k : IsKernel κ) (basic : ∀ p ∉ S, IsBasic p fun g => κ g) :
    excess (flatOp v (square h) (2 * m : ℕ)) (vec a fun g => κ g) = 0 := by
  obtain ⟨u, off, other, ε, p, deep⟩ := exists_deep_prime K ne out dual small pos (nice k) basic
  let D := Submodule.span ℂ {y | ∃ κ t, IsKernel κ ∧ (∀ g, κ g ≠ 0 → g ∈ integralOff n S) ∧ Deep ε t ∧ y = vec a fun g => κ ((matrixAt u (Lat.torus t))⁻¹ * g)}
  have stable : Stable (integralOff n S) Dᗮ := by
    constructor <;> simp only [D, mem_orthogonal_span]
    · rintro g o w z _ ⟨κ, t, k, m, d, rfl⟩
      rw [← inner_star, unitary_right, ((nice k).left _).right_vec]
      exact z _ ⟨_, t, kernel_right k g⁻¹, fun x z => (mul_mem_cancel_right (by simpa using o)).1 (m _ z), d, by simp only [mul_assoc]⟩
    · rintro χ w z _ ⟨κ, t, k, m, d, rfl⟩
      rw [← inner_star, star_weight, ((nice k).left _).weight_vec]
      exact z _ ⟨_, t, kernel_mul k (χ := fun g => χ (detPos (matrixAt u (Lat.torus t) * g))) (by fun_prop), fun x z => m _ (right_ne_zero_of_mul z), d,
        by simp only [mul_inv_cancel_left, Complex.ofReal_mul]⟩
  have at' (g) (o : g ∈ (integralOff n S : Set (GA n E))) := mem_integralOff.1 o u off
  have r := (nice k).rep_vec (a := a)
  refine apply_eq_zero excess_nonneg (congrArg Complex.re (a₂ := 0) (by_contra fun z => ?_)).le
  obtain ⟨V, _, ⟨w, ⟨m, ⟨-, s⟩, d⟩, z⟩, -, keep⟩ := exists_finite integralOff_mem_nhds ((isClosed_cusp.inter isClosed_fixed).inter D.isClosed_orthogonal)
    ((stable_cusp.inf (stable_spherical at')).inf stable) (inf_le_left.trans inf_le_left) fun o => z <| (Submodule.mem_orthogonal' ..).1 o _
      ⟨⟨excess_mem_cusp C ne (IsTest.isCompactSeed ⟨(nice k).1, (nice k).2, S.eventually_cofinite_notMem.mono fun p q => (basic p q).1⟩ a)
        (unramified_seed (basic v out).1) r (mul_left_comm 2 n m ▸ small.square) pos,
        spherical_map (fun _ _ => commute_excess (by simp [other.symm])) (r.spherical (unramified_series (unramified_seed (basic u off).1)))⟩,
        mem_orthogonal_span.2 fun _ ⟨κ, t, k, m, d, e⟩ => e ▸ (inner_vec k (rep _) _).trans (deep κ k m t d)⟩
  refine z (whittaker_of_finite (dual u off) k (fun g z => (basic u off).2 g (by simpa)) s V (fun h => keep _ (central_flatOp at') flatOp_cusp w m) p fun t q => ?_)
  rw [← inner_vec k (rep w), flatAt_apply]
  generalize -detPos (matrixAt u (Lat.torus t)) = x
  exact mem_orthogonal_span.1 d _ ⟨_, t, k.translate (ray x)⁻¹, fun g z => mem_integralOff.2 fun p o => by
    simpa using (basic p o).2 _ (Complex.ofReal_ne_zero.2 z), q, by simp only [mul_inv_rev, mul_assoc]⟩

end RamanujanBound.Change.Spectral
