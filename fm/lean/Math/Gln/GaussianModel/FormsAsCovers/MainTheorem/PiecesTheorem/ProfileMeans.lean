import Mathlib.Topology.PartitionOfUnity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests

noncomputable section

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Close Filter Topology NumberField MeasureTheory Finset
open Grand (HasField Fld Arith thetaCode)
open FormsAsCovers.Graph (Pair IsGauss)
open Grand.Limit (Divisors)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)

theorem exists_partition {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] (V : Submodule ℝ (Y → ℝ)) [FiniteDimensional ℝ V] (cont : ∀ g ∈ V, Continuous g)
    {K : Set Y} (k : IsCompact K) {α : ℝ} (pos : 0 < α) : ∃ (m : ℕ) (u : Fin m → C(Y, ℝ)), (∀ i z, 0 ≤ u i z) ∧ (∀ z ∈ K, ∑ i, u i z = 1) ∧
    ∀ g ∈ V, (∀ z ∈ K, |g z| ≤ 1) → ∀ i, ∀ z ∈ K, ∀ z' ∈ K, u i z ≠ 0 → u i z' ≠ 0 → g z ≤ g z' + α := by
  have := isCompact_iff_compactSpace.1 k
  let r : V →ₗ[ℝ] C(K, ℝ) := ⟨⟨fun g => ⟨(g.1 ·), (cont _ g.2).comp continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have near (z : K) : ∃ U : Set Y, IsOpen U ∧ z.1 ∈ U ∧ ∀ z' : K, z'.1 ∈ U → ∀ g ∈ Metric.closedBall (0 : r.range) 1, dist (g.1 z') (g.1 z) < α / 2 := by
    have := (isCompact_closedBall (0 : r.range) 1).eventually_forall_of_forall_eventually (x₀ := z) (P := fun z' g => dist (g.1 z') (g.1 z) < α / 2) fun g _ =>
      (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)
    rw [nhds_subtype, eventually_comap, eventually_nhds_iff] at this
    exact this.imp fun _ h => ⟨h.2.1, h.2.2, fun z m => h.1 _ m z rfl⟩
  choose U o mem near using near
  obtain ⟨s, cover⟩ := k.elim_finite_subcover U o fun z m => Set.mem_iUnion.2 ⟨_, mem ⟨z, m⟩⟩
  obtain ⟨u, sub, sum, unit, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (fun i => o (s.equivFin.symm i)) k
    (cover.trans (Set.iUnion₂_subset fun z m => Set.subset_iUnion_of_subset (s.equivFin ⟨z, m⟩) (by simp)))
  refine ⟨_, u, (unit · · |>.1), fun z m => by simpa using sum m, fun g m b i z p z' q x y => ?_⟩
  have h z (p : z ∈ K) (x : u i z ≠ 0) : |g z - g (s.equivFin.symm i).1| < _ := near _ ⟨z, p⟩ (sub i (subset_tsupport _ x)) ⟨_, ⟨g, m⟩, rfl⟩
    (mem_closedBall_zero_iff.2 ((ContinuousMap.norm_le _ zero_le_one).2 fun z => b _ z.2))
  linarith [abs_lt.1 (h z p x), abs_lt.1 (h z' q y)]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {Z : Flow} {P : Type} [Divisors P]
  {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))} {pr : P → Pair n}
  {B : TowerBands Fr S pr} {y α : ℝ}

def _root_.FormsAsCovers.Summit.LieCover.Carries (C : LieCover Λ) (ψ : flow Λ → ℝ) : Prop := ∃ Ψ : _ → ℝ, Continuous Ψ ∧ HasCompactSupport Ψ ∧ ψ = Ψ ∘ C.q

theorem TowerBands.exists_fine (frob : AreFrobenius Λ Fr) (h : Recurrence (Fld n)) (ψ : (B.profiles y).Ψ) {j} {Ψ : _ → ℝ} (c : Continuous Ψ) (k : HasCompactSupport Ψ)
    (level : ψ.1 = Ψ ∘ (B.C j).q) (pos : 0 < α) : ∃ (m : ℕ) (w : Fin m → ℝ) (χ : _), (B.profiles y).IsMean ψ w χ ∧ (∀ i, (B.C j).Carries (χ i).1) ∧
      ∀ bad : Finset (Fin m), ∃ e : C(flow (B.C j).labels, ℝ),
      (∀ z, Ψ z ≠ 0 → e z ∈ Set.Icc 0 1) ∧ ∫ z, ψ.1 z * e ((B.C j).q z) = ∑ i ∈ bad, w i ∧ ∀ g, h.Holds ((B.C j).q ∘ Fr) g → (∀ z ∈ tsupport Ψ, |g z| ≤ 1) →
      ∀ a ≤ 1, (∀ i ∉ bad, a ≤ ∫ z, (χ i).1 z * g ((B.C j).q z)) → ∀ z, Ψ z ≠ 0 → a ≤ g z + α + 2 * e z := by
  classical
  have := h.finiteDimensional_solutions (FormsAsCovers.Cover.Eqns.isChebotarev_onto frob.isChebotarev (B.C j).onto) (lie_flow (B.C j).labels (B.C j).lie)
  obtain ⟨m, u, nonneg, sum, near⟩ := @exists_partition _ _ _ _ (h.solutions ((B.C j).q ∘ Fr)) this (fun _ => (·.1)) _ k _ pos
  have int {ψ} (p : B.IsProfile y ψ) {g : _ → ℝ} (c : Continuous g) : Integrable fun z => ψ z * g ((B.C j).q z) :=
    (p.compact.1.mul (c.comp (B.C j).q.2)).integrable_of_hasCompactSupport p.compact.2.mul_right
  let w i := ∫ z, ψ.1 z * u i ((B.C j).q z)
  have le i z := mul_nonneg (ψ.2.nonneg z) (nonneg i ((B.C j).q z))
  have w0 i : 0 ≤ w i := integral_nonneg (le i)
  have each i : ∃ χ : (B.profiles y).Ψ, (B.C j).Carries χ.1 ∧ ∀ z, w i * χ.1 z = ψ.1 z * u i ((B.C j).q z) := by
    by_cases e : w i = 0
    · exact ⟨ψ, ⟨Ψ, c, k, level⟩, fun z => by rw [e, zero_mul]; exact (congrFun (Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (le i) (int ψ.2 (u i).2)).1 e)
        (ψ.2.compact.1.mul ((u i).2.comp (B.C j).q.2)) continuous_const) z).symm⟩
    have on : (B.C j).Carries fun z => (w i)⁻¹ * (ψ.1 z * u i ((B.C j).q z)) := ⟨fun z => (w i)⁻¹ * (Ψ z * u i z), by fun_prop, k.mul_right.mul_left, by rw [level]; rfl⟩
    exact ⟨⟨_, ⟨j, on⟩,
      fun z => mul_nonneg (inv_nonneg.2 (w0 i)) (le i z), (integral_const_mul ..).trans (inv_mul_cancel₀ e), fun z n => ψ.2.near z (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩,
      on, fun _ => mul_inv_cancel_left₀ e _⟩
  choose χ on eq using each
  have total z : ∑ i, ψ.1 z * u i ((B.C j).q z) = ψ.1 z := by
    rw [← mul_sum, level]; by_cases e : Ψ ((B.C j).q z) = 0; exacts [by simp [e], by rw [sum _ (subset_tsupport _ e), mul_one]]
  refine ⟨m, w, χ, ⟨w0, ?_, ?_⟩, on, fun bad => ⟨∑ i ∈ bad, u i, fun z ne => ?_, by simpa [mul_sum] using integral_finsetSum bad fun i _ => int ψ.2 (u i).2, fun g holds b a one good z ne => ?_⟩⟩
  · exact (integral_finsetSum _ fun i _ => int ψ.2 (u i).2).symm.trans ((integral_congr_ae (.of_forall total)).trans ψ.2.total)
  · ext z; simp [eq, total]
  · rw [ContinuousMap.sum_apply]; exact ⟨sum_nonneg fun i _ => nonneg i z, (sum_le_univ_sum_of_nonneg (nonneg · z)).trans (sum _ (subset_tsupport _ ne)).le⟩
  have mem := subset_tsupport _ ne
  suffices ∀ i, u i z * (a - g z - α) ≤ if i ∈ bad then 2 * u i z else 0 by
    have := sum_le_sum (s := univ) fun i _ => this i
    rw [← sum_mul, sum _ mem, sum_ite_mem, univ_inter, ← mul_sum] at this; rw [ContinuousMap.sum_apply]; linarith
  intro i; split
  · nlinarith [nonneg i z, (abs_le.1 (b z mem)).1]
  obtain e | x := eq_or_ne (u i z) 0
  · simp [e]
  obtain ⟨z, rfl⟩ : ∃ x, (B.C j).q x = z := (B.C j).onto.surjective z
  have wi : w i ≠ 0 := left_ne_zero_of_mul ((eq i z).trans_ne (mul_ne_zero (by rwa [level]) x))
  have := (good i ‹_›).trans <| integral_mono (int (χ i).2 holds.1) (int (χ i).2 (continuous_const (y := g ((B.C j).q z) + α))) fun t => by
    obtain e | e := eq_or_ne ((χ i).1 t) 0
    · simp [e]
    obtain ⟨p, q⟩ := mul_ne_zero_iff.1 (eq i t ▸ mul_ne_zero wi e)
    exact mul_le_mul_of_nonneg_left (near g holds b i _ (subset_tsupport _ (by rwa [level] at p)) _ mem q x) ((χ i).2.nonneg t)
  rw [integral_mul_const, (χ i).2.total] at this
  exact mul_nonpos_of_nonneg_of_nonpos (nonneg ..) (by linarith)

end FormsAsCovers.Summit.Fibres
