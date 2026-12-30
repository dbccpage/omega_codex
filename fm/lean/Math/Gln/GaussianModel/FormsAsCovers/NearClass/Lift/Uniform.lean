import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.UniformRanks
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound RamanujanBound.Axes Grand GaussianFoundations.Laurent Filter Topology Tests
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K : Type} [OpField K] [Algebra ℚ K]

theorem exists_functional (f : ℕ → G →₀ ℝ) : ∃ ℓ : PolyFun G →ₗ[ℝ] ℝ, ∀ P x, Tendsto (fun n => (f n).sum fun a c => c * P a) atTop (𝓝 x) → ℓ P = x := by
  let V : Submodule ℝ (PolyFun G × ℝ) := ⟨⟨⟨{p | Tendsto (fun n => (f n).sum fun a c => c * p.1 a) atTop (𝓝 p.2)},
    fun a b => by simpa [mul_add] using Tendsto.add a b⟩, by simp⟩, fun c _ a => by simpa [Finsupp.mul_sum, mul_left_comm] using Tendsto.const_mul c a⟩
  have e := V.toLinearPMap_graph_eq fun p m z => tendsto_nhds_unique m (by simp [z])
  obtain ⟨ℓ, k⟩ := V.toLinearPMap.toFun.exists_extend
  refine ⟨ℓ, fun P x t => ?_⟩
  obtain ⟨y, rfl, rfl⟩ := V.toLinearPMap.mem_graph_iff.1 (e.ge (show (P, x) ∈ V from t))
  exact congr($k y)

abbrev ratAlgebra (f : ℚ →+* A) : Algebra ℚ A := f.toAlgebra' fun q x => by
  have e : (q.den : A) * f q = q.num := by simpa [-Rat.den_mul_eq_num] using congrArg f q.den_mul_eq_num
  refine (show IsUnit (q.den : A) by simpa using (Ne.isUnit (show (q.den : ℚ) ≠ 0 by simp)).map f).mul_left_cancel ?_
  rw [← mul_assoc, (Nat.cast_commute q.den x).left_comm, e, Int.cast_comm]

variable (𝔸) in
def standardChargeRe (s : Scale r) [NeZero r] : PolyFun G →ₗ[ℝ] ℝ where
  toFun P := ∑ n, (s.coef n).re * P (n.1 • 𝔸.h)
  map_add' P Q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c P := by simp [Finset.mul_sum, mul_left_comm]

theorem exists_scale (r n₀ : ℕ) [NeZero r] : ∃ v, ∀ s : Scale r, v ≤ s.v → s.b₀ = 0 → ∃ c > 0, ∀ {G B 𝕊 A K : Type} [AddCommGroup G] [DecidableEq G] [Ring B]
    [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [FineAxes 𝔸] [Ring A] [OpField K] [Algebra ℚ K] {𝔽 : Frame A 𝔸}
    (𝕍 : Ambient 𝔽 K) (ℓ : PolyFun G →ₗ[ℝ] ℝ), RegularFrom 𝔸 n₀ → (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : 𝔸.Mod R), |ℓ (GradedComplexes.hilbert E)| ≤ c * ‖E‖) →
      |ℓ point| ≤ (GradedComplexes.charge s).eval 1 / 2 ∧
        ∃ (D : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s (standardChargeRe 𝔸 s + ℓ)) (ρ : _),
          (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] E, (D R).τ.proj 0 E = (standardChargeRe 𝔸 s + ℓ) (GradedComplexes.hilbert E.obj) ∧ (D R).Q = ⊤) ∧ IsLiftRank 𝕍 D ρ ∧
            Nonempty (Lifting 𝕍 (s.b₁.toNat • 𝔽.h) (standardChargeRe 𝔸 s + ℓ) {p | p.2 = ρ p.1}) := by
  refine (GradedComplexes.exists_standard r n₀).imp fun v std s le b₀ => ⟨1 / 8 / (|s.C| + 1), by positivity, ?_⟩
  intro G B 𝕊 A K _ _ _ _ _ 𝒜 _ 𝔸 _ _ _ _ 𝔽 𝕍 ℓ reg small
  have deform (t : ℝ) (l : |t| ≤ 2) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] :
      ∃ D : DeformedStability 𝔽 R s (standardChargeRe 𝔸 s + t • ℓ), ∀ E, D.τ.proj 0 E = (standardChargeRe 𝔸 s + t • ℓ) (GradedComplexes.hilbert E.obj) ∧ D.Q = ⊤ := by
    obtain ⟨σ, st⟩ := std s le 𝔸 reg R
    have e E : (σ.Z E).re + t * ℓ (GradedComplexes.hilbert E) = (standardChargeRe 𝔸 s + t • ℓ) (GradedComplexes.hilbert E) := by simp [standardChargeRe, st.Z_eq, GradedComplexes.coe_hilbert]
    refine (exists_deformedStability (𝔽 := 𝔽) (β := fun E => t * ℓ (GradedComplexes.hilbert E)) (Q := ⊤) st b₀
      ⟨⟨fun _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩, fun _ _ _ => trivial, fun k _ _ _ => by simp [GradedComplexes.hilbert_additive k, mul_add],
        fun {E} _ => (abs_mul ..).trans_le ?_⟩ (fun _ _ => trivial) fun E => ⟨trivial, (e _).trans (congrArg _ E.hilbert_complex)⟩).imp
      fun D h E => ⟨(h.2 E).trans (e E.obj), h.1.2⟩
    have := σ.mass_nonneg E
    grw [l, small R E, (st.norm_le E).trans (show _ ≤ (|s.C| + 1) * σ.mass E by gcongr; linarith [le_abs_self s.C])]
    exact le_of_eq (by field_simp; ring)
  have base : standardChargeRe 𝔸 s point = (GradedComplexes.charge s).eval 1 := by simp [standardChargeRe, GradedComplexes.charge, Polynomial.eval_finsetSum]
  have pos t (l : |t| ≤ 2) : 0 ≤ (GradedComplexes.charge s).eval 1 + t * ℓ point := by
    obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values K
    have := (Hall.Angles.RankFn.dim_nonneg ..).trans_eq ((deform t l W.R).choose.dim_eq (𝕍.points ⟨W.V, φ, W.fin⟩ .top))
    exact base ▸ nonneg_of_mul_nonneg_right (this.trans_eq (LinearMap.map_smul ..)) (by simpa using W.pos)
  have a := pos 2 (by simp); have b := pos (-2) (by simp)
  specialize deform 1 (by simp)
  rw [one_smul] at deform
  choose D e using deform
  obtain ⟨ρ, good, h⟩ := exists_ranks 𝕍 @D
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, @D, ρ, @e, good, h.lifting (by rw [LinearMap.add_apply, base]; linarith [GradedComplexes.charge_pos b₀])⟩

theorem exists_thick_lift (d : ℕ) [NeZero d] : ∃ s : Scale d, ∃ c > 0, ∀ {K P : Type} [OpField K] [Algebra ℚ K] (T : Tower K d P) (H : T.space.Convex)
    (ℓ : PolyFun (Space.under H) →ₗ[ℝ] ℝ), 0 ≤ H.1 → 0 < T.vol H →
    (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (T.whole.axes H).Mod R), |ℓ (GradedComplexes.hilbert E)| ≤ c * ‖E‖) →
      ∃ (L : Type) (_ : OpField L) (j : _ →ₒ L) (σ : T.Ring →+* L) (M : Source (frame T H) σ homes) (V : PolyFun _), IsThick j σ homes ∧
        (∀ g : (frame T H).nef, V g.1 = T.vol g) ∧ 0 < (standardChargeRe (T.whole.axes H) s + ℓ) point ∧
          ∀ g, M.chi g = (standardChargeRe (T.whole.axes H) s + ℓ) (.shift g V) / (standardChargeRe (T.whole.axes H) s + ℓ) point := by
  obtain ⟨v, h⟩ := exists_scale d 0
  obtain ⟨s, le, b₀⟩ : ∃ s : Scale d, v ≤ s.v ∧ s.b₀ = 0 := ⟨⟨1 / 10, by norm_num, le_rfl, 0, v⟩, le_rfl, rfl⟩
  refine ⟨s, (h s le b₀).imp fun c h => ⟨h.1, fun {K P} _ _ T H ℓ p big small => ?_⟩⟩
  obtain ⟨X⟩ := nonempty_embedded H.2.choose_spec big
  let := ratAlgebra (X.σ.comp (algebraMap ℚ _))
  obtain ⟨half, _, ρ, -, -, ⟨Y⟩⟩ := h.2 X.ambient ℓ (T.whole.regular H) small
  refine ⟨_, _, _, _, Y.M (X.source p), _, X.thick_lift Y, (exists_vol p).choose_spec, ?_, fun g => by rw [Y.chi]; exact inv_mul_eq_div ..⟩
  rw [LinearMap.add_apply, show standardChargeRe _ s point = (GradedComplexes.charge s).eval 1 by simp [standardChargeRe, GradedComplexes.charge, Polynomial.eval_finsetSum]]
  linarith [GradedComplexes.charge_pos b₀, (abs_le.1 half).1]

end FormsAsCovers.Near.Lift
