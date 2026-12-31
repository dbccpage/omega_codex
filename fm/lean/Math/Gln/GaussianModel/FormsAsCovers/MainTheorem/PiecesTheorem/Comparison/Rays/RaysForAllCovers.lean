import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.RoundTestDensities

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open Grand (HasField Chain)
open GaussianFoundations.Ideles (Place)

variable {n d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero d] {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} (D : Summit.Generic.Scale ℕ (Y.all.rich H)) (c : P → Chain n) [HasPlainBands c] (U : ℝ → ℝ) (S : Finset (Place (Grand.Fld n))) (h : Deg H) (l l' : ℝ)

structure IsSuited where
  (y y' Φ band supportCondition : Deg H)
  (e t k : ℝ)
  (b N : ℕ)
  u : ℝ × ℝ
  poles : y.1 = Finer.fast c ∧ y'.1 = Finer.slow c
  slant : Slant X Φ.1 (l⁻¹ • y).1 (l'⁻¹ • y').1 e ∧ e ≤ 2
  on : D.IsOn (twists Φ (l⁻¹ • y) (l'⁻¹ • y') (0, u)) supportCondition h (t • twists Φ (l⁻¹ • y) (l'⁻¹ • y') 1) b N
  ample : IsAmple (Y.all.rich H) h
  nonneg : 0 ≤ u ∧ 0 ≤ band.1 ∧ 0 ≤ supportCondition.1
  eq : band.1 = roofBand 2 U c
  dom : Dom (Y.all.rich H) (t • twists Φ (l⁻¹ • y) (l'⁻¹ • y') 1) band
  div : (band.1 - k • supportCondition.1)⁺ ∈ Deg H
  le : ∀ 𝔭 ∉ S, ∀ p, Graph.IsFinite (c p) → 0 < Summit.Cover.leg c 𝔭 p → band.1 p ≤ k * supportCondition.1 p
  large : 1 ≤ N * t ∧ (power d + 1) * |k| ≤ b ∧ levelCostConst d 2 t l' (∫ s, U s) u ≤ N * t * b

variable {D c U S h l l'}

def IsSuited.cost (R : IsSuited D c U S h l l') : ℝ := boxSumErrorCostConstant d (Summit.Generic.reach d) * (flawCostConstant d (twistCount d) * (24 * (R.N * R.t * R.b) / l'))

variable {P' A' K ι : Type} [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {F : Tests.Filtration (convex P') 2 A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)}
  {A : Language.Rich (O.axes (Y.all.axes H))} {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes (Grand.Fld n) W ι}

variable (d) in
def relationDegreeBound : ℝ := (roundCount d (twistCount d) : ℝ)⁻¹ ⊓ (rowCount d (Summit.Generic.reach d) : ℝ)⁻¹ / 4

variable (d) in
theorem relationDegreeBound_pos : 0 < relationDegreeBound d := by
  have := roundCount_pos (d := d) (twistCount d); have := (Summit.Generic.reach_pos d).trans_le (le_rowCount (r := d))
  unfold relationDegreeBound; positivity

theorem IsSuited.levels (R : IsSuited D c U S h l l') {α : Acts F w w' O (Y.all.cox H) R.y R.y'} {𝓡 𝒯} {C : Finer.Cover K α A 𝓡 𝓑 𝒯} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {J near φ j ψ}
    {Q : Subquotient L J near} (f : Q.Feeds (l⁻¹ • R.y) (l'⁻¹ • R.y') l l' α φ) (nef : A.nef = (Y.all.cox H).nef) (moves : Rate.Moves O.deg .univ)
    (ties : ∀ ρ ∈ 𝓡, Dom A (relationDegreeBound d • h) ρ.g) (good : 𝓑.prime j ∉ S) (wide : IsWide c (𝓑.prime j) (C.spot (𝓑.prime j)).wide) (mem : ψ ∈ 𝒯) (band : (C.band ψ).1 = roofBand 2 U c)
    (mass : ∫ y, ψ y ≤ ∫ s, U s) : AreLevels h R.Φ (l⁻¹ • R.y) (l'⁻¹ • R.y') l' ψ (· + 1) R.u (R.N * R.t * R.b) C D j ∧
      ∀ i, C.Suits ψ (i + 1) (rowCount d (Summit.Generic.reach d)) (D.κ i) (D.h i) (sections α) j := by
  replace band : C.band ψ = R.band := Subtype.ext (band.trans R.eq.symm)
  have am : IsAmple A h := R.ample.imp fun _ => .imp_right (nef.ge ·)
  exact f.levels C j R.slant.1 (SetLike.ext_iff.1 nef _) moves am mem (fun ρ m => ((dom_smul ((ties ρ m).of_le am.nef inf_le_right) (abs_of_pos four_pos).le).congr
    (by rw [smul_smul, mul_div_cancel₀ _ four_ne_zero]) (by module))) R.nonneg.1 (band ▸ R.nonneg.2) (band ▸ R.dom.imp (nef.ge ·) (nef.ge ·))
    (band ▸ atMost_of ⟨⟨_, R.div⟩, rfl⟩ ((le_inf (C.spot _).nonneg.1 (C.spot _).nonneg.2).trans (C.spot _).mem.1) fun p pos =>
      R.le _ good p (wide.finite p pos) (pos.trans_le (wide.mem.2 p))) R.large.1 mass R.large.2 R.on

theorem exists_roofs (σ : ℝ) {w v : ℝ} (pos : 0 < w) (lt : w < v) (le : v ≤ 1 / 64) :
    ∃ U : ℕ → ℝ → ℝ, ∀ k, IsRoof (U k) σ ∧ (∀ t ∈ tsupport (U k), |t - σ| ≤ v) ∧ ∀ t, |t - σ| ≤ w → U k t = k + 2 := by
  let f : ContDiffBump σ := ⟨w, v, pos, lt⟩
  have top (k : ℕ) (t) (l : |t - σ| ≤ w) : (k + 2) * f t = k + 2 := by rw [f.one_of_mem_closedBall l, mul_one]
  exact ⟨fun k t => (k + 2) * f t, fun k => ⟨⟨contDiff_const.mul f.contDiff, fun _ => mul_nonneg (by positivity) f.nonneg,
    fun n => lt_of_lt_of_le (f.support_eq.le (right_ne_zero_of_mul n)) le, σ, (top k σ (by simpa using pos.le)).ge.trans_lt' (by linarith [k.cast_nonneg (α := ℝ)])⟩,
    fun t m => f.tsupport_eq.le (tsupport_mul_subset_right m), top k⟩⟩

theorem IsRoof.integral_le {σ} (k : IsRoof U σ) {ψ : W → ℝ} (p : Period.Profile ψ) (le : ∀ y, ψ y ≤ U (W.pos y)) : ∫ y, ψ y ≤ ∫ s, U s :=
  (MeasureTheory.integral_mono p.integrable (W.measurePreserving_pos.integrable_comp_of_integrable (k.smooth.continuous.integrable_of_hasCompactSupport k.compact)) le).trans_eq
    (by apply GaussianFoundations.Zeros.integral_comp_pos)

omit [NeZero d] in
theorem Slant.shrink {Φ z z' e} (k : Slant X Φ z z' e) {t : ℝ} (pos : 0 < t) : Slant X (t⁻¹ • Φ) z z' (e / t) :=
  ⟨Divisors.smul_mem (inv_pos.2 pos).le k.round, div_nonneg k.nonneg pos.le, k.legs, fun w m p => by
    simpa only [smul_smul w] using k.scaled (w * t⁻¹) m (p.trans_eq (by ring))⟩

variable (c U S) in
theorem eventually_suited {y y' Φ B band : Deg H} {e : ℝ} {k : ℕ} (poles : y.1 = Finer.fast c ∧ y'.1 = Finer.slow c)
    (slant : Slant X Φ.1 (l⁻¹ • y).1 (l'⁻¹ • y').1 e) (eq : band.1 = roofBand 2 U c) (pos : 0 ≤ band.1 ∧ 0 ≤ B.1) (dom : Dom (Y.all.rich H) Φ band)
    (div : ∀ k : ℕ, (band.1 - (k : ℝ) • B.1)⁺ ∈ Deg H) (le : ∀ 𝔭 ∉ S, ∀ p, Graph.IsFinite (c p) → 0 < Summit.Cover.leg c 𝔭 p → band.1 p ≤ k * B.1 p) {u : ℝ × ℝ} (u0 : 0 ≤ u) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ b : ℕ in 𝓟 (.Ici ((power d + 1) * (k + 1))), ∀ {D : Summit.Generic.Scale ℕ (Y.all.rich H)} {h N}, 0 < N → IsAmple (Y.all.rich H) h →
      D.IsOn (plane (l⁻¹ • y) (l'⁻¹ • y') u) B h (Φ + t • (l⁻¹ • y + l'⁻¹ • y')) b N → Nonempty (IsSuited D c U S h l l') := by
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [large 1, large e, large (levelCostConst d 2 0 l' (∫ s, U s) u)] with t one two three
  refine eventually_principal.2 fun b (wide : _ ≤ b) D h N N0 am on => ?_
  replace wide : ((power d : ℝ) + 1) * (k + 1) ≤ b := mod_cast wide
  have k0 : (0 : ℝ) ≤ (power d + 1) * k := by positivity
  have long : ((power d : ℝ) + 1) * t ≤ N * t * b := by grw [← wide, ← (Nat.one_le_cast (α := ℝ)).2 N0]; linarith only [mul_nonneg k0 t.cast_nonneg]
  replace three := three.trans ((le_mul_of_one_le_left t.cast_nonneg (by simp)).trans long)
  have cost : levelCostConst d 2 t l' (∫ s, U s) u ≤ N * t * b := by
    simp only [levelCostConst, max_le_iff, Nat.abs_cast] at three ⊢; exact ⟨⟨⟨⟨three.1.1.1.1, long⟩, three.1.1.2⟩, three.1.2⟩, three.2⟩
  have t0 : (0 : ℝ) < t := by positivity
  have ray : (t : ℝ) • twists ((t : ℝ)⁻¹ • Φ) (l⁻¹ • y) (l'⁻¹ • y') 1 = Φ + twists Φ (l⁻¹ • y) (l'⁻¹ • y') (0, t, t) := by simp [twists, smul_inv_smul₀ t0.ne', add_assoc]
  refine ⟨y, y', (t : ℝ)⁻¹ • Φ, band, B, e / t, t, k, b, N, u, poles, ⟨slant.shrink t0, ((div_le_one t0).2 two).trans one_le_two⟩, ?_, am, ⟨u0, pos⟩, eq,
    (dom.add (dom_smul (.refl (slant.isConvex (u := (0, t, t)) (by simp [Prod.le_def]))) (abs_zero.trans_le zero_le_one))).congr (by rw [ray, one_smul]) (by simp), div k,
    le, one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 N0) one, le_trans (by rw [Nat.abs_cast]; gcongr; simp) wide, cost⟩
  rw [ray]; convert on using 1 <;> simp [twists, plane, Nat.cast_smul_eq_nsmul]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
