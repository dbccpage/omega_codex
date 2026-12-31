import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField MeasureTheory
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL (res1 scA)
open RamanujanSelberg.SquareIntegrableTranslateSpan (nu IsSquareIntegrableAutomorphicSpace)

namespace MainClauses.ArithmeticGeometry.Dict
open GeneralLinearForms.MainStatements₂ (IsInvariant translates)

theorem cuspidal_sub {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H}
    {𝒩 : Set (Subgroup H)} {a b : H → ℂ} (ca : Continuous a) (cb : Continuous b) (ha : SymplecticTransfer.Cuspidal Γ 𝒩 a) (hb : SymplecticTransfer.Cuspidal Γ 𝒩 b) :
    SymplecticTransfer.Cuspidal Γ 𝒩 (a - b) := fun U hU ν E q g => by
  obtain ⟨haar, -, -, C, hC, sub⟩ := id q
  have i {f : H → ℂ} (c : Continuous f) : IntegrableOn (fun u : U => f (u.1 * g)) E ν :=
    ((c.comp (continuous_subtype_val.mul continuous_const)).continuousOn.integrableOn_compact hC).mono_set sub
  simp only [Pi.sub_apply]
  rw [integral_sub (i ca) (i cb), ha U hU ν E q g, hb U hU ν E q g, sub_self]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ₁ : Measure (AutomorphicRepresentationsGL.G1 K (Fin n))} [μ₁.IsHaarMeasure] {D : Set (AutomorphicRepresentationsGL.G1 K (Fin n))}
  {e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n} {φ ψ : RamanujanSelberg.GK K n → ℂ} {σ : AutomorphicRepresentationsGL.Cusp K (Fin n)}

def orbitSpan (φ : RamanujanSelberg.GK K n → ℂ) : Submodule ℂ (RamanujanSelberg.GK K n → ℂ) := Submodule.span ℂ (Set.range fun x => rt x φ)

theorem rt_mem_orbitSpan (x) : ∀ w ∈ orbitSpan φ, rt x w ∈ orbitSpan φ := fun w m => by
  refine Submodule.span_induction (p := fun w _ => rt x w ∈ orbitSpan φ) ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => Submodule.smul_mem _ c) m
  rintro _ ⟨y, rfl⟩
  exact Submodule.subset_span ⟨x * y, funext fun g => congrArg φ (mul_assoc ..).symm⟩

theorem orbitSpan_le (m : φ ∈ σ.1) : orbitSpan φ ≤ σ.1 := Submodule.span_le.2 (by
  rintro _ ⟨y, rfl⟩
  exact σ.rinv y _ m)

theorem orbitSpan_bdd (b : ∃ C, ∀ g, ‖φ g‖ ≤ C) : ∀ w ∈ orbitSpan φ, ∃ C, ∀ g, ‖w g‖ ≤ C := fun w m => by
  refine Submodule.span_induction (p := fun w _ => ∃ C, ∀ g, ‖w g‖ ≤ C) ?_ ⟨0, fun _ => norm_zero.le⟩
    (fun _ _ _ _ ⟨A, a⟩ ⟨B, b⟩ => ⟨A + B, fun g => norm_add_le_of_le (a g) (b g)⟩)
    (fun c _ _ ⟨A, a⟩ => ⟨‖c‖ * A, fun g => (norm_smul_le c _).trans (mul_le_mul_of_nonneg_left (a g) (norm_nonneg c))⟩) m
  rintro _ ⟨y, rfl⟩
  exact b.imp fun _ h g => h _

theorem translates_eq : translates id (fun g => φ (e g)) = (orbitSpan φ).map (LinearMap.funLeft ℂ ℂ e) := by
  rw [orbitSpan, Submodule.map_span, ← Set.range_comp, ← e.surjective.range_comp]
  exact congrArg (fun f => Submodule.span ℂ (Set.range f)) (funext fun h => funext fun g => congrArg φ (map_mul e g h))

theorem cuspidal_of_mem (m : ψ ∈ σ.1) : SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) (res1 ψ) :=
  let ⟨_, _, _, _, _, r⟩ := σ.2
  (r.1.1 ⟨ψ, m, rfl⟩).2.2.2

theorem continuousBounded_of_mem (m : ψ ∈ σ.1) (ne : ψ ≠ 0) (b : ∃ C, ∀ g, ‖ψ g‖ ≤ C) : RamanujanSelberg.Cb ψ :=
  ⟨σ.cont m, σ.rat m, fun z => (σ.scalar z).imp fun _ h => h ψ m, b, cuspidal_of_mem m, ne⟩

variable (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (AutomorphicRepresentationsGL.Γ1 K (Fin n)) D μ₁)
include hD

theorem memLp_of_continuousBounded (c : RamanujanSelberg.Cb ψ) : MemLp (res1 ψ) 2 (μ₁.restrict D) := by
  have : IsFiniteMeasure (μ₁.restrict D) := isFiniteMeasure_restrict.2 (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D inferInstance hD).1.ne
  obtain ⟨C, b⟩ := c.bdd
  exact .of_bound (c.cont.comp continuous_subtype_val).aestronglyMeasurable C (.of_forall fun y => b _)

theorem norms (pos : 0 < n) (he : RamanujanSelberg.IsAdelicModelComparison e) : ∃ μ, IsInvariant μ ∧ ∃ κ > (0 : ℝ), ∀ d : RamanujanSelberg.GK K n → ℂ, (d ≠ 0 → RamanujanSelberg.Cb d) → ∀ r > (0 : ℝ),
    (eLpNorm (res1 d) 2 (μ₁.restrict D) < ENNReal.ofReal r ↔ ∫ y, ‖d (e y.out⁻¹)‖ ^ 2 ∂μ < κ * r ^ 2) := by
  obtain ⟨μ, κ, κ0, p, i, h⟩ := RamanujanSelberg.quotientMeasurePeterssonProduct_holds RamanujanSelberg.isoB K n e μ₁ D pos he inferInstance hD
  have κp := norm_pos_iff.2 κ0
  refine ⟨μ, ⟨p, i⟩, ‖κ‖, κp, fun d c r r0 => ?_⟩
  rcases eq_or_ne d 0 with rfl | ne
  · have : 0 < ‖κ‖ * r ^ 2 := by positivity
    simpa [this] using r0
  have key := h d (c ne) 1 1
  simp only [RamanujanSelberg.ipK, rt, mul_one, map_one, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at key
  have nn : 0 ≤ ∫ y in D, ‖d y.1‖ ^ 2 ∂μ₁ := integral_nonneg fun _ => sq_nonneg _
  have key := congrArg norm key
  rw [norm_mul, Complex.norm_of_nonneg nn, Complex.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at key
  rw [key, mul_lt_mul_iff_right₀ κp, (memLp_of_continuousBounded hD (c ne)).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.ofReal_lt_ofReal_iff r0,
    ← Real.sqrt_lt' r0, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div]
  rfl

variable (r : SymplecticTransfer.CuspRep (AutomorphicRepresentationsGL.Γ1 K (Fin n)) (AutomorphicRepresentationsGL.𝒩 K (Fin n)) μ₁ D (σ.1.map res1))
include r

theorem dense_orbitSpan (u : σ.Unitary) (m : φ ∈ σ.1) (ne : φ ≠ 0) (m' : ψ ∈ σ.1) (ε : ENNReal) (ε0 : 0 < ε) :
    ∃ w ∈ orbitSpan φ, eLpNorm (res1 ψ - res1 w) 2 (μ₁.restrict D) < ε := by
  obtain ⟨s, s0, hs⟩ := u
  have W : IsSquareIntegrableAutomorphicSpace μ₁ D σ.1 s := ⟨s0, hs, σ.rinv, fun _ => σ.cont, fun _ => σ.rat, fun a h => RamanujanSelberg.SquareIntegrableTranslateSpan.memLp_nu.2 (r.1.1 ⟨a, h, rfl⟩).2.2.1⟩
  obtain ⟨τ, hτ⟩ := W.ex_tau
  have le := orbitSpan_le m
  have ed {a b} (ha : a ∈ σ.1) (hb : b ∈ σ.1) : edist (τ a) (τ b) = eLpNorm (a - b) 2 (nu μ₁ D) := by
    rw [edist_eq_enorm_sub, ← map_sub, hτ.enorm (sub_mem ha hb)]
  have ed' {a b} (ha : a ∈ σ.1) (hb : b ∈ σ.1) : edist (τ a) (τ b) = eLpNorm (res1 a - res1 b) 2 (μ₁.restrict D) := (ed ha hb).trans (RamanujanSelberg.SquareIntegrableTranslateSpan.eLp_nu _)
  let S := σ.1 ⊓ ((orbitSpan φ).map τ).topologicalClosure.comap τ
  have sub : S.map res1 ≤ σ.1.map res1 := Submodule.map_mono inf_le_left
  have eq := (r.2.2 _ sub ⟨fun _ h => r.1.1 (sub h), ?_, fun f c h => ?_⟩).resolve_left fun z => ne (funext fun g => ?_)
  · obtain ⟨a, ⟨ha, cl⟩, q⟩ := eq.ge ⟨ψ, m', rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, lt⟩ := EMetric.mem_closure_iff.1 cl ε ε0
    exact ⟨w, hw, q ▸ (ed' ha (le hw)).symm.trans_lt lt⟩
  · rintro x _ ⟨a, ⟨ha, cl⟩, rfl⟩
    refine ⟨rt x.1 a, ⟨σ.rinv _ _ ha, EMetric.mem_closure_iff.2 fun δ δ0 => ?_⟩, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, lt⟩ := EMetric.mem_closure_iff.1 cl δ δ0
    refine ⟨_, ⟨_, rt_mem_orbitSpan x.1 w hw, rfl⟩, ?_⟩
    rw [ed ha (le hw), ← W.nrm hD x.1 (sub_mem ha (le hw))] at lt
    exact (ed (σ.rinv _ _ ha) (σ.rinv _ _ (le hw))).trans_lt lt
  · obtain ⟨a, ha, rfl⟩ := r.1.2.2 f c fun δ δ0 => (h δ δ0).imp fun _ y => ⟨sub y.1, y.2⟩
    refine ⟨a, ⟨ha, isClosed_closure.closure_subset (EMetric.mem_closure_iff.2 fun δ δ0 => ?_)⟩, rfl⟩
    obtain ⟨_, ⟨b, ⟨hb, cl⟩, rfl⟩, lt⟩ := h δ δ0
    exact ⟨_, cl, (ed' ha hb).trans_lt lt⟩
  · have self : φ ∈ orbitSpan φ := Submodule.subset_span ⟨1, funext fun g => congrArg φ (mul_one g)⟩
    have : res1 φ = 0 := z.le ⟨φ, ⟨m, subset_closure ⟨φ, self, rfl⟩⟩, rfl⟩
    exact (hs.eq m g).trans (mul_eq_zero_of_right _ (congrFun this _))

omit hD r

theorem mem_generated (pos : 0 < n) (he : RamanujanSelberg.IsAdelicModelComparison e) (one : ∃! μ : Measure (RamanujanSelberg.G K n ⧸ RamanujanSelberg.RationalTimesCentre K n), IsInvariant μ) (u : σ.Unitary) (m : φ ∈ σ.1) (c₀ : RamanujanSelberg.Cb φ) :
    (fun g => ψ (e g)) ∈ GeneralLinearForms.MainStatements₂.generated (fun g => φ (e g)) ↔ ψ ∈ σ.1 ∧ ψ ≠ 0 ∧ ∃ C, ∀ g, ‖ψ g‖ ≤ C := by
  obtain ⟨⟨s, hs⟩, μ₁, D, haar, hD, r⟩ := σ.2
  obtain ⟨μ, inv, κ, κ0, cmp⟩ := norms hD pos he
  obtain ⟨-, -, -, -, sc, sc'⟩ := RamanujanSelberg.isoB K n e he
  have le := orbitSpan_le m
  have bd (b : ∃ C, ∀ g, ‖ψ g‖ ≤ C) (w) (hw : w ∈ orbitSpan φ) : ∃ C, ∀ g, ‖(ψ - w) g‖ ≤ C :=
    let ⟨A, a⟩ := b
    let ⟨B, b⟩ := orbitSpan_bdd c₀.bdd w hw
    ⟨A + B, fun g => norm_sub_le_of_le (a g) (b g)⟩
  refine ⟨fun ⟨cf, cen, lim⟩ => ?_, fun ⟨m', ne, b⟩ => ⟨RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he (continuousBounded_of_mem m' ne b), fun z c h g => ?_, fun μ' inv' δ δ0 => ?_⟩⟩
  · have c := RamanujanSelberg.isoC RamanujanSelberg.isoB K n e ψ he cf
    have cen' (z) (a : ℂ) (h : ∀ g, φ (scA z * g) = a * φ g) (g) : ψ (scA z * g) = a * ψ g := by
      obtain ⟨z', hz⟩ := sc z
      obtain ⟨g, rfl⟩ := e.surjective g
      simpa only [map_mul, hz] using cen z' a (fun g => by simpa only [map_mul, hz] using h (e g)) g
    obtain ⟨a, ha, q⟩ := r.1.2.2 (res1 ψ) ⟨c.cont.comp continuous_subtype_val, fun γ ⟨x, hx⟩ g => (congrArg (fun y => ψ (y * g.1)) hx.symm).trans (c.inv x g.1),
      memLp_of_continuousBounded hD c, c.cusp⟩ fun ε ε0 => by
        obtain ⟨t, -, t0, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 ε0
        have t0 := ENNReal.ofReal_pos.1 t0
        obtain ⟨_, tw, small⟩ := lim μ inv (κ * t ^ 2) (by positivity)
        obtain ⟨w, hw, rfl⟩ := translates_eq.le tw
        refine ⟨_, ⟨w, le hw, rfl⟩, ((cmp (ψ - w) (fun ne => ⟨c.cont.sub (σ.cont (le hw)), fun γ g => ?_, fun z => ?_, bd c.bdd w hw,
          cuspidal_sub (c.cont.comp continuous_subtype_val) ((σ.cont (le hw)).comp continuous_subtype_val) c.cusp (cuspidal_of_mem (le hw)), ne⟩) t t0).2 ?_).trans lt⟩
        · rw [Pi.sub_apply, c.inv, σ.rat (le hw), Pi.sub_apply]
        · refine (σ.scalar z).imp fun a h g => ?_
          rw [Pi.sub_apply, cen' z a (h φ m), h w (le hw), Pi.sub_apply, mul_sub]
        · simpa only [Pi.sub_apply, norm_sub_rev, LinearMap.funLeft_apply] using small
    have hψ : AutomorphicRepresentationsGL.Cen (Submodule.span ℂ {ψ}) s := fun f hf t g => by
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [Pi.smul_apply, Pi.smul_apply, cen' _ _ (hs φ m t), smul_eq_mul, smul_eq_mul, mul_left_comm]
    have : a = ψ := funext fun g => (hs.eq ha g).trans ((congrArg _ (congrFun q _)).trans (hψ.eq (Submodule.mem_span_singleton_self ψ) g).symm)
    exact ⟨this ▸ ha, c.ne, c.bdd⟩
  · obtain ⟨z', hz⟩ := sc' z
    obtain ⟨a, ha⟩ := σ.scalar z'
    obtain ⟨x, hx⟩ := Function.ne_iff.1 c₀.ne
    obtain ⟨x, rfl⟩ := e.surjective x
    have := h x
    simp only [map_mul, hz, ha φ m] at this
    simp only [map_mul, hz, ha ψ m', mul_right_cancel₀ hx this]
  · obtain rfl := one.unique inv inv'
    have t0 : 0 < √(δ / κ) := by positivity
    obtain ⟨w, hw, lt⟩ := dense_orbitSpan hD r u m c₀.ne m' _ (ENNReal.ofReal_pos.2 t0)
    have := (cmp (ψ - w) (fun ne => continuousBounded_of_mem (sub_mem m' (le hw)) ne (bd b w hw)) _ t0).1 lt
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ κ0.ne'] at this
    exact ⟨_, translates_eq.ge ⟨w, hw, rfl⟩, by simpa only [Pi.sub_apply, norm_sub_rev, LinearMap.funLeft_apply] using this⟩

theorem s_allVectors (_ : ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.MainStatements₂.OverField F) (D : MainClauses.ArithmeticGeometry.AutomorphicFormDictionary) (k : CharactersWithLocalConditions.Fld) [NumberField k] :
    AllVectors k := fun π σ e h he ψ => by
  obtain ⟨σ', eq, u, ⟨-, ⟨φ, m, ne⟩, all⟩, -⟩ := ((D.2 k).cuspidal π _).1 h
  obtain rfl : σ = σ' := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val eq)).2
  rw [← π.generates _ (all e he φ m ne).1]
  exact mem_generated π.pos he ((D.2 k).chosen.1.measure _ π.pos) u m.1 (RamanujanSelberg.bdd k _ σ π.pos u φ m ne)

end MainClauses.ArithmeticGeometry.Dict
