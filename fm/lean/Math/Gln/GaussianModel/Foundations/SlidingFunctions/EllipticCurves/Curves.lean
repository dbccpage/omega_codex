import Gln.GaussianModel.Foundations.Statement.TateModules
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.TateModule
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.EulerProducts
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Transfer
import Gln.GaussianModel.Foundations.Hecke.LFunctions.EulerProduct

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology Polynomial EllipticCurves
open Systems (Calculus)

section
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

def rational (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℚ_[ℓ] :=
  ⟨PadicInt.Coe.ringHom.mapMatrix.toMonoidHom.comp ρ.1, ρ.2.matrix_map continuous_subtype_val⟩

theorem hasTrace {ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} {𝔭} {a : ℤ}
    (h : ∀ σ, (InInertiaAt 𝔭 σ → ρ σ = 1) ∧ (IsFrobAt 𝔭 σ → (ρ σ).trace = a ∧ (ρ σ).det = (normOf 𝔭 : ℤ))) : HasTrace (rational ρ) 𝔭 a :=
  ⟨fun σ i => (congrArg PadicInt.Coe.ringHom.mapMatrix ((h σ).1 i)).trans (map_one _),
    fun {σ} f => (AddMonoidHom.map_trace PadicInt.Coe.ringHom (ρ σ)).symm.trans (by rw [((h σ).2 f).1, map_intCast]),
    fun {σ} f => (PadicInt.Coe.ringHom.map_det (ρ σ)).symm.trans (by rw [((h σ).2 f).2, map_intCast]; rfl)⟩

variable (k ℓ) in
theorem eventually_notMem : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 k) in cofinite, (ℓ : 𝓞 k) ∉ 𝔭.asIdeal := by
  simpa using Consequences.finite_over (k := k) .univ hℓ.out

end

variable [Calculus]

theorem tateModules : TateModules := fun k _ E _ ℓ _ => by
  classical
  obtain ⟨e, ρ, act, h⟩ := exists_tate E ℓ
  have all := ((eventually_good E).and (eventually_notMem k ℓ)).mono fun 𝔭 g => And.intro g.1 (hasTrace (h 𝔭 · g.1 g.2))
  obtain ⟨S, r, s⟩ := Calculus.semisimplify (rational ρ) (all.mono fun _ h => h.2.inertia) ⟨1 / 2, 2, densityOne <| all.mono fun 𝔭 ⟨g, t⟩ σ f =>
    ⟨_, t.trace f, by grw [trace_eq_cos g, abs_mul, Real.abs_cos_le_one, abs_of_nonneg (by positivity), mul_one, Real.sqrt_eq_rpow]; rfl⟩⟩
  refine ⟨e, ρ, S, act, r, fun σ => (s σ).2.1.trans ((ρ σ).charpoly_map PadicInt.Coe.ringHom), fun 𝔭 σ g n =>
    ⟨fun i => ⟨(h 𝔭 σ g n).1 i, (s σ).2.2 ((hasTrace (h 𝔭 · g n)).inertia σ i)⟩, fun f => ?_⟩⟩
  simp [Matrix.charpoly_fin_two, (h 𝔭 σ g n).2 f]

variable [Consequences.LFunctions] (c : Consequences.Choices) (purity : Purity) (law : SatoTate.Orthogonality)
  {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] {k : IntermediateField ℚ Qbar} [NumberField k] (e : K ≃+* k)
include c purity law e

theorem of_prime (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : ∃ d ≤ 2, (∀ μ, HasMoments μ (2 * d) → HasType E μ (2 * d)) ∧
    (∃ F, IsLFunction (fun 𝔭 s => (aeval ((𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2))) (EllipticCurves.factor E 𝔭))⁻¹) 2 0 F) ∧
    (d ≠ 0 → ∀ 𝔭 𝔮, IsGood E 𝔭 → IsGood E 𝔮 → trace E 𝔭 ≠ 0 → trace E 𝔮 ≠ 0 → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal → (ℓ : 𝓞 K) ∉ 𝔮.asIdeal →
      IsSquare (((trace E 𝔭 ^ 2 - 4 * 𝔭.asIdeal.absNorm) * (trace E 𝔮 ^ 2 - 4 * 𝔮.asIdeal.absNorm) : ℤ) : ℚ_[ℓ])) := by
  classical
  obtain ⟨t, ht⟩ := exists_transport E e
  choose norm mem good tr using ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : _ →ₜ* Matrix _ _ ℚ_[ℓ], ∀ {𝔭}, IsGood E 𝔭 → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal → HasTrace ρ (t 𝔭) (trace E 𝔭) := by
    obtain ⟨-, ρ, -, h⟩ := exists_tate (E.map e.toRingHom) ℓ
    exact ⟨_, fun {𝔭} g n => tr 𝔭 g ▸ hasTrace (h _ · ((good 𝔭).2 g) ((mem ..).not.2 n))⟩
  have A : HasAngles ρ fun 𝔭 => angle E (t.symm 𝔭) := by
    filter_upwards [eventually_good (E.map e.toRingHom), eventually_notMem k ℓ] with 𝔭
    obtain ⟨𝔭, rfl⟩ := t.surjective 𝔭
    rw [good, mem, normOf, norm, t.symm_apply_apply]
    exact fun g n => ⟨_, hρ g n, trace_eq_cos g⟩
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  obtain ⟨d, l, link, sys⟩ := A.exists_type ι c purity law
  choose S r poles angles mean using sys
  have cont (n) := Consequences.LFunctions.system (S n) ι
  simp only [poles, r] at cont mean
  choose z cont using cont
  have L (n) := isLFunction t norm e.toRatAlgEquiv.toLinearEquiv.finrank_eq.symm mem (cont n)
  replace angles (n) := (eventually_good E).and (t.injective.tendsto_cofinite.eventually (angles n))
  simp only [t.symm_apply_apply] at angles
  have := infinite_primes (k := k)
  refine ⟨d, l, fun μ mo => ⟨hasLaw t norm mo (by simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using mean), fun n => ?_⟩, ?_, ?_⟩
  · refine L n (fun 𝔭 => if IsGood E 𝔭 then symAngles n (angle E 𝔭) else 0) (fun 𝔭 => ?_)
      ((angles n).mono fun _ h => h.2.trans (ite_eq_left h.1).symm) fun 𝔭 s => ?_
    · split_ifs
      exacts [⟨by simp, fun z m => (norm_symAngles _ _ z m).le⟩, by simp]
    · rw [symmetricFactor]
      split_ifs
      exacts [by rw [symAngles, Multiset.map_map]; rfl, by simp]
  · choose u v hu hv same fac using exists_roots E
    specialize L 1
    rw [ite_eq_right (by simp)] at L
    refine L (fun 𝔭 => {u 𝔭, v 𝔭}) (by simp [hu, hv]) ((angles 1).mono fun _ h => h.2.trans (same _ h.1).symm) fun 𝔭 s => congrArg _ ?_
    have : (𝔭.asIdeal.absNorm : ℂ) ^ (-s) = √𝔭.asIdeal.absNorm * (𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by simp), Complex.ofReal_natCast, ← Complex.cpow_add _ _ (mod_cast (one_lt_norm 𝔭).ne_bot)]
      simp
    rw [this, ← eval_map_algebraMap, algebraMap_int_eq, fac]
    generalize (𝔭.asIdeal.absNorm : ℂ) ^ (-(s + 1 / 2)) = x
    simp; ring
  · intro ne 𝔭 𝔮 g g' a a' n n'
    have f (𝔭) := (Calculus.ideals k).isFrobAt_frobAt (t 𝔭)
    have := link ne _ _ (((hρ g n).trace (f 𝔭)).trans_ne (mod_cast a)) (((hρ g' n').trace (f 𝔮)).trans_ne (mod_cast a'))
    refine ⟨_, .trans ?_ (this.trans (sq _))⟩
    rw [(hρ g n).trace (f 𝔭), (hρ g' n').trace (f 𝔮), (hρ g n).det (f 𝔭), (hρ g' n').det (f 𝔮)]
    simp [normOf, norm]

theorem holds : Holds E where
  good := eventually_good E
  good_iff := ⟨exists_model, fun ⟨_, m⟩ => (of_model m).1⟩
  solutions m := by rw [(of_model m).2, sub_sub_cancel]; rfl
  factor_eq := factor_good
  hasse g := ⟨trace_sq_le g, trace_eq_cos g⟩
  riemann := by
    obtain ⟨-, -, -, ⟨F, L⟩, -⟩ := of_prime c purity law E e 2
    have re (s : ℂ) : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    refine ⟨fun s => F (s - 1 / 2), fun s l => ?_, L.holomorphic.comp (by fun_prop) fun s l => by simpa using l,
      fun s l z => by linarith [re s, L.riemann _ (by linarith [re s]) z], by simpa only [add_sub_cancel_right]⟩
    have : Northcott fun 𝔭 : HeightOneSpectrum (𝓞 K) => 𝔭.asIdeal.absNorm := ⟨finite_norm_le⟩
    obtain ⟨t, ht⟩ := exists_transport E e
    obtain ⟨a, sum, prod⟩ := hasProd_of_hasse (s := s) (P := EllipticCurves.factor E) one_lt_norm (fun 𝔭 => by
      obtain ⟨u, v, hu, hv, -, e⟩ := exists_roots E 𝔭
      refine ⟨_, _, ?_, ?_, e⟩ <;> rw [norm_mul, Complex.norm_of_nonneg (by positivity)] <;> exact mul_le_of_le_one_right (by positivity) ‹_›) (by linarith)
      (((Statement.Hecke.summable_ideals k (σ := s.re - 1 / 2) (by linarith)).comp_injective (i := fun 𝔭 => (t 𝔭).asIdeal)
        fun _ _ h => t.injective (HeightOneSpectrum.ext h)).congr fun 𝔭 => by simp only [Function.comp, (ht 𝔭).1])
    replace sum : LSeriesHasSum ((↑) ∘ E.LFunction) s a := by
      simpa only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, card_residue] using sum
    refine ⟨sum.LSeriesSummable, (HasProd.unique ?_ prod).trans sum.LSeries_eq.symm⟩
    simpa only [sub_add_cancel, pow_zero, div_one] using L.hasProd (s - 1 / 2) (by linarith [re s])
  satoTate := by
    obtain ⟨d, l, h, -⟩ := of_prime c purity law E e 2
    interval_cases d
    exacts [.inl (h _ moments_semicircle), .inr (.inl (h _ moments_uniform)), .inr (.inr (h _ moments_mixed))]
  generic := fun ⟨𝔭, 𝔮, g, g', a, a', no⟩ => by_contra fun H => no <| isSquare_of_padic <| by
    have out (𝔭 : HeightOneSpectrum (𝓞 K)) : ∀ᶠ ℓ : ℕ in atTop, ℓ.Prime → (ℓ : 𝓞 K) ∉ 𝔭.asIdeal := by
      obtain ⟨p, hp, m⟩ := exists_prime_mem 𝔭
      filter_upwards [eventually_ne_atTop p] with ℓ ne hℓ m'
      obtain ⟨x, y, e⟩ := ((Nat.coprime_primes hℓ hp).2 ne).cast (R := 𝓞 K)
      exact 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ m') (Ideal.mul_mem_left _ _ m))
    filter_upwards [out 𝔭, out 𝔮] with ℓ n n' hℓ
    obtain ⟨d, -, h, -, sq⟩ := of_prime c purity law E e ℓ
    exact sq (by rintro rfl; exact H (h _ moments_semicircle)) 𝔭 𝔮 g g' a a' (n hℓ.out) (n' hℓ.out)

end GaussianFoundations.SlidingFunctions.Elliptic
