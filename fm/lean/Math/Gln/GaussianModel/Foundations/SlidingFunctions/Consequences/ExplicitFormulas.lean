import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.MaximumPrinciple
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Zeros Integers
open Motives (Onto Frobenii)
open scoped ContDiff
variable {Z Z' : Flow} {θ : ℕ → Z}

instance : Riemann := Zeros.riemann Main.riemann

def HasFormula (θ : ℕ → Z) (φ : Z → ℂ) (z : ℝ → ℕ) : Prop :=
  ∃ a, Zeta.Obeys a ‖φ 1‖ (∫ g, φ g ∂haar Z) z ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = φ (θ p ^ j)

def HaveFormulas (θ : ℕ → Z) {ι : Type} [Fintype ι] (φ : ι → Z → ℂ) : Prop := ∃ z : ι → ℝ → ℕ, (∀ i, HasFormula θ (φ i) (z i)) ∧
  ∀ (f : ι → ℝ → ℂ) (B : ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i)) → Continuous B → HasCompactSupport B →
    (∀ x, ∑ i, (f i (Z.pos x) * φ i x).re ∈ Icc 0 (B (Z.pos x))) → ∑ i, (f i 0 * φ i 1).re = 0 →
      ∑ i, ∑' t, z i t * (transform (f i) t).re ≤ (∫ ξ, B ξ) + ∫ ξ, Real.exp ξ * B ξ

theorem haveFormulas_of_spectrum {𝓔 : Energy Z} {κ N} {S : Spectrum Z} (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral)
    (frob : Zeros.Frobenius κ N θ) {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas θ fun i => (σ i).char := by
  choose J _ ρ irr sum using fun i => (σ i).char_eq_sum
  have mem (i j) : (ρ i j).char ∈ Irr Z := ⟨_, irr i j, rfl⟩
  choose a z o zeros terms using fun i => exists_obeys h G int frob (σ i) (mem i) (sum i)
  refine ⟨z, fun i => ⟨a i, by simpa using o i, eventually_atTop.2 ⟨N, fun p l prime => terms i p prime l⟩⟩, fun f B s c k le one => ?_⟩
  have test (x : Σ i, J i) := flowTestFunctions.re_mem (s x.1).1 (s x.1).2 (ρ x.1 x.2).char_mem
  let τ : flowTestFunctions Z →+ ℝ := .mk' (fun A => 2 * S.τ A) fun A B => by rw [← mul_add, ← S.isTrace.add A.2 B.2]; rfl
  let A : flowTestFunctions Z := ∑ x, ⟨_, test x⟩
  have e (x) : A.1 x = ∑ i, (f i (Z.pos x) * (σ i).char x).re := by
    simp only [A, Submodule.coe_sum, Finset.sum_apply, Fintype.sum_sigma, sum, Finset.mul_sum, Complex.re_sum]
  have b := IsBdd.of_continuous (c.comp' Z.continuous_pos) (hasCompactSupport_comp_pos k)
  have hi : A.1 ≤ fun x => B (Z.pos x) := fun x => e x ▸ (le x).2
  convert (maximum_principle G A.2 (fun x => e x ▸ (le x).1) (by rwa [e, Z.pos_one])).trans
    (add_le_add (mass_mono (flowTestFunctions.isBdd A.2) b hi) (comass_mono (flowTestFunctions.isBdd A.2) b hi)) using 1
  · refine Eq.trans ?_ (map_sum τ _ _).symm
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zeros, Finset.sum_mul]
    exact (hasSum_sum fun j _ => hasSum_character S (mem i j) (s i).1 (s i).2).tsum_eq
  · exact congr($(integral_comp_pos B) + $(integral_comp_pos fun ξ => Real.exp ξ * B ξ)).symm

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes}

theorem haveFormulas_of_cover [Integers.Large L] (N : Cover Θ Z) (lie : Z.Lie)
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = Real.log p → IsConj u (θ p))
    {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas θ fun i => (σ i).char := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := R.curve.hasZeros Main.riemann
  obtain ⟨κ, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (R.arithmetic lie)
  obtain ⟨p₀, Fr, pos, orbit, likely, -⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
  have same {x y : Z} (c : IsConj x y) : Z.pos y = Z.pos x := by obtain ⟨g, rfl⟩ := isConj_iff.1 c; simp
  obtain ⟨n, conj⟩ := eventually_atTop.1 <| (Motives.eventually_primes_iff (Q := fun p => IsConj (Fr p) (θ p))).1 <| by
    filter_upwards [h, (likely_iff.1 likely).eventually_lt_const one_pos] with p h l
    have : ∃ᵐ v ∂placesOver Θ.primes p, ∃ u ∈ N.act.periods v, IsConj (Fr p) u := fun a => l.ne ((measure_congr (ae_eq_univ.2 a)).trans measure_univ)
    obtain ⟨v, ⟨u, m, k⟩, h⟩ := (this.and_eventually h).exists
    exact k.trans (h u m ((same k).trans (pos p)))
  refine haveFormulas_of_spectrum (N := max p₀ n) s.crosses s.gives s.integral (fun p prime l => ?_) σ
  obtain ⟨v, e, -⟩ := orbit p prime (le_of_max_le_left l)
  have c := conj p (le_of_max_le_right l) prime
  have stab : R.curve.periods (R.curve.place v.place) = _ := v.stab_eq
  refine ⟨(same c).trans (pos p), fun j q => ?_⟩
  rw [← (c.pow j).conjugatesOf_eq, ← pos, ← e]
  exact s.frobenius v.pos (stab ▸ Cross.orbits_point (R.curve.place v.place) (stab ▸ Z.hasLength_zpowers v.pos)) q

variable (G : Ground Θ F) (E : Extension Θ F Z)

theorem eventually_period {q : Onto Z Z'} {lie} {N : Cover Θ Z'} (b : ((G.old E).curve q lie).BelongsTo N) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z'.pos u = Real.log p → u = q (E.θ (p, v)) := by
  filter_upwards [((G.old E).curve q lie).eventually_good] with p good
  filter_upwards [b.periods p good] with v e u m pos
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (e.subset m)
  obtain rfl : i = 1 := by simpa [Motives.Curve.pos_frob, (log_prime_pos p).ne'] using pos
  simp [Motives.Tower.frob_curve]

theorem eventually_isConj (q : Onto Z Z') (lie : Z'.Lie) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, IsConj (q ((G.tower E).cls p)) (q (E.θ (p, v))) := by
  filter_upwards [((G.old E).curve q lie).eventually_good] with p good
  have closed (x : Z') : IsClosed (conjugatesOf x) := by
    convert (Z'.isCompact_ker.image (f := fun g => g * x * g⁻¹) (by fun_prop)).isClosed
    refine Set.ext fun y => isConj_iff.trans ⟨fun ⟨g, e⟩ => ⟨Z'.phase g, Z'.pos_phase g, ?_⟩, fun ⟨g, e⟩ => ⟨g, e.2⟩⟩
    simp only [← e, Z'.phase_apply, Z'.real_comm _ g, mul_assoc g, Z'.real_comm _ x]; group
  have m := ((closed (q ((G.tower E).cls p))).preimage q.hom.continuous).measurableSet
  refine (mem_ae_iff_prob_eq_one (m.preimage (E.measurable_θ.comp measurable_prodMk_left))).2 (((G.tower E).law p m fun z m u i => ?_).trans ?_)
  · simpa [((G.old E).good_iff q lie p).1 good u i] using m
  · exact (congrArg volume (sep_eq_self_iff_mem_true.2 fun g _ => q.hom.toMonoidHom.map_isConj (isConj_iff.2 ⟨g, rfl⟩))).trans
      (by simp [unitBand, Z.volume_preimage_pos])

def cls (p : ℕ) : Z := if h : p.Prime then (G.tower E).cls ⟨p, h⟩ else 1

theorem cls_prime (p : Nat.Primes) : cls G E p = (G.tower E).cls p := dite_eq_left p.2

theorem exists_lie {ι : Type} [Fintype ι] (σ : ι → URep Z) : ∃ (Z' : Flow) (q : Onto Z Z'), Z'.Lie ∧ (∀ t, q (Z.real t) = Z'.real t) ∧
    ∀ i, ∃ ρ : URep Z', (σ i).char = ρ.char ∘ q := by
  classical
  let f := (Matrix.blockDiagonal'RingHom _ ℂ).toMonoidHom.comp (.pi fun i => (σ i).hom)
  obtain ⟨Z', q, -, lie, -, ker, real⟩ := Onto.exists_lie (⟨f.codRestrict (Matrix.unitaryGroup _ ℂ) fun z => Matrix.mem_unitaryGroup_iff.2 (by
    rw [show star (f z) = f z⁻¹ from (Matrix.blockDiagonal'_conjTranspose _).trans (congrArg _ (funext fun i => (σ i).conjTranspose_hom z)), ← map_mul]; simp),
    (Continuous.matrix_blockDiagonal' (continuous_pi fun i => (σ i).continuous)).subtype_mk _⟩ : Z →ₜ* _) Motives.Local.noSmall_unitary
  refine ⟨Z', q, lie, real, fun i => ?_⟩
  let ρ := (Units.coeHom _).comp (q.hom.toMonoidHom.liftOfSurjective q.surjective ⟨(σ i).hom.toHomUnits, fun u m => Units.ext <|
    congrFun (Matrix.blockDiagonal'_injective ((congrArg Subtype.val ((ker u).1 m).2).trans Matrix.blockDiagonal'_one.symm)) i⟩)
  have e (z) : ρ (q z) = (σ i).hom z := congrArg Units.val (q.hom.toMonoidHom.liftOfRightInverse_comp_apply ..)
  refine ⟨⟨_, ρ, q.isOpenQuotientMap.continuous_comp_iff.1 ((σ i).continuous.congr fun z => (e z).symm),
    q.surjective.forall.2 fun z => by rw [← map_inv, e, e, URep.unitary], fun t => by rw [← real, e, URep.real]⟩, funext fun z => congrArg Matrix.trace (e z).symm⟩

theorem haveFormulas {ι : Type} [Fintype ι] (σ : ι → URep Z) : HaveFormulas (cls G E) fun i => (σ i).char := by
  obtain ⟨Z', q, lie, real, h⟩ := exists_lie σ
  choose ρ e using h
  obtain ⟨N, b, -⟩ := G.belongsTo E q lie
  have := G.large
  obtain ⟨z, formula, max⟩ := haveFormulas_of_cover (θ := q ∘ cls G E) N lie (by
    filter_upwards [eventually_period G E b, eventually_isConj G E q lie] with p h k
    filter_upwards [h, k] with v h k u m e
    rw [h u m e, Function.comp, cls_prime]; exact k.symm) ρ
  refine ⟨z, fun i => (formula i).imp fun a h => ?_, fun f B s c k le one =>
    max f B s c k (q.surjective.forall.2 (by simpa only [e, q.pos_hom, Function.comp] using le)) (by simpa only [e, Function.comp, map_one] using one)⟩
  have mean {Z : Flow} (σ : URep Z) : ∫ g, σ.char g ∂haar Z = ∫ z, (Icc 0 1).indicator 1 (Z.pos z) * σ.char z := by
    simp [integral_pos_mul _ (c := σ.char), integral_indicator]
  have m := Flow.Hom.measurePreserving ⟨q.hom, q.surjective, q.pos_hom, real⟩
  rw [mean, ← m.map_eq, integral_map (f := fun z => (Icc 0 1).indicator 1 (Z'.pos z) * (ρ i).char z) m.aemeasurable
    (((measurable_one.indicator measurableSet_Icc).comp Z'.measurable_pos).fun_mul (ρ i).continuous_char.measurable).aestronglyMeasurable] at h
  rw [mean]; simp only [e, Function.comp, map_one, map_pow, Flow.Hom.pos_map] at h ⊢; exact h

end GaussianFoundations.SlidingFunctions.Consequences
