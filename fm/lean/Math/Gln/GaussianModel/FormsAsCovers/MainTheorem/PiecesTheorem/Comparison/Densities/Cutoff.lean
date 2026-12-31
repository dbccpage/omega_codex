import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.CoarseDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Density
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.CutoffsOnFactors

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer

section
open FormsAsCovers.Period Filter Topology NumberField MeasureTheory
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open GaussianFoundations.Ideles (Place pnorm)
open RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open FormsAsCovers.Language (Rich)
open FormsAsCovers.Tests.Cox (IsomorphismClass)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]
  [Module ℝ G] [NeZero r] [Algebra ℚ R] {P F ι : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {K : Cox 𝔸 P} {z z' : G} {O : Over 𝒜} {A : Rich (O.axes 𝔸)} {V : IsomorphismClass (O.axes 𝔸) R}
  {𝓑 : Boxes F Y ι} {𝒯 : AddSubmonoid (Y → ℝ)} {reg : RegularFrom 𝔸 0} {ψ g ρ : Y → ℝ} {ξ s : ℝ}

variable (𝒯 ρ ξ s) in
structure IsTimes (T : Sheaves P) (Z : P → ℝ) (band : (Y → ℝ) → P → ℝ) (δ δ₀ : T.Ob → ℝ) : Prop where
  left : ∃ a, T.IsTest (T.LiesOn Z) a δ
  right : ∃ a, T.IsTest (T.LiesOn Z) a δ₀
  near : ∀ ε > 0, ∃ η > 0, ∀ x, ∀ φ ∈ 𝒯, Window η x φ → Window ξ s φ → ∃ c e, (∀ y, φ y ≠ 0 → |ρ y - c| ≤ ε) ∧ T.IsTest (T.LiesOn Z) ε e ∧
    ∀ M, T.LiesOn Z M → T.LiesOn (band φ) M → δ M = c * δ₀ M + e M

set_option maxHeartbeats 800000 in
theorem System.has_mul (X : System K z z' A V 𝓑 𝒯) {J δ δ₀ band} (h : IsTimes 𝒯 ρ ξ s (K.sheaves reg R) (X.fibre J).special band δ δ₀) (bands : ∀ φ ∈ 𝒯, K.ord (X.band φ) = band φ)
    (cg : Continuous g) (cρ : Continuous ρ) (dense : ∀ φ ∈ 𝒯, Window ξ s φ → X.Has reg J φ δ₀ (∫ y, φ y * g y)) (m : ψ ∈ 𝒯) (w : Window ξ s ψ) :
    X.Has reg J ψ δ (∫ y, ψ y * (ρ y * g y)) := by
  obtain ⟨⟨a, test⟩, ⟨a₀, test₀⟩, near⟩ := h
  choose! y mem tail using fun ψ => X.tail (ψ := ψ)
  choose! σ rep _ using fun ψ (m : ψ ∈ 𝒯) => (X.seq J (mem ψ m)).exists_rep reg X.nef (tail ψ m J).1 (tail ψ m J).2
  obtain ⟨⟨c, pos, grows⟩, C, C0, dist⟩ := And.intro ((X.spot (𝓑.prime J)).exists_mass V A) (X.exists_dist reg (𝓑.prime J))
  obtain ⟨v, mean⟩ : ∃ v : (Y → ℝ) → (IsomorphismClass 𝔸 R → ℝ) → ℝ, ∀ {ψ a δ}, ψ ∈ 𝒯 → (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn (X.fibre J).special) a δ →
      HasMean (T := K.sheaves reg R) deep depth (σ ψ) δ (v ψ δ) := ⟨fun ψ δ => limUnder deep fun i => tot (σ ψ i) δ / depth i, fun m test =>
    tendsto_nhds_limUnder (((X.seq J (mem _ m)).exists_mean (grows _ (X.eq J)) pos test (rep _ m)).imp fun _ => And.left)⟩
  have has {ψ a δ} (m) (test : (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn (X.fibre J).special) a δ) : X.Has reg J ψ δ (v ψ δ) := ⟨_, mem ψ m, _, rep ψ m, @mean ψ a δ m test⟩
  replace dist {φ ψ a δ v v'} (p : φ ∈ 𝒯) (q : ψ ∈ 𝒯) (l : φ ≤ ψ) := @dist J φ ψ a δ v v' rfl p q (𝓑.of_le J (X.supply.profile p) (X.supply.profile q) l)
  have unique {ψ a δ x} (m : ψ ∈ 𝒯) (test : (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn (X.fibre J).special) a δ)
      (k : X.Has reg J ψ δ x) : v ψ δ = x := by simpa [sub_eq_zero] using dist (a := a) m m le_rfl test (has m test) k
  have add {φ ψ a δ} (p : φ ∈ 𝒯) (q : ψ ∈ 𝒯) (test) := unique (a := a) (δ := δ) (add_mem p q) test ((has p test).add (has q test))
  obtain ⟨ν, radon, eq⟩ := X.supply.exists_radon (t := (v · δ)) (fun _ p _ q => add p q test) fun k compact => ⟨a * C * volume.real k, fun φ p ψ q sub ε _ le => by
    have := test.nonneg
    have l : ∫ x, (ψ - φ) x ≤ ∫ x, k.indicator (fun _ => ε) x := integral_mono ((X.supply.profile q).integrable.sub (X.supply.profile p).integrable)
      ((integrable_indicator_iff compact.measurableSet).2 (integrableOn_const compact.measure_ne_top)) <| Set.le_indicator (fun x _ => sub_le_iff_le_add'.2 (le x).2)
        fun x o => by simpa [Function.support_subset_iff'.1 sub x o] using (X.supply.profile p).1 x
    rw [integral_sub' (X.supply.profile q).integrable (X.supply.profile p).integrable, integral_indicator_const _ compact.measurableSet] at l
    grw [abs_sub_comm, dist p q (le · |>.1) test (has p test) (has q test), l, smul_eq_mul, ← mul_assoc]⟩
  refine (congrArg _ ((eq ψ m).symm.trans (sub_eq_zero.1 (radon_zero X.supply (radon.sub (isRadon_integral (cρ.mul cg))) w fun ε p => ?_)))).mp (has m test)
  obtain ⟨M, big⟩ := (isCompact_abs_pos_sub_le ξ s).exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt p (C + M)
  refine (near γ γ0).imp fun η => .imp_right fun near x φ m narrow w => ?_
  obtain ⟨c, e, close, norm, same⟩ := near x φ m narrow w
  have split : v φ δ = c * v φ δ₀ + v φ e := tendsto_nhds_unique ((X.seq J (mem φ m)).hasMean X.nef (X.seq J (mem φ m)) (tail φ m J).1 (tail φ m J).1 (tail φ m J).2 test
    ((test₀.smul c).add norm) (fun p N N' k => by
      have on := (Fibre.pairs (reg := reg) (tail φ m J).1 (tail φ m J).1).right k
      obtain ⟨_, -, -, rfl, rfl⟩ := k
      exact same _ on.1 (bands φ m ▸ on.2)) (rep φ m) (rep φ m) (mean m test))
    ((((mean m test₀).const_mul c).add (mean m norm)).congr fun _ => by rw [map_add, map_smul, add_div, smul_eq_mul, mul_div])
  have first := dist (zero_mem 𝒯) m w.1.1 norm (has (zero_mem 𝒯) norm) (has m norm)
  have second := integral_near (g := fun y => ρ y * g y - c * g y) (c := γ * M) w.1 (by fun_prop) fun y z => by
    grw [← sub_mul, abs_mul, close y z, ← Real.norm_eq_abs, big y (w.near z).le]
  simp only [mul_sub] at second
  rw [integral_sub (w.1.integrable_mul (by fun_prop)) (w.1.integrable_mul (by fun_prop))] at second
  simp only [mul_left_comm _ c, integral_const_mul] at second
  simp only [show v 0 e = 0 by simpa using add (zero_mem 𝒯) (zero_mem 𝒯) norm, Pi.zero_apply, integral_zero] at first
  replace small := mul_le_mul_of_nonneg_right small.le (integral_nonneg (μ := volume) w.1.1)
  rw [unique m test₀ (dense φ m w)] at split
  change |ν φ - ∫ y, φ y * (ρ y * g y)| ≤ _
  exact abs_le.2 (by constructor <;> linarith only [abs_le.1 first, abs_le.1 second, small, split, eq φ m])

end

open FormsAsCovers.Period FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Tests (Cox RegularFrom)
open Grand (HasField Fld frank Arith thetaCode Chain)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)
open GaussianFoundations.Integers (Realisation)
open RamanujanBound (Axes BigLength)
open FormsAsCovers.Cover.GraphMeasures (turn)
open scoped ContDiff

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {Y : Flow} {ψ : Y → ℝ}

structure AreNarrow (U : (Y → ℝ) → ℝ → ℝ) : Prop where
  plateau {ψ : Y → ℝ} : Profile ψ → IsPlateau ψ (U ψ)
  narrow : ∀ ε > 0, ∃ η > 0, ∀ ⦃x ψ⦄, Window η x ψ → ∀ t, U ψ t ≠ 0 → |t - x| < ε

theorem exists_width (c : Continuous ψ) (ne : ψ ≠ 0) : ∃ w > 0, ∀ ⦃η x⦄, Window η x ψ → w < η := by
  obtain ⟨y, n⟩ := Function.ne_iff.1 ne
  obtain ⟨t, pos, m⟩ := ((frequently_gt_nhds 0).and_eventually ((Continuous.tendsto' (f := fun t => ψ (Y.real t * y)) (c.comp (Y.continuous_real.mul_const y)) 0 (ψ y)
    (by simp)).eventually_ne n)).exists
  refine ⟨_, half_pos pos, fun η x w => ?_⟩
  have := w.near m; rw [Flow.pos_mul, Flow.pos_real] at this
  linarith [abs_lt.1 this, abs_lt.1 (w.near n)]

theorem exists_narrow {W} (c : Continuous ψ) (ne : ψ ≠ 0) (h : IsPlateau ψ W) : ∃ U, AreNarrow U ∧ U ψ = W := by
  classical
  have each (φ : Y → ℝ) (p : Profile φ) : ∃ W, IsPlateau φ W ∧ ∀ ⦃η x⦄, Window η x φ → ∀ t, W t ≠ 0 → |t - x| < 2 * η := by
    obtain ⟨W, smooth, compact, pos, le, on⟩ := exists_plateau p
    obtain ⟨w, w0, wide⟩ : ∃ w > 0, φ ≠ 0 → ∀ ⦃η x⦄, Window η x φ → w < η := (em (φ = 0)).elim (⟨1, one_pos, absurd ·⟩) fun n => (exists_width p.2 n).imp fun _ => .imp_right fun k _ => k
    obtain ⟨χ, fine, range, support, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (Metric.isOpen_thickening (δ := w) (E := Y.pos '' φ.support)) isClosed_closure
      (Metric.closure_subset_thickening w0 _)
    have χ0 (t) := (range ⟨t, rfl⟩).1
    refine ⟨W * χ, ⟨smooth.mul fine, compact.mul_right, mul_nonneg pos χ0, fun y => (em (φ y = 0)).elim (·.trans_le (mul_nonneg (pos _) (χ0 _))) fun n => (le y).trans_eq
      (by simp [(one _).1 (subset_closure ⟨y, n, rfl⟩)]), fun s w => ⟨⟨fun _ => mul_nonneg (pos _) (χ0 _), (smooth.mul fine).continuous.comp Y.continuous_pos,
        (on s w).1.3.mul_right (f' := χ ∘ Y.pos)⟩, ((on s w).near <| left_ne_zero_of_mul ·)⟩⟩, fun η x k t n => ?_⟩
    obtain ⟨_, ⟨y, m, rfl⟩, (l : |t - Y.pos y| < w)⟩ := Metric.mem_thickening_iff.1 (support.le (right_ne_zero_of_mul n))
    linarith [abs_sub_le t (Y.pos y) x, k.near m, wide (Function.ne_iff.2 ⟨y, m⟩) k]
  choose! U plateau narrow using each
  obtain ⟨w, w0, wide⟩ := exists_width c ne
  refine ⟨Function.update U ψ W, ⟨fun {φ} p => by obtain rfl | n := eq_or_ne φ ψ <;> simp [*], fun ε pos => ⟨min (ε / 2) w, by positivity, fun x φ k t n => ?_⟩⟩, by simp⟩
  rw [Function.update_of_ne fun e => (wide (e ▸ k)).not_ge inf_le_right] at n
  linarith [narrow φ k.1 k t n, min_le_left (ε / 2) w]

set_option maxHeartbeats 800000 in
theorem eventually_isTimes {P : Type} [Divisors P] {c : P → Grand.Chain (Graph.base n)} [HasPlainBands c] {l : List ((P → Pair n) × ℂ)} (family : ∀ x ∈ l, IsFamily x.1 ∧ ∀ p, (x.1 p).det = c p)
    (chains : IsChains c) (rank : 2 ≤ frank n) {φ} (tame : Tests.Cusp.IsTame N φ) {s ρ}
    (cut : IsCutoff s ρ) {𝒯 : AddSubmonoid (Y → ℝ)} [Countable 𝒯] (supply : IsDenseProfileMonoid 𝒯) {U} (h : AreNarrow (Y := Y) U) (M d : ℕ) [NeZero d] {𝔭 : Place (Fld n)} (good : ↑N ∉ 𝔭.asIdeal) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (fun _ => True) a χ → letI Z := Summit.Cover.special c 𝔭
      IsTimes 𝒯 (fun y => ρ (Y.pos y) ^ l.length) (1 / 32) s T Z (fun ψ => plain c fun σ => M * turn (Graph.base n) (U ψ) σ) (weightTestProduct N φ l Z ρ T χ) (factorTestProduct N φ l Z s T χ) := by
  obtain ⟨θ, defn⟩ : ∃ θ : (Y → ℝ) → Y → ℝ, ∀ ψ, θ ψ = fun y => M * turn (Graph.base n) (U ψ) (-Y.pos y) := ⟨_, fun _ => rfl⟩
  have trace (ψ) : Plain.trace (θ ψ) = fun σ => M * turn (Graph.base n) (U ψ) σ := by ext; simp [Plain.trace, defn]
  have smooth (ψ) (m : ψ ∈ 𝒯) := (h.plateau (supply.profile m)).1; have compact (ψ) (m : ψ ∈ 𝒯) := (h.plateau (supply.profile m)).2.1
  have nonneg (ψ) (m : ψ ∈ 𝒯) := (h.plateau (supply.profile m)).2.2.1
  obtain ⟨𝒯₀, sub, few, mem⟩ := exists_submonoid ((Plain.smooth Y).toAddSubmonoid ⊓ .nonneg _) (θ ∘ Subtype.val : 𝒯 → _) fun ψ => by
    have := smooth _ ψ.2
    refine ⟨⟨?_, ?_⟩, fun y => (mul_nonneg M.cast_nonneg (mul_nonneg (by positivity) (nonneg _ ψ.2 _))).trans (congrFun (defn ψ) y).ge⟩ <;> rw [Function.comp, trace]
    exacts [by unfold turn; fun_prop, .mul_left (f := fun _ => (M : ℝ)) (.mul_left (f := fun σ => Grand.fdeg (Graph.base n) * Real.exp σ) ((compact _ ψ.2).comp_homeomorph (.neg ℝ)))]
  replace mem {ψ} (m : ψ ∈ 𝒯) : θ ψ ∈ 𝒯₀ := mem ⟨ψ, m⟩
  obtain ⟨D, bands, e₁, e₂, plain⟩ := exists_base (𝒯 := 𝒯₀) chains fun m => sub m
  have factor (x) (m : x ∈ l) : IsFactor (n := n) N D (Ideal.finite_factors (I := .span {(N : 𝓞 (Fld n))}) (by simp [NeZero.ne])).toFinset x.1 := by
    obtain rfl := funext (family x m).2
    exact isFactor_plain (n := n) (family x m).1 rank (fun 𝔭 => mt fun m => by simpa using m) ⟨e₁, e₂⟩ plain
  have special : D.special 𝔭 = Summit.Cover.special c 𝔭 := congr($e₁ 𝔭 ⊓ $e₂ 𝔭)
  obtain ⟨loc, near⟩ := isNear_list (d := d) (𝔭 := 𝔭) tame (by simpa using good) cut factor
  have loc' : IsLocal (D.special 𝔭) d (factorTestProduct N φ l (D.special 𝔭) s) := by apply isLocal_tests_of_isFactor (h := factor) <;> first | exact tame | simpa using good
  filter_upwards [near, loc.bound, loc'.bound] with T ⟨E, near⟩ ⟨_, one⟩ ⟨_, two⟩ a χ test
  rw [special] at one two
  refine ⟨⟨_, one (test.mono fun _ _ => trivial)⟩, ⟨_, two (test.mono fun _ _ => trivial)⟩, fun ε pos => ?_⟩
  obtain ⟨γ, γ0, small⟩ := exists_pos_mul_lt pos (|E * a| + 1)
  obtain ⟨e, e0, lt⟩ := exists_rat_btwn γ0
  replace small := (mul_le_mul_of_nonneg_left lt.le (by positivity)).trans small.le
  obtain ⟨C, bound⟩ := cut.1.continuous.bounded_above_of_compact_support cut.compact
  obtain ⟨δ, δ0, uniform⟩ := Metric.uniformContinuous_iff.1 ((CompactSpace.uniformContinuous_of_continuous (α := Set.Icc (-C) C) (f := fun x => (x.1, x.1 ^ l.length)) (by fun_prop)).comp
    ((cut.compact.uniformContinuous_of_continuous cut.1.continuous).subtype_mk fun x => abs_le.1 (bound x))) e e0
  refine (h.narrow _ (half_pos δ0)).imp fun η => .imp_right fun narrow x₀ ψ m v w => ?_
  obtain ⟨x, close⟩ := exists_rat_near x₀ (half_pos δ0)
  have key {t} (near : |t - x₀| ≤ δ / 2) : |ρ t - ρ x| ≤ e ∧ |ρ t ^ l.length - ρ x ^ l.length| ≤ e :=
    max_le_iff.1 (uniform (a := t) (b := x) ((abs_sub_le t x₀ x).trans_lt (by linarith))).le
  obtain ⟨t, norm, same⟩ := near x e ⟨θ ψ, mem m⟩ e0 (by
    simp only [defn, turn, neg_neg, ← mul_assoc]
    exact ((h.plateau w.1).2.2.2.2 s w).mul (by have := Y.continuous_pos; fun_prop) fun _ => by positivity)
    (fun y i => And.left <| key (closure_minimal (s := (θ ψ).support) (fun y (z : θ ψ y ≠ 0) => (narrow v _ fun e => z (by simp [defn, turn, e])).le) (isCompact_abs_pos_sub_le (δ / 2) x₀).isClosed i)) (test.mono fun _ _ => trivial)
  rw [special] at norm same; rw [bands, trace] at same
  exact ⟨ρ x ^ l.length, t, fun y n => (And.right <| key (narrow v _ (((w.1.1 y).lt_of_ne' n).trans_le ((h.plateau w.1).2.2.2.1 y)).ne').le).trans (by nlinarith [abs_nonneg (E * a)]),
    norm.of_le (by nlinarith [le_abs_self (E * a)]), same⟩

end FormsAsCovers.Summit.Fibres.Finer
