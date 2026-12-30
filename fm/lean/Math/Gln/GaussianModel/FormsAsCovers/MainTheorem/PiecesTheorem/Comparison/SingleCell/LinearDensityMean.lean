import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.TiledModulesAgree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SubquotientRounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}
local notation "𝐭" => twists Φ z z'
variable {k ι ι' : Type} [Field k] [NumberField k] {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes k W ι'} {𝒯} {𝓡} {ψ : W → ℝ} {m : ι → ℕ} {u : ℝ × ℝ} {s : ℝ} (C : Finer.Cover K α A 𝓡 𝓑 𝒯)
  (D : Summit.Generic.Scale ι (Y.all.rich H)) (j : ι') (ξ σ : ℝ) (𝒮 : Submodule ℝ (W → ℝ))
variable {D ξ σ}

variable (D ξ σ) in
def HasLinear (cut : W → ℝ) (lin : (Deg H → ℝ) →ₗ[ℝ] W → ℝ) : Prop := letI T := (Y.all.cox H).sheaves (Y.all.rich H).regular K
  letI Z := (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg ⊓ (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg'
  (∀ χ, lin χ ∈ 𝒮) ∧ ∃ a δ, T.IsTest (T.LiesOn Z) a δ ∧ (∀ i (Q : (Y.all.axes H).Mod K), (D.κ i).Has (D.h i) Q → T.LiesOn Z (Tests.Cox.ob Q) → D.t Q = δ (Tests.Cox.ob Q)) ∧
    ∃ g : _ → W → ℝ, (∀ V tied, g V ∈ 𝒮 ∧ ∀ φ ∈ 𝒯, Period.Window ξ σ φ → (C.system (V := V) tied).Has (Y.all.rich H).regular j φ δ (∫ y, φ y * (cut * g V) y)) ∧
      ∀ φ ∈ 𝒯, Period.Window ξ σ φ → ∀ ⦃h ν⦄, IsAmple A h → Tendsto ν (𝓝[>] 0) (𝓝 0) → ∀ μ : ℝ, ∀ ε > 0, ∀ᶠ p : ℕ in atTop,
        ∀ ⦃V⦄, IsLight A 𝓡 (sections α) (h + (4 * p) • y) (μ * p) V ν → |(∫ y, φ y * g (Tests.Cox.ob V) y) - ∫ y, φ y * lin (coarse V).out.obj.chi y| ≤ ε

variable (𝒯 ψ) in
def IsSpanned (cut : W → ℝ) (μ : (W → ℝ) → ℝ) : Prop := (∀ (t : ℝ) g, μ (t • g) = t * μ g) ∧
  ∃ c : {φ // φ ∈ (𝒯 : AddSubmonoid (W → ℝ)) ∧ φ ≤ ψ} →₀ ℝ, ∀ g ∈ 𝒮, μ (cut * g) = ∑ φ ∈ c.support, c φ * ∫ y, φ.1 y * g y

open MeasureTheory FormsAsCovers.Period in
theorem eq_zero_of_moments {g : W → ℝ} (k : IsDenseProfileMonoid 𝒯) (h : Profile ψ) (cont : Continuous g) (null : ∀ φ ∈ 𝒯, φ ≤ ψ → ∫ y, φ y * g y = 0) : Set.EqOn g 0 (tsupport ψ) := by
  have half {g : W → ℝ} (cont : Continuous g) (null : ∀ φ ∈ 𝒯, φ ≤ ψ → ∫ y, φ y * g y = 0) (y) (m : ψ y ≠ 0) : g y ≤ 0 := le_of_not_gt fun pos => by
    have prof : Profile fun y => min (ψ y) (max (g y) 0) := ⟨fun y => le_min (h.1 y) le_sup_right, h.2.min (cont.max continuous_const), h.3.mono fun y => mt fun e => by simp [e]⟩
    have heavy := prof.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := y) prof.3 prof.1 (lt_min ((h.1 y).lt_of_ne' m) (lt_max_of_lt_left pos)).ne'
    obtain ⟨φ, mem, le, near⟩ := exists_supplied k prof (half_pos heavy)
    have p := k.profile mem
    have on (y) (n : φ y ≠ 0) : 0 < φ y * g y := have z := (p.1 y).lt_of_ne' n; mul_pos z (by simpa using z.trans_le ((le y).trans inf_le_right))
    obtain ⟨y, n⟩ : ∃ y, φ y ≠ 0 := not_forall.1 fun e => by simp only [e, integral_zero] at near; linarith
    exact ((p.2.mul cont).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) p.3.mul_right (fun y => (em (φ y = 0)).elim (by simp +contextual) (on y · |>.le)) (on y n).ne').ne'
      (null φ mem (le · |>.trans inf_le_left))
  exact Set.EqOn.closure (fun y m => (half cont null y m).antisymm (neg_nonpos.1 (half cont.neg (by simpa [integral_neg] using null) y m))) cont continuous_const

open MeasureTheory FormsAsCovers.Period in
theorem isSpanned [FiniteDimensional ℝ 𝒮] (k : IsDenseProfileMonoid 𝒯) (h : Profile ψ) (cont : ∀ g ∈ 𝒮, Continuous g) {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {γ : Ω → W} (c : Continuous γ) (mem : ∀ v, γ v ∈ tsupport ψ) (ν : Measure Ω) [IsFiniteMeasure ν] (κ : ℝ) {cut} (smooth : Continuous cut) :
    IsSpanned 𝒯 ψ 𝒮 cut fun g => κ * integral ν (g <| γ ·) := by
  have int (φ : {φ // φ ∈ 𝒯 ∧ φ ≤ ψ}) (g : 𝒮) : Integrable fun y => φ.1 y * g.1 y := ((k.profile φ.2.1).2.mul (cont g g.2)).integrable_of_hasCompactSupport (k.profile φ.2.1).3.mul_right
  have int' (g : 𝒮) : Integrable (fun v => (cut * g.1) (γ v)) ν := ((smooth.mul (cont g g.2)).comp c).integrable_of_hasCompactSupport (.of_compactSpace _)
  let mean : 𝒮 →ₗ[ℝ] ℝ := ⟨⟨fun g => integral ν fun v => (cut * g.1) (γ v), fun f g => .trans (by simp [mul_add]) (integral_add (int' f) (int' g))⟩,
    fun t g => .trans (by simp [mul_left_comm]) (integral_const_mul t fun v => (cut * g.1) (γ v))⟩
  let moment (φ : {φ // φ ∈ 𝒯 ∧ φ ≤ ψ}) : 𝒮 →ₗ[ℝ] ℝ := ⟨⟨fun g => ∫ y, φ.1 y * g.1 y, fun f g => .trans (by simp [mul_add]) (integral_add (int φ f) (int φ g))⟩,
    fun t g => .trans (by simp [mul_left_comm]) (integral_const_mul t fun y => φ.1 y * g.1 y)⟩
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.smul_mem _ κ (FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := moment) (K := mean) fun g null => by
    have zero (v : Ω) := eq_zero_of_moments k h (cont g g.2) (fun φ a b => (Submodule.mem_iInf _).1 null ⟨φ, a, b⟩) (mem v)
    simp [mean, zero]))
  exact ⟨fun t _ => (congrArg _ (integral_const_mul t _)).trans (mul_left_comm ..), c, fun g m => congr($e ⟨g, m⟩).symm.trans (LinearMap.sum_apply ..)⟩

set_option maxHeartbeats 1000000 in
theorem eventually_linear [Summit.Generic.HasStandard (Y.all.axes H)] {W : ℕ → GaussianFoundations.Flow} (C : ∀ n, Covered (K := K) (α := α) (A := A) (𝓡 := 𝓡) (h := h) (Φ := Φ) (z := z) (z' := z') (l' := l')
      (m := m) (u := u) (s := s) (k := k) (W := W n) (D := D) (ξ := ξ) (σ := σ)) (f : Q.Feeds z z' l l' α φ)
    (mod : Q.IsModule O φ V) (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (inside : IsInside (b - a)) (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1)
    (small : e ≤ 2) (ties : ∀ ρ ∈ 𝓡, φ ρ.x = 0 ∧ Dom A ((roundCount d (twistCount d) : ℝ)⁻¹ • h) ρ.g) {x I} (div : Lat.Divides Y x h (d • h.1))
    (flaws : ∀ n ≤ roundingFlawIndex d (twistCount d), ρ x h (b + n • h) ≤ I) (I0 : 0 ≤ I) {𝒮 : ∀ n, Submodule ℝ (W n → ℝ)} {cut : ∀ n, W n → ℝ} {lin : ∀ n, (Deg H → ℝ) →ₗ[ℝ] W n → ℝ}
    (dense : ∀ n, HasLinear (C n).C D (C n).j ξ σ (𝒮 n) (cut n) (lin n)) (cont : ∀ n, ∀ g ∈ 𝒮 n, Continuous (cut n * g)) {μ : ∀ n, ι → (W n → ℝ) → ℝ}
    (spanned : ∀ n i, IsSpanned (C n).supply (C n).ψ (𝒮 n) (cut n) (μ n i)) (one : 1 ≤ s)
    {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {V₀ : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (R i))} {r η : ℝ} (r0 : 0 < r)
    (tiles : ∀ i 𝓕, ∀ γ > 0, ∀ᶠ n in atTop,
      (C n).C.TilesTo ((GrMod.twistF O.deg _ (b + o)).obj V) (Summit.Generic.window (D.κ i) (D.h i) (Summit.Generic.reach d)) r (C n).ψ (m i) (V₀ i) (μ n i) 𝓕 γ)
    (large : boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * (flawCostConstant d (twistCount d) * I * (4 * l * s))) < η) {ω} (modulus : Robustness.Ranks.IsModulus D.𝒰 ω)
    {Q₀ : ∀ i, (Y.all.axes H).Mod (R i)} (reads : ∀ᶠ i in D.𝒰, IsRead (D.κ i) (D.h i) (ω i) (V₀ i) (Q₀ i) η) (pos : 0 < ε) :
    ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ i in D.𝒰, ∀ᶠ n in atTop, ∀ v ∈ Set.Icc (m i / 2 : ℝ) (m i), ∀ᶠ p : ℝ in atTop, ∀ c : NNReal, c = (p * v)⁻¹ →
      ∃ T : Summit.Strong.Rounded Y (h + twists 0 z z' (v, v + p, v)) (4 * ⌈l⁻¹⌉₊ * (η / boxSumErrorCostConstant d (Summit.Generic.reach d) / r)) ω,
        Mirrors T c (part Q.upper) (part Q.lower) (b + o) ∧ |p * v * μ n i (cut n * lin n T.chi) - D.t (Q₀ i)| ≤ Summit.Generic.Scale.slack d * η + ε := by
  have levels := (C 0).levels
  have l0 := f.legs.1.1; have s0 := (levels.bounds f).2.1; have := flawCostConstant_pos (d := d) (twistCount d)
  have := Transport.cost_twist_constant_pos d (Summit.Generic.reach d); have := Transport.cost_twist_constant_pos d 1; have := splitCostConstant_nonneg (r := d)
  have e0 : 0 < boxSumErrorCostConstant d (Summit.Generic.reach d) := by unfold boxSumErrorCostConstant; positivity
  have : 0 ≤ boxSumConstantCost d := by unfold boxSumConstantCost; positivity
  obtain ⟨I', rfl⟩ : ∃ I', boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * (flawCostConstant d (twistCount d) * I' * (4 * l * s))) = η :=
    ⟨η / boxSumErrorCostConstant d (Summit.Generic.reach d) / r / flawCostConstant d (twistCount d) / (4 * l * s), by field_simp⟩
  obtain ⟨M, M0, ν, E, lim, le, light, main⟩ := levels.exists_roundingsTo f mod t slant legs inside nef small ties div flaws I0 (I' := I') (lt_of_not_ge fun _ => large.not_ge (by gcongr))
  have zero : Tendsto (ν · * (boxSumConstantCost d * r * M)) (𝓝[>] 0) (𝓝 0) := by simpa using lim.mul_const (boxSumConstantCost d * r * M)
  have more {θ : ℝ} (o : θ ∈ Set.Icc 0 1) : 0 ≤ ν θ * (boxSumConstantCost d * r * M) := mul_nonneg (o.1.trans (le θ)) (by positivity)
  rw [mul_div_cancel_left₀ _ e0.ne', mul_div_cancel_left₀ _ r0.ne']
  have κ1 : 1 ≤ ⌈l⁻¹⌉₊ * l := (inv_le_iff_one_le_mul₀ l0).1 (Nat.le_ceil _)
  have κ0 := Nat.ceil_pos.2 (inv_pos.2 l0)
  generalize ⌈l⁻¹⌉₊ = κ at κ0 κ1
  refine ⟨(|ν · * (2 * (mirrorCostConstant d * M))| * (4 * κ)), by simpa using (lim.mul_const (2 * (mirrorCostConstant d * M))).abs.mul_const (4 * κ : ℝ), ?_⟩
  filter_upwards [light, reads,
    main (ω := fun i θ => ω i θ + ν θ * (boxSumConstantCost d * r * M)) (ε := ε / 4) r0 (by positivity) ⟨fun i θ o => add_nonneg (modulus.1 i θ o) (more o), fun ε p =>
      ((modulus.2 _ (half_pos p)).and (zero.eventually_le_const (half_pos p))).mono fun _ k => k.1.mono fun _ l => (add_le_add l k.2).trans_eq (add_halves ε)⟩
    fun i θ o => le_add_of_nonneg_left (modulus.1 i θ o)] with i light read main
  obtain ⟨𝓕, γ, γ0, main⟩ := main (Q₀ := Q₀ i) ⟨read.1, read.2, fun θ o => (read.3 θ o).trans (le_add_of_nonneg_right (more o)), by simpa using read.4.add zero⟩
  filter_upwards [tiles i 𝓕 γ γ0] with n tiles v ⟨low, high⟩
  obtain ⟨⟨mem, a, δ, test, same, g, solve, tends⟩, linear, c, span⟩ := And.intro (dense n) (spanned n i)
  obtain ⟨B, B0, near⟩ := main (C n).levels (C n).corner ((C n).suits i) tiles (C n).window test (same i)
  obtain ⟨ζ, ζ0, tiny⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) (∑ φ ∈ c.support, |c φ|)
  have win (φ : {φ // φ ∈ (C n).supply ∧ φ ≤ (C n).ψ}) := (C n).window.mono ((C n).C.supply.profile φ.2.1) φ.2.2
  filter_upwards [((tendsto_nat_ceil_atTop (α := ℝ)).const_mul_atTop' κ0).eventually
    (light.and (near.and (c.support.eventually_all.2 fun φ _ => tends _ φ.2.1 (win φ) ((C n).suits i).ample lim (M * m i) ζ ζ0))),
    eventually_ge_atTop v, eventually_ge_atTop 1] with x ⟨⟨light, rounds⟩, near, tends⟩ long x1 w weight
  have up := Nat.le_ceil x; have down := Nat.ceil_le_two_mul (a := x) (by linarith only [x1])
  generalize ⌈x⌉₊ = p at light rounds near tends up down
  have m0 := ((C n).suits i).pos; have v0 : 0 < v := low.trans_lt' (by positivity)
  have ratio : w * (m i * ↑(κ * p) : ℝ) ≤ 4 * κ := by
    grw [weight, inv_mul_le_iff₀ (by positivity), Nat.cast_mul, down, show (m i : ℝ) ≤ 2 * v by linarith only [low]]; linarith only
  have w0 : (0 : ℝ) < w := by rw [weight]; positivity
  obtain ⟨sol, has⟩ := solve _ light.tied
  obtain ⟨T, chi, mirrors⟩ := f.exists_mirrors mod slant nef levels.ample.nef (t.good inside) (M := s * m i) (p := 4 * ↑(κ * p) * l) (μ := M * (w * (m i * ↑(κ * p) : ℝ))) (u := (v + x, v))
    (η := w * (m i * ↑(κ * p) : ℝ) * (flawCostConstant d (twistCount d) * I' * (4 * l * s))) (c := w) (C := E i (κ * p)) (ν := ν) (𝓡 := 𝓡)
    (by convert light using 1; exacts [by rw [levels.degree, f.legs.2.1]; ext; simp; ring, by field_simp]) (by convert rounds using 1; field_simp) w0
    ⟨⟨by dsimp; positivity, v0.le⟩, by push_cast; linarith only [long, up, x1, mul_le_mul_of_nonneg_left κ1 p.cast_nonneg], high.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one)⟩
  rw [show twists 0 z z' (v, v + x, v) = 𝐭 (0, v + x, v) by simp [twists]]
  refine ⟨T.weaken (mul_le_mul_of_nonneg_right ratio (pos_of_mul_pos_right (pos_of_mul_pos_right (large.trans_le' (by positivity)) e0.le) r0.le).le) fun θ =>
    le_trans (le_of_eq (by ring)) (mul_le_mul (le_abs_self _) ratio (by positivity) (abs_nonneg _)), mirrors, show |_ * μ n i (cut n * lin n T.chi) - _| ≤ _ from ?_⟩
  have first := (near light.tied (cont n _ sol) has).2
  have second : |μ n i (cut n * g (Tests.Cox.ob (E i (κ * p)))) - μ n i (cut n * lin n (coarse (E i (κ * p))).out.obj.chi)| ≤ ε / 4 := by
    grw [span _ sol, span _ (mem _), ← sum_sub_distrib, abs_sum_le_sum_abs, ← tiny, sum_mul]
    refine sum_le_sum fun φ o => ?_
    grw [← mul_sub, abs_mul, tends φ o (by rwa [mul_assoc])]
  rw [linear, mul_inv_cancel_left₀ B0.ne'] at first
  rw [chi, map_smul, mul_smul_comm, linear, weight, mul_inv_cancel_left₀ (by positivity)]
  exact abs_le.2 (by constructor <;> linarith only [abs_le.1 first, abs_le.1 second])

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
