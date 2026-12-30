import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ConstantSlopes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Transport Finset Robustness.Ranks Generic
open Grand.Limit (Divisors)
open FormsAsCovers.Tests (Cox RegularFrom)
open FormsAsCovers.Tests.Cox (ob)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [Algebra ℚ R] {O : Over 𝒜} {z z' h : G} {κ : Kind 𝒜} {M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)} {W : Set G} {η μ ε ρ ζ : ℝ} {N : ℕ}

local notation "𝐩" => plane z z'

variable (z z' M) in
def HasRanks (y : Axes.Form O.deg) (F : Finset (Query 𝒜 W)) (σ τ : Query 𝒜 W → ℝ) (ε : ℝ) : Prop := ∃ (V : _) (n : ℕ) (u : ℕ → ℝ × ℝ), IsQuot y M V ∧ 0 < n ∧ 0 ≤ u ∧
  ∀ q ∈ F, ∀ᶠ p : ℕ in atTop, ∑ i ∈ range n, (letI g := y.g + plane z z' (u i) + p • z
    |∑ l, len (V.obj (q.b l + g)) - τ q * p| + |mrank (q.a · + g) (q.b · + g) (O.hom <| q.s · ·) V - σ q * p|) ≤ n * (ε * p)

theorem HasRanks.mono {y σ τ} {F : Finset (Query 𝒜 W)} (l : η ≤ ε) : HasRanks z z' M y F σ τ η → HasRanks z z' M y F σ τ ε :=
  fun ⟨V, n, u, a, b, c, k⟩ => ⟨V, n, u, a, b, c, fun q m => (k q m).mono fun _ x => x.trans (by gcongr)⟩

variable (h κ N) in
def baseRows : Set G := {c | ∃ u ∈ insert 1 κ.unit, ∃ k ≤ 2 * N, (k + 1) • h - u.g = c}

variable (z z' h κ N) in
def allRows (p : ℕ) (θ : ℝ) : Set G := .image2 (· + plane z z' ·) (baseRows h κ N) (.Icc 0 ((4 * N * (N + 1) + 5) * p, θ))

theorem mem_baseRows {L c} (l : L ≤ N) : c ∈ window κ h L → c ∈ baseRows h κ N := by
  rintro ⟨n, m, k⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (mem_Icc.1 m).1
  rw [mem_Icc] at m
  obtain rfl | ⟨u, o, rfl⟩ := k
  exacts [⟨1, .inl rfl, n, by omega, sub_zero _⟩, ⟨u, .inr o, n, by omega, rfl⟩]

set_option maxHeartbeats 800000 in
theorem HasRanks.eventually {y j e θ Θ σ τ} {F : Finset (Query 𝒜 W)} (k : HasRanks z z' M y F σ τ (ε / (8 * (#F + 1)))) (even : ∀ c ∈ baseRows h κ N, IsEven y j M c z z' ζ e)
    (few : κ.unit.Finite) (sub : W ⊆ baseRows h κ N) (pos : 0 < ε) (ζ0 : 0 < ζ) (dj : j.g = z) (θ0 : 0 ≤ θ) (dy : y.g = 𝐩 θ) (le : θ.2 ≤ Θ) : ∀ᶠ p : ℕ in atTop, ∃ V, ∃ a ≥ 0,
    IsBoxOf 𝔸 (usedRows κ h z N p) (allRows z z' h κ N p Θ) M (j ^ p) y (𝐩 a) V ((16 * N * (N + 1) + 18) * (ζ * p)) ∧ ∀ q ∈ F, |q.rank V - σ q * p| ≤ 4 * (ε * p) := by
  obtain ⟨V, n, u, quot, n0, u0, near⟩ := k
  choose M₁ q₁ using fun p : ℕ => exists_quot (j ^ p) M
  choose M₂ q₂ using fun p => exists_quot y (M₁ p)
  have fin : (baseRows h κ N).Finite := (few.insert 1).image2 _ (Set.finite_Iic (2 * N))
  replace near := F.eventually_all.2 near
  filter_upwards [near, (tendsto_id.const_mul_atTop' three_pos).eventually near, (tendsto_id.const_mul_atTop' four_pos).eventually near, (range n).eventually_all.2 fun i _ =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((u i).1 + θ.1)).and <| (fin.eventually_all.2 fun c m => (Iic (N + 1)).eventually_all.2 fun k _ =>
      (even c m).eventually ζ0 dj θ0 dy q₁ q₂ (Nat.le_add_left 3 (4 * N * k)) (u0 i).1 (u0 i).2).and <| F.eventually_all.2 fun q _ => eventually_all.2 fun l =>
        ((even _ (sub (q.b l).2)).fast _ (add_nonneg θ0 (u0 i))).le (ε / (q.n + 1)) (by positivity)] with p l₁ l₃ l₄ good
  let err (q : Query 𝒜 W) (i p : ℕ) := letI g := y.g + 𝐩 (u i) + p • z
    |∑ l, len (V.obj (q.b l + g)) - τ q * p| + |mrank (q.a · + g) (q.b · + g) (O.hom <| q.s · ·) V - σ q * p|
  obtain ⟨i, m, small⟩ := exists_le_of_sum_le (nonempty_range_iff.2 n0.ne') (f := fun i => ∑ q ∈ F, (err q i p + err q i (3 * p) + err q i (4 * p))) (g := fun _ => ε * p) <| by
    rw [sum_comm]; simp only [sum_add_distrib (s := range n)]
    refine (sum_le_card_nsmul _ _ _ fun q m => add_le_add_three (l₁ q m) (l₃ q m) (l₄ q m)).trans (le_of_eq_of_le (b := #F / (#F + 1) * (n * (ε * p))) (by simp; field_simp; ring) ?_)
    grw [div_le_one_of_le₀ (by simp) (by positivity)]; simp
  obtain ⟨big, box, fast⟩ := good i m
  have δ0 : 0 ≤ (u i).1 := (u0 i).1; have θ₁ : 0 ≤ θ.1 := θ0.1; have θ₂ : 0 ≤ θ.2 := θ0.2
  refine ⟨_, (4 * p + (u i).1, 0) + θ, add_nonneg ⟨by dsimp; positivity, le_rfl⟩ θ0, ⟨_, _, e ((u i).2 • z'), q₁ p, q₂ p, rfl, ?_⟩, fun q m => ?_⟩
  · rintro _ ⟨v, o, k, l, f, lf, rfl⟩
    have base : _ ∈ baseRows h κ N := ⟨v, o, k, l, rfl⟩
    generalize (k + 1) • h - v.g = c at base
    generalize ea : c + (4 * N * f * p) • z + 𝐩 ((4 * p + (u i).1, 0) + θ) = a
    obtain ⟨x₁, x₂, x₃⟩ := box c base f (mem_Iic.2 lf) a (by simp only [← ea, dy, map_add, plane_apply]; module)
      (c + (4 * N * f * p) • z + (e ((u i).2 • z')).g + 𝐩 ((4 * p + (u i).1, 0) + θ)) (by rw [← ea, (even c base).deg, add_right_comm])
    have more : (4 * (4 * N * f + 3 : ℕ) + 6) * (ζ * p) ≤ (16 * N * (N + 1) + 18) * (ζ * p) := by gcongr ?_ * _; norm_cast; nlinarith
    have : 0 ≤ (16 * N * (N + 1) + 18) * (ζ * p) := by positivity
    have mem {a} (s t : ℝ) (x : s ∈ Set.Icc 0 4) (y : t ∈ Set.Icc 0 1) (eq : c + 𝐩 ((4 * N * f + s) * p + (u i).1 + t * θ.1, t * θ.2) = a) : a ∈ allRows z z' h κ N p Θ := by
      obtain ⟨⟨s0, s1⟩, t0, t1⟩ := And.intro x y
      exact ⟨c, base, _, ⟨⟨by dsimp; positivity, by dsimp; positivity⟩, by dsimp only; grw [s1, t1, lf]; push_cast; linarith only [big], by dsimp only; grw [t1, one_mul, le]⟩, eq⟩
    refine ⟨by linarith only [x₁, more, this], by linarith only [x₂, more, this], fun b m => and_assoc.1 ⟨?_, (x₃ b m).trans_le (le_add_of_nonneg_right this)⟩⟩
    obtain rfl | rfl := List.mem_pair.1 m
    · refine ⟨mem 4 1 (by simp) (by simp) ?_, mem 3 1 (by norm_num) (by simp) ?_⟩ <;> simp only [← ea, pow_g, dj, map_add, plane_apply] <;> module
    refine ⟨mem 4 0 (by simp) (by simp) ?_, mem 3 0 (by norm_num) (by simp) ?_⟩ <;> simp only [← ea, pow_g, dj, dy, map_add, plane_apply] <;> module
  have deg := (even _ ⟨1, .inl rfl, 0, by simp, rfl⟩).deg
  refine le_of_eq_of_le (congrArg (|· - σ q * p|) ?_) (((q₁ p).swap (q₂ p) quot).mrank_long (fun i j => O.mem (q.mem i j)) (x := e z ^ (3 * p)) (τ := τ q * p) (g := y.g + 𝐩 (u i))
    (by simp only [pow_g, deg, dj, mul_smul]) ((sum_le_card_nsmul _ _ _ fun l _ => ((q₂ p).coker_le _).trans (le_of_eq_of_le ?_ (fast q m l (q₁ p) (3 * p)))).trans ?_) ?_)
  · have eq (c) : c + (e ((u i).2 • z')).g + 𝐩 ((4 * p + (u i).1, 0) + θ) = c + (y.g + 𝐩 (u i) + 4 • (j ^ p).g) := by simp only [deg, pow_g, dj, dy, map_add, plane_apply]; module
    simp only [← eq]
    exact congrArg (RamanujanBound.rank <| Limits.biproduct.matrix ·) (funext₂ fun i j => GrMod.restrict_act _ _ _ _ (q.mem i j))
  · refine congrArg₂ (fun a b => len ((M₁ p).obj b) - rank ((M₁ p).act a b _)) ?_ ?_ <;> simp only [deg, pow_g, dj, dy, map_add] <;> module
  · grw [card_fin, nsmul_eq_mul, ← mul_assoc, mul_div_left_comm, div_le_one_of_le₀ (by simp) (by positivity), mul_one]
  replace small := (single_le_sum (fun _ _ => by positivity) m).trans small
  have p0 (p) : 0 ≤ err q i p := by positivity
  suffices ∀ n ∈ [1, 3, 4], err q i (n * p) ≤ ε * p by simpa only [err, pow_g, dj, mul_smul, Nat.cast_mul, mul_left_comm (σ q), mul_left_comm (τ q)]
  simp only [List.forall_mem_cons, one_mul]
  exact ⟨by linarith [p0 (3 * p), p0 (4 * p)], by linarith [p0 p, p0 (4 * p)], by linarith [p0 p, p0 (3 * p)], nofun⟩

variable [NeZero r] {P P' A' k ι ι' : Type} {K : Cox 𝔸 P} [Divisors P'] [Ring A'] {d : ℕ} {F : Tests.Filtration (convex P') d A'} {w w' : P' → ℝ} {α : Acts F w w' O K z z'}
  {A : Language.Rich (O.axes 𝔸)} {𝓡 : Set (Axes.Form O.deg)} [Field k] [NumberField k] {Y : GaussianFoundations.Flow} {𝓑 : Period.Boxes k Y ι'} {𝒯 : AddSubmonoid (Y → ℝ)} (X : Cover R α A 𝓡 𝓑 𝒯)

variable (M W ρ) in
def Cover.Tiles {R₀ : Type} [Ring R₀] [BigLength R₀] (ψ : Y → ℝ) (m : ℕ) (V₀ : GrMod 𝒜 (ModuleCat.{0} R₀)) (μ : (Y → ℝ) → ℝ) : Prop :=
  ∀ (𝓕 : Finset (Query 𝒜 W)), ∀ ε > 0, ∃ (n : ℕ) (c : ℝ) (σ τ : ℕ → Query 𝒜 W → ℝ), 0 < c ∧ (n + 1) * c ≤ ρ ∧ (∀ q ∈ 𝓕, |c / m * ∑ j ∈ range (n + 1), σ j q - q.gauge V₀| ≤ ε) ∧
    ∀ δ > 0, ∃ (φ : ℕ → Y → ℝ) (E : ℕ → eqns F w w'), (∀ g, Continuous g → (∀ y ∈ ψ.support, |g y| ≤ 1) → |c * ∑ j ∈ range (n + 1), (∫ y, φ j y * g y) - μ g| ≤ ε) ∧
      ∀ j ≤ n, (φ j ∈ 𝒯 ∧ φ j ≤ ψ) ∧ X.IsUnder ψ δ (E j) ∧ X.IsOver (φ j) δ (E j) ∧ HasRanks z z' M (α.form (E j) ^ m) 𝓕 (σ j) (τ j) δ

variable (reg : RegularFrom 𝔸 0) {A₀ : Language.Rich 𝔸} (D : Scale ι A₀) [HasStandard 𝔸] {ω : ι → ℝ → ℝ} {ν : ℝ → ℝ}

local notation "𝕋" => K.sheaves reg R
local notation "𝐍" => rowCount r (reach r)

set_option maxHeartbeats 800000 in
theorem eventually_mean (mod : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 < η) (μ0 : 0 < μ) (ρ0 : 0 < ρ) (le : ∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ * (boxSumConstantCost r * ρ * μ) ≤ ω i θ)
    (lim : Tendsto ν (𝓝[>] 0) (𝓝 0)) : ∀ᶠ i in D.𝒰, ∀ {ψ m U J}, X.Suits ψ m 𝐍 (D.κ i) (D.h i) U J → (D.κ i).unit.Finite →
    (∀ ⦃ε E⦄, X.IsUnder ψ ε E → ∀ c ∈ baseRows (D.h i) (D.κ i) 𝐍, IsEven (α.form E ^ m) (α.form (X.fibre J)) M c z z' (η / ρ * m / (16 * 𝐍 * (𝐍 + 1) + 18)) (O.cox K).form) →
    (∀ ρ ∈ 𝓡, Ends ρ M) → ∀ {R₀ : Type} [Ring R₀] [Algebra ℚ R₀] [BigLength R₀] {V₀ mean} {Q₀ : 𝔸.Mod R₀}, IsRead (D.κ i) (D.h i) (ω i) V₀ Q₀ (boxSumErrorCostConstant r (reach r) * η) →
    X.Tiles M (window (D.κ i) (D.h i) (reach r)) ρ ψ m V₀ mean → letI Z := K.ord (X.spot (𝓑.prime J)).leg ⊓ K.ord (X.spot (𝓑.prime J)).leg'
    ∀ {a δ}, (𝕋).IsTest ((𝕋).LiesOn Z) a δ → (∀ Q : 𝔸.Mod R, (D.κ i).Has (D.h i) Q → (𝕋).LiesOn Z (ob Q) → D.t Q = δ (ob Q)) →
    ∀ C > 0, ∀ᶠ p : ℕ in atTop, ∀ ⦃Q g⦄ (light : IsLight A 𝓡 U (D.h i + (4 * p) • z) (μ * (m * p)) Q ν),
      Rounds (allRows z z' (D.h i) (D.κ i) 𝐍 p (m * ((∫ y, ψ y) + 1))) M Q (η / ρ * (m * p)) → Continuous g → (∀ y ∈ ψ.support, |g y| ≤ C) →
      (∀ φ ∈ 𝒯, φ ≤ ψ → (X.system light.tied).Has reg J φ δ (∫ y, φ y * g y)) → |C * mean (C⁻¹ • g) - D.t Q₀| ≤ Scale.slack r * (boxSumErrorCostConstant r (reach r) * η) + 3 * ε := by
  have := cost_twist_constant_pos r (reach r); have := cost_twist_constant_pos r 1; have := splitCostConstant_nonneg (r := r)
  have e0 : 0 ≤ boxSumErrorCostConstant r (reach r) := by unfold boxSumErrorCostConstant; positivity
  have s0 : 0 ≤ boxSumConstantCost r := by unfold boxSumConstantCost; positivity
  filter_upwards [agree_finite D (η := boxSumErrorCostConstant r (reach r) * η) mod pos (by positivity) le]
  intro i agree ψ m U J suits few even ends R₀ _ _ _ V₀ mean Q₀ read tiles a δ test same C C0
  choose β dom using exists_dom suits.ample
  obtain ⟨⟨𝓕, γ, γ0, agree⟩, ξ, ξ0, lt⟩ := And.intro (agree R (fun a => cost r (β a) * 𝐍) read) (exists_pos_mul_lt one_pos (μ / (η / ρ) ⊔ ρ * a * μ / ε))
  rw [max_mul_of_nonneg _ _ ξ0.le, max_lt_iff, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by positivity), div_lt_one pos] at lt
  obtain ⟨n, c, σ, τ, c0, weight, ranks, tiles⟩ := tiles 𝓕 (γ / 2 ⊓ ε / C) (by positivity)
  have m0 := suits.pos
  obtain ⟨e, shown, e0, small⟩ := ((suits.exists_shown X reg dom ξ0 lim).and (Ioc_mem_nhdsGT (by positivity : 0 < γ * m / (8 * ρ) / (8 * (#𝓕 + 1))))).exists
  obtain ⟨φ, E, means, tiles⟩ := tiles e e0
  choose mem under above has using tiles
  filter_upwards [eventually_gt_atTop 0, (Set.finite_Iic n).eventually_all.2 fun j l => (shown _ (under j l)).and <| ((has j l).mono small).eventually (𝔸 := 𝔸) (even (under j l)) few
    (fun _ => mem_baseRows le_rowCount) (by positivity) (by positivity) (by simp [α.form_g, X.deg]) (nsmul_nonneg (degrees_nonneg (E j)) m) (by rw [pow_g, map_nsmul, α.form_g])
      (Θ := m * ((∫ y, ψ y) + 1)) (by grw [Prod.smul_snd, nsmul_eq_mul, (under j l).2.choose_spec.2.1])] with p p0 box Q g light rounds cont bound has
  have := (Limits.HasZeroObject.zero (C := GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R))).nonempty
  choose! shown V b b0 box near using box
  obtain ⟨N, x, y⟩ := exists_sum (V := V) (t := (D.t ·)) (v := fun j => m * p * ∫ y, φ j y * g y) (fun _ _ _ => (D.natural i).add) fun j l =>
    (shown j l light rounds (by grw [← lt.1]; linarith only) (b0 j l) ends (by convert box j l using 1; field_simp)).imp fun Q k =>
      ⟨k.1, (congrArg (|_ - ·|) (same Q k.1.1.choose_spec.2.1.1 k.2.1)).trans_le (k.2.2 test (above j l) ((mem j l).elim (has _)))⟩
  have scaled {c x y : ℝ} (p : 0 < c) (l : |x| ≤ y) : |c * x| ≤ c * y := by grw [abs_mul, abs_of_pos p, l]
  have w0 : 0 < c / (m * p) := by positivity
  have h₁ := agree w0 (x.mono (le_of_eq_of_le (b := (n + 1) * c / ρ * _) (by field_simp) (mul_le_of_le_one_left (by positivity) ((div_le_one ρ0).2 weight)))
    (by grw [← weight]; exact le_of_eq (by field_simp)) (fun a => by have := cost_twist_constant_pos r (β a); positivity) fun _ p => p.le.trans (light.le p)) fun q o => by
      have l := scaled w0 ((abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul (range (n + 1)) _ _ fun j l => near j (mem_range_succ_iff.1 l) q o))
      refine ((abs_sub_le ..).trans (add_le_add (le_of_eq_of_le (congrArg _ ?_) (l.trans ?_)) ((ranks q o).trans inf_le_left))).trans_eq (add_halves γ)
      · rw [Query.rank, mrank_total, sum_sub_distrib, ← sum_mul]; field_simp
      exact le_of_eq_of_le (b := (n + 1) * c / ρ * _) (by simp; field_simp; ring) (mul_le_of_le_one_left (by positivity) ((div_le_one ρ0).2 weight))
  have := test.nonneg
  have h₂ := (scaled w0 y).trans (le_of_eq_of_le (b := (n + 1) * c * a * μ * ξ) (by field_simp) (by grw [weight, lt.2] : _ ≤ ε))
  have h₃ := scaled C0 ((means (C⁻¹ • g) (cont.const_smul _) fun y m => (scaled (inv_pos.2 C0) (bound y m)).trans_eq (inv_mul_cancel₀ C0.ne')).trans inf_le_right)
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ C⁻¹, MeasureTheory.integral_const_mul, ← mul_sum] at h₂ h₃
  rw [mul_sub, mul_inv_cancel_left₀ C0.ne', mul_div_cancel₀ _ C0.ne'] at h₃
  rw [mul_sub, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h₂
  rw [abs_le] at h₁ h₂ h₃ ⊢; constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

end FormsAsCovers.Summit.Fibres.Finer
