import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.StabilityCondition
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Ordinary FormsAsCovers.Hall.Angles.Regular
open FormsAsCovers.Language (Rich EventuallyAnglesNear RegularWithin)

section
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology MeasureTheory
variable {r : ℕ}

def Side {s : Setting r} (σ : Stability s.D) (ψ φ : ℝ) (X : s.D) : Bool → Prop
  | true => σ.below (ψ + φ) X
  | false => σ.above (ψ - φ) X

section
variable {ι : Type*} {s : ι → Setting r} {σ τ : ∀ i, Stability (s i).D} {𝓕 : Filter (Σ i, (s i).D)} {z : CentralCharge r} {K K' ψ φ ξ : ℝ} {b : Bool}
  (move : ∀ a, Tendsto (fun X : Σ i, (s i).D => (⟨X.1, ((s X.1).T a).obj X.2⟩ : Σ i, (s i).D)) 𝓕 𝓕)
open FormsAsCovers.GenericFibreTheory.Rational (fall points_ideal)
include move

theorem side_tighten (h : ∀ᶠ X in 𝓕, Side (σ X.1) ψ φ X.2 b) (l : φ < π) (g : ∀ i, Good (σ i) z K) (p : GenericFibreTheory.Rational.Points z ψ) (pos : 0 < ξ) :
    ∀ᶠ X in 𝓕, Side (σ X.1) ψ ξ X.2 b := by
  have ne {θ} (m : θ ∈ Ioc 0 φ) := (sin_pos_of_pos_of_lt_pi m.1 (m.2.trans_lt l)).ne'
  obtain ⟨a, n, -⟩ := exists_narrow r K one_pos
  cases b
  · refine fall (φ := φ) (P := fun θ => ∀ᶠ X : Σ i, (s i).D in 𝓕, (σ X.1).above (ψ - θ) X.2) (fun _ _ _ h => h.mono fun _ k => k.mono) h (fun θ m => ?_) pos
    obtain ⟨β, ⟨b, -⟩, k⟩ := Language.exists_drop p n (ψ - θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move a).eventually e).mono fun X e => ((k (g X.1) _).2 e.mono).mono.of_iso ((s X.1).cancel (a := a) X.2)⟩
  · refine fall (φ := φ) (P := fun θ => ∀ᶠ X : Σ i, (s i).D in 𝓕, (σ X.1).below (ψ + θ) X.2) (fun _ _ _ h => h.mono fun _ k => k.mono) h (fun θ m => ?_) pos
    obtain ⟨β, ⟨b, -⟩, k⟩ := Language.exists_drop p n (ψ + θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move (-a)).eventually e).mono fun X e => ((k (g X.1) _).1 e.mono).mono.of_iso ((s X.1).cancel (a := -a) X.2)⟩

theorem side_chain (h : ∀ᶠ X in 𝓕, Side (σ X.1) 0 1 X.2 b) (g : ∀ i, Good (σ i) z K) (K0 : 0 < K) (adm : Admissible z) (p : GenericFibreTheory.Rational.Points z 0) (pos : 0 < ξ) (l : ℕ) :
    ∃ (τ : ∀ i, Stability (s i).D) (w : _), ∃ K > 0, (∀ i, ImChain ξ (σ i) z l (τ i) w) ∧ (∀ i, Good (τ i) w K) ∧ Admissible w ∧ GenericFibreTheory.Rational.Points w (-(l * (π / 2))) ∧
      ∀ᶠ X in 𝓕, Side (τ X.1) (-(l * (π / 2))) 1 X.2 b := by
  induction l with
  | zero => exact ⟨σ, z, K, K0, fun _ => ⟨rfl, rfl⟩, g, adm, by simpa, by simpa⟩
  | succ l ih =>
    obtain ⟨ρ, w, K, K0, c, g, adm, p, h⟩ := ih
    obtain ⟨η, n, small⟩ := exists_narrow r K pos
    obtain ⟨K', K1, _, -, μ, φ, lt, k⟩ := exists_step (Z := {w}) isCompact_singleton (by simpa) n K0 one_pos one_pos
    choose τ g' st off _ using fun i => k (s i) (ρ i) w rfl (g i) (-Complex.I) (by simp) (by simp) (by simp)
    have p' : GenericFibreTheory.Rational.Points (Regular.step η (-Complex.I) w) (-((l + 1 : ℕ) * (π / 2))) := fun v d => by
      rw [step_apply, quot_eq _ (by simp [d]), d, map_zero, zero_add, p v d, ← mul_assoc, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [show centre μ (-Complex.I) = -(π / 2) by simp [centre]] at off
    refine ⟨τ, _, K', K1, fun i => ⟨ρ i, w, η, c i, st i, by rwa [abs_of_pos (mod_cast n.1)], rfl, (g' i).Z⟩, g', adm.step _ (by simp) (by simp), p',
      side_tighten move (φ := 1 + φ) (h.mono fun X x => ?_) (by linarith [two_le_pi]) g' p' one_pos⟩
    cases b
    exacts [((off X.1).above (θ := -((l + 1) * (π / 2)) - 1) (above.mono (σ := (ρ X.1).toSlicing) x)).mono,
      ((off X.1).below (θ := -((l + 1) * (π / 2)) + 1) (below.mono (σ := (ρ X.1).toSlicing) x)).mono]

theorem side_ideal (h : ∀ᶠ X in 𝓕, Side (σ X.1) 0 1 X.2 b) (g : ∀ i, Good (σ i) z K) (K0 : 0 < K) (adm : Admissible z) (p : GenericFibreTheory.Rational.Points z 0)
    (good : ∀ i, Good (τ i) (ideal r) K') (pos : 0 < ξ) (turns : ∀ i ρ w, ImChain ξ (σ i) z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) (small : 0 < φ) :
    ∀ᶠ X in 𝓕, Side (τ X.1) (-(2 * (r + 1) * π)) φ X.2 b := by
  obtain ⟨ρ, w, -, -, c, -, -, -, k⟩ := side_chain move h g K0 adm p pos (4 * (r + 1))
  refine side_tighten move (φ := 2) (k.mono fun X x => ?_) (by linarith [pi_gt_three]) good (points_ideal r) small
  cases b
  exacts [((turns X.1 _ w (c _)).symm.above x).mono, ((turns X.1 _ w (c _)).symm.below x).mono]

end

theorem exists_family {ι : Type*} {s : ι → Setting r} {𝒮 : ι → Stock} (α : ∀ i, Ordinary.Action (𝒮 i) (s i)) {H ν : ∀ i, (s i).D → ℝ} (koszul : ∀ i, HasKoszul (s i))
    (len : ∀ i, IsLength (H i)) (P : CentralCharge r → ℝ → ∀ i, Stability (s i).D → Prop)
    (base : ∀ δ > 0, ∀ e > 0, ∀ e' > 0, ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∀ i, ∃ σ, Good σ z K ∧ Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧
      P z K i σ ∧ ∀ X, σ.mass X ≤ K * ν i X ∧ ν i X ≤ K * σ.mass X) :
    ∃ (C : ℝ) (τ : ∀ i, Stability (s i).D), (∀ i, Good (τ i) (ideal r) (idealBound r)) ∧ (∀ i X, (τ i).mass X ≤ C * ν i X ∧ ν i X ≤ C * (τ i).mass X) ∧
      (∃ z, ∃ K > 0, ∃ ξ > 0, Admissible z ∧ ∀ i, ∃ σ, P z K i σ ∧ Good σ z K ∧ ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) ∧
      ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∀ i, ∃ V : Ordinary.Short.Brief (𝒮 i) ζ (4 * (r + 1)), ∃ N > (0 : ℝ), Computes (τ i) θ ε fun X => H i ((α i).apply V X) / N := by
  obtain ⟨K0, ref⟩ := (exists_reference r).choose_spec
  have big : (exists_reference r).choose ≤ idealBound r := le_max_left ..
  generalize (exists_reference r).choose = K₀ at K0 ref big
  have level (δ) (p : 0 < δ) (e) (a : 0 < e) (e') (b : 0 < e') : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∃ ξ > 0, ∃ C, ∀ i, ∃ σ ρ, Good σ z K ∧
      Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧ Good ρ (ideal r) K₀ ∧ (∀ τ w, ImChain ξ σ z (4 * (r + 1)) τ w → ρ.Turns τ.toSlicing id δ) ∧
        P z K i σ ∧ ∀ X, ρ.mass X ≤ C * ν i X ∧ ν i X ≤ C * ρ.mass X := by
    obtain ⟨δ', p', ref⟩ := ref δ p
    obtain ⟨z, near, adm, K, Kp, W, W0, base⟩ := base _ (lt_min p p') e a e' b
    obtain ⟨ξ, ξ0, C, ref⟩ := ref z (lt_min_iff.1 near).2 K Kp
    refine ⟨z, (lt_min_iff.1 near).1, adm, K, Kp, W, W0, ξ, ξ0, |C| * K, fun i => ?_⟩
    obtain ⟨σ, g, u, v, extra, m⟩ := base i
    obtain ⟨ρ, g', c, t⟩ := ref _ σ g
    refine ⟨σ, ρ, g, u, v, g', t, extra, fun X => ?_⟩
    have := σ.mass_nonneg X; have := ρ.mass_nonneg X
    exact ⟨((c.1 X).trans (mul_le_mul (le_abs_self C) (m X).1 ‹_› (abs_nonneg C))).trans (by linarith),
      (m X).2.trans ((mul_le_mul_of_nonneg_left ((c.2 X).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ‹_›)) Kp.le).trans (by linarith))⟩
  have quarter : {θ : ℝ | |θ| = π / 4}.Finite := (toFinite {π / 4, -(π / 4)}).subset fun _ => eq_or_eq_neg_of_abs_eq
  obtain ⟨δ₀, δ0, small, coarse⟩ := ((eventually_le_nhds one_pos).and <|
    quarter.eventually_all.2 fun θ (e : _ = _) => Ordinary.Short.exists_computes r (θ := θ) (ε := 1 / 100) (by angles) (by simp) K0).exists_gt
  obtain ⟨e₀, e0, l₀⟩ := exists_pos_rat_lt δ0
  obtain ⟨z₀, near₀, adm₀, K, Kp, W₀, W0, ξ₀, ξ0, C, h⟩ := level δ₀ δ0 e₀ e0 e₀ e0
  choose σ₀ τ g₀ sees₀ _ good turns₀ extra mass using h
  refine ⟨C, τ, fun i => good_mono (good i) big, mass, ⟨_, _, Kp, _, ξ0, adm₀, fun i => ⟨_, extra i, g₀ i, fun _ _ c => (turns₀ i _ _ c).mono small⟩⟩, fun θ m ε pos ζ ζ0 i => ?_⟩
  obtain ⟨δ, δ1, le, fine⟩ := ((eventually_le_nhds δ0).and (Ordinary.Short.exists_computes r m pos K0)).exists_gt
  obtain ⟨e, e1, l⟩ := exists_pos_rat_lt δ1
  obtain ⟨z, near, adm, K', K1, W, W1, ξ, ξ1, _, h⟩ := level δ δ1 e₀ e0 e e1
  obtain ⟨V, N, N0, fine⟩ := fine (𝒮 i) e ((abs_of_pos (mod_cast e1)).trans_le l.le) (fun _ => z) (fun _ => near) (fun _ => adm) K' K1 _ (lt_min ξ1 ζ0) W W1
  refine ⟨⟨V, V.2.1, fun x m => (V.2.2 x m).imp fun _ h => ⟨h.1, (lt_min_iff.1 h.2.1).2, h.2.2⟩⟩, N, N0, ?_⟩
  obtain ⟨σ, ρ, g, sees, sees', g', turns, -⟩ := h i
  suffices Alike (τ i) ρ from this.eq (funext fun X => ((good i).Z X).trans (g'.Z X).symm) ▸ fine _ (α i) _ σ ρ true (koszul i) (len i) g sees' g'
    fun _ _ c => turns _ _ (c.mono (by simp))
  intro θ m X J
  obtain ⟨V, N, -, h⟩ := coarse θ m (𝒮 i) e₀ ((abs_of_pos (mod_cast e0)).trans_le l₀.le) (Bool.rec z₀ z) (Bool.rec near₀ (near.trans_le le)) (Bool.rec adm₀ adm)
    (max K K') (by positivity) (min ξ₀ ξ) (by positivity) (max W₀ W) (by positivity)
  have a := h _ (α i) _ _ _ false (koszul i) (len i) (good_mono (g₀ i) (by simp)) ((sees₀ i).mono (by simp)) (good i) (fun _ _ c => turns₀ i _ _ (c.mono (by simp))) X J
  have b := h _ (α i) _ _ _ true (koszul i) (len i) (good_mono g (by simp)) (sees.mono (by simp)) g' (fun _ _ c => (turns _ _ (c.mono (by simp))).mono le) X J
  refine (Finset.sum_le_sum fun j _ => dist_triangle_left ((τ i).rk _ X) (ρ.rk _ X) (H i ((α i).apply V (X⟦j⟧)) / N)).trans ?_
  simp only [Finset.sum_add_distrib, Real.dist_eq]; linarith only [a, b]

end

open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology

structure Case (r : ℕ) where
  {G B S : Type}
  [group : AddCommGroup G]
  [decide : DecidableEq G]
  [module : Module ℝ G]
  [ring : Ring B]
  [like : SetLike S B]
  [sub : AddSubgroupClass S B]
  {𝒜 : G → S}
  [graded : GradedRing 𝒜]
  {𝔸 : Axes 𝒜 r}
  A : Rich 𝔸
  c : Coeffs

attribute [instance] Case.group Case.decide Case.module Case.ring Case.like Case.sub Case.graded

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

abbrev Case.s (i : Case r) : Setting r := i.A.divisible.setting i.c.R one_pos

def scaleCostConstant (r : ℕ) (c : ℝ) : ℕ := (r + 1) * (2 * (⌈r * c⌉₊ + 1)) ^ Tests.Mods.twistCostConstant r

open Tests.Mods in
theorem norm_le_scale (A : Tests.Ample 𝔸) {c : ℝ} (p : 0 ≤ c) (e : 𝔸'.h = c • 𝔸.h) (X : 𝔸.Mod R) (Y : 𝔸'.Mod R) (h : ∀ a j, Y.obj.hl a j = X.obj.hl a j) :
    ‖Y‖ ≤ scaleCostConstant r c * ‖X‖ := by
  rw [scaleCostConstant, Nat.cast_mul, mul_assoc, Nat.cast_succ, Nat.cast_pow, Nat.cast_mul]
  refine norm_le_rows Y fun n l => le_trans ?_ (norm_tw_le (u := (n * c) • 𝔸.h) A (by omega) (add_mem (nsmul_mem A.mem _) (A.nef.smul_mem (by positivity) A.mem)) ?_ (.refl _))
  · refine le_of_eq_of_le ?_ (row_le_norm r.zero_le)
    rw [row_tw, zero_smul, zero_add, mul_smul, ← e, Nat.cast_smul_eq_nsmul, row, row, funext (h _)]
  · rw [← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul]
    exact A.nef.smul_mem (by push_cast; grw [← Nat.le_ceil, l]; linarith) A.mem

def Lacks (i : Case r) (b : Bool) (K : ℝ) (X : i.𝔸.Mod i.c.R) : Prop :=
  ∀ a : ℚ, |(a : ℝ)| ≤ K → ∀ j ∈ cond b (Set.Ioi (0 : ℤ)) (Set.Iio 0), X.obj.hl (i.A.divisible.deg a) j = 0

theorem Lacks.twist {i : Case r} {b K X} {a : ℚ} (h : Lacks i b (K + |(a : ℝ)|) X) : Lacks i b K ((i.s.T a).obj X) := fun c l j n => by
  simpa [add_smul] using h (c + a) (by push_cast; grw [abs_add_le, l]) j n

def Centred (i : Case r) (z : CentralCharge r) (K : ℝ) (σ : Stability i.s.D) : Prop :=
  (∀ v, der v = 0 → z v = v 0) ∧ ∀ b (X : i.𝔸.Mod i.c.R), Lacks i b K X → Side σ 0 1 X b

open Grand in
theorem exists_base [NeZero r] (s : Scale r) (v : 1 ≤ s.v) (moment : 0 < ∑ n, (s.coef n).im * n.1) (std : ∀ i : Case r, ∃ σ : Stability (i.𝔸.Mod i.c.R), Standard s σ)
    {δ : ℝ} (pos : 0 < δ) (E : Finset ℚ) (E0 : ∀ e ∈ E, 0 < e) : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0,
    ∀ i : Case r, ∃ σ : Stability i.s.D, Regular.Good σ z K ∧ (∀ e ∈ E, Sees σ e W h₀) ∧
      Centred i z K σ ∧ ∀ X : i.𝔸.Mod i.c.R, σ.mass X ≤ K * ‖X‖ ∧ ‖X‖ ≤ K * σ.mass X := by
  have N0 := Shear.sum_re_coef_pos s; have C1 := s.one_le_C
  obtain ⟨m₀, far⟩ := eventually_atTop.1 ((Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).eventually_all.2 fun n _ =>
    ((tendsto_arg (r := r) (s.point - n)).eventually_lt_const one_half_pos).and ((tendsto_arg (r := r) (starRingEnd ℂ (1 + n - s.point))).eventually_lt_const one_half_pos))
  obtain ⟨L, L0, near, hm⟩ : ∃ L > (0 : ℚ), dist (scaled s (L : ℝ)⁻¹) (charge r 1) < δ ∧ ∀ e ∈ E, ∃ m ≥ m₀, L * e = m := by
    obtain ⟨n, a, b⟩ := ((factorial_tendsto_atTop.eventually (Metric.tendsto_nhds.1 ((tendsto_scaled s).comp tendsto_inv_atTop_nhds_zero_nat) δ pos)).and
      (E.eventually_all.2 fun e _ => eventually_ge_atTop (e.den * (m₀ + 1)))).exists
    refine ⟨n.factorial, by positivity, by simpa using a, fun e m => ?_⟩
    obtain ⟨k, h⟩ := Nat.dvd_factorial (by positivity) (b e m)
    have p := Rat.num_pos.2 (E0 e m); have q := e.mul_den_eq_num
    lift e.num to ℕ using p.le with a
    exact ⟨(m₀ + 1) * (k * a), m₀.le_succ.trans (Nat.le_mul_of_pos_right _ (mul_pos (Nat.pos_of_mul_pos_left (h ▸ n.factorial_pos)) (by omega))),
      by rw [h]; push_cast at q ⊢; rw [← q]; ring⟩
  choose! m big hm using hm
  obtain ⟨K₀, K0, good⟩ := good_standard s v L0
  have L1 : (0 : ℝ) < (L⁻¹ : ℚ) := by positivity
  obtain ⟨K, ⟨k₀, wide⟩, k₁, k₂⟩ := (((eventually_ge_atTop K₀).and
    ((Finset.Icc s.b₀ s.b₁).eventually_all.2 fun n _ => eventually_ge_atTop |((n • L⁻¹ : ℚ) : ℝ)|)).and ((eventually_ge_atTop ((∑ n, (s.coef n).re)⁻¹ * s.C * scaleCostConstant r (L⁻¹ : ℚ))).and
    (eventually_ge_atTop (scaleCostConstant r L * s.C * ∑ n, (s.coef n).re)))).exists
  obtain ⟨W, W0, hW⟩ := ((eventually_ge_atTop (0 : ℝ)).and (E.eventually_all.2 fun e _ =>
    (eventually_ge_atTop (rowBound r (-m e) : ℝ)).and (eventually_ge_atTop (rowBound r (m e) : ℝ)))).exists
  refine ⟨_, near, admissible_scaled moment L0, K, K0.trans_le k₀, 2 * W * s.C * ∑ n, (s.coef n).re, by positivity, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, ⟨R⟩⟩
  let l := A.levels
  obtain ⟨𝔸', A', deg, no, no'⟩ : ∃ (𝔸' : Axes 𝒜 r) (_ : Rich 𝔸'), 𝔸'.h = l.deg L⁻¹ ∧ 𝔸.NoZero (.range 𝔸'.x) ∧ 𝔸'.NoZero (.range 𝔸.x) :=
    ⟨_, A.scale L1, rfl, A.noZero L1, A.finer L1⟩
  let d : Divisible 𝔸' := ⟨l.deg.comp (.mulLeft L⁻¹), by simp [deg], fun a p =>
    (l.divisible.sections _ (mul_pos (inv_pos.2 L0) p)).imp fun _ k => ⟨k.1, fun i => pow_mem_of_noZero (𝔸'.central i) (no' i) k.2⟩⟩
  have same (a) : d.deg (L * a) = l.divisible.deg (1 * a) := congrArg l.deg (by simp [L0.ne'])
  have up := norm_le_scale (R := R) A.toAmple L1.le deg
  have down := norm_le_scale (R := R) (𝔸' := 𝔸) (c := L) A'.toAmple (by positivity) (by rw [deg.trans (A.deg_eq _), smul_smul]; simp [L0.ne'])
  obtain ⟨σ, st⟩ : ∃ σ : Stability (𝔸'.Mod R), Standard s σ := std ⟨A', ⟨R⟩⟩
  obtain ⟨F, _, _, _, hl, tw⟩ := exists_equivalence R no no'
  refine ⟨(σ.scale _ (inv_pos.2 N0)).comap F, good_mono (good_comap (s := l.divisible.setting R one_pos) (good d st) F (fun a X => ?_) fun X => ?_) k₀,
    fun e mem (Y : 𝔸.Mod R) => ?_, ⟨fun v z => ?_, fun b (X : 𝔸.Mod R) (z : ∀ a : ℚ, _ → ∀ j ∈ _, X.obj.hl (l.divisible.deg a) j = 0) => ?_⟩, fun X : 𝔸.Mod R => ?_⟩
  · exact ⟨(tw _ X).some ≪≫ F.mapIso (ObjectProperty.isoMk _ (eqToIso (congrArg (fun g => (𝔸.twist R g).obj X.obj) (same a))))⟩
  · refine congrArg (jet r) (eq_of_eval_intCast_eq fun n => ?_)
    rw [← Rat.cast_intCast]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← Rat.cast_mul, ← (d.exists_poly _).choose_spec.2,
      ← (l.divisible.exists_poly _).choose_spec.2]
    simp only [chi, hl, same]
  · have c (a θ g) (k : l.divisible.deg (1 * a) = g) := have c := cuts_twist (l.divisible.setting R one_pos) ((σ.scale _ (inv_pos.2 N0)).comap F) a θ Y
      show σ.Cuts θ _ ((FinPart.map (𝔸'.twist R g)).obj (F.obj Y)) _ from ⟨k ▸ (c.1.map F).iso₂ (tw _ Y).some.symm, c.2, c.3⟩
    have k : l.divisible.deg (1 * e) = m e • 𝔸'.h := by rw [← same, hm e mem, ← d.one, ← map_nsmul, nsmul_one]
    have le := stray_le st (far _ (big e mem)) (c e _ _ k) (c (-e) _ _ (by rw [mul_neg, map_neg, k]))
    have chi : (l.divisible.setting R one_pos).χ Y 0 = (F.obj Y).obj.chi 0 := by simpa [Regular.move, chi, hl] using l.divisible.move_χ one_pos Y 0
    refine (total_stray (F.obj Y)).mono (fun j => by erw [chi, hl]; exact (congrArg (|· - _|) (h₀_shift Y j)).le) ?_
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_sub, zero_add] at le
    simp only [Stability.mass_comap, σ.mass_scale, ← mul_add, mul_assoc, mul_inv_cancel_left₀ N0.ne']
    rw [mul_add, mul_add]
    exact mul_le_mul_of_nonneg_left (le.trans (add_le_add (mul_le_mul (hW e mem).1 (st.norm_le _) (by simp) W0) (mul_le_mul (hW e mem).2 (st.norm_le _) (by simp) W0)))
      zero_le_two
  · simp only [scaled_apply, Regular.move, quot_eq (v := v) _ (by simp [z]), z, smul_zero, add_zero, ← Finset.sum_mul, sum_eq, ← Complex.ofReal_mul,
      inv_mul_cancel_left₀ N0.ne']
  · have zero : (F.obj X).obj.hsum s (cond b (Set.Ioi 0) (Set.Iio 0)) = 0 :=
      Finset.sum_eq_zero fun k m => ENNReal.tsum_eq_zero.2 fun j => by
        have := z _ (wide k m) j j.2; rw [map_zsmul] at this; simpa [hl, deg, Levels.divisible] using this
    cases b <;> dsimp only [Bool.cond_true, Bool.cond_false] at zero
    exacts [show σ.above _ _ from (σ.mass_lo_eq_zero.1 (le_antisymm ((st.mass_lo_le _).trans (by rw [zero]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le]),
      show σ.below _ _ from (σ.mass_hi_eq_zero.1 (le_antisymm ((st.mass_hi_le _).trans (by rw [zero]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le])]
  · have := FinPart.norm_nonneg X; have := σ.mass_nonneg (F.obj X)
    simp only [Stability.mass_comap, σ.mass_scale]
    exact ⟨by grw [st.mass_le, up X _ (hl X), ← k₁]; linarith only,
      by grw [down (F.obj X) X fun _ _ => (hl ..).symm, st.norm_le, ← k₂]; exact le_of_eq (by field_simp)⟩

def regulars (r : ℕ) (b : Bool) : Filter (Σ i : Case r, i.s.D) where
  sets := {s | ∃ K, ∀ (i : Case r) (X : i.𝔸.Mod i.c.R), Lacks i b K X → ⟨i, X⟩ ∈ s}
  univ_sets := ⟨0, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨K, h⟩ l => ⟨K, fun c X k => l (h c X k)⟩
  inter_sets := fun ⟨K, a⟩ ⟨L, b⟩ => ⟨max K L, fun c X k => ⟨a c X fun x l => k x (le_max_of_le_left l), b c X fun x l => k x (le_max_of_le_right l)⟩⟩

open Real in
theorem exists_uniform (r : ℕ) [NeZero r] : (∀ i : Case r, (∃ σ : Stability i.s.D, σ.Complete σ.mass) ∧ ∀ X : i.s.D, IsZero X) ∨ ∃ C K : ℝ, ∀ i : Case r, ∃ τ : Stability i.s.D,
    Regular.Good τ (ideal r) (idealBound r) ∧ (∀ X : i.𝔸.Mod i.c.R, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X) ∧
    (∀ b (X : i.𝔸.Mod i.c.R), Lacks i b K X → Side τ (-(2 * (r + 1) * π)) (1 / 10) X b) ∧
    ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∃ V : Ordinary.Short.Brief (centralSectionMatrices i.A.divisible) ζ (4 * (r + 1)), ∃ N > (0 : ℝ),
      Computes τ θ ε fun X => h₀ ((action i.A.divisible i.c.R).apply V X) / N := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  replace std (i : Case r) := std s v.le_succ i.𝔸 i.A.regular i.c.R
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · obtain ⟨K, -, good⟩ := good_standard s (by simp [s]) one_pos
    exact .inl fun i => ⟨⟨_, (good i.A.divisible (std i).choose_spec).complete⟩, fun X => FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))⟩
  obtain ⟨C, τ, good, mass, ⟨z, K, K0, _, pos, adm, base⟩, main⟩ := exists_family (s := Case.s (r := r)) (fun i => action i.A.divisible i.c.R) (H := fun _ => h₀)
    (ν := fun i (X : i.𝔸.Mod i.c.R) => ‖X‖) (fun _ => hasKoszul _ _) (fun _ => isLength_h₀ _) (fun z K i => Centred i z K) fun δ pos e p e' p' => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := exists_base s (by simp [s]) moment std pos {e, e'} (by simp [p, p'])
    exact ⟨z, near, adm, K, K0, W, W0, fun i => (h i).imp fun _ ⟨a, b, m⟩ => ⟨a, b e (by simp), b e' (by simp), m⟩⟩
  choose σ centred g turns using base
  obtain empty | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Case r)
  · exact .inl empty.elim
  have side b := side_ideal (σ := σ) (𝓕 := regulars r b) (φ := 1 / 10) (b := b) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => (centred c).2 b X h⟩ g K0 adm (fun v d => by simp [(centred c).1 v d]) good pos turns (by simp)
  choose K h using fun b => (side b : ∃ _, _)
  exact .inr ⟨C, max (K true) (K false), fun i => ⟨τ i, good i, mass i, fun b X k => h b i X fun a l => k a (l.trans (by cases b <;> simp)),
    fun θ m ε p ζ q => main θ m ε p ζ q i⟩⟩

end FormsAsCovers.Summit.Transport.Frame
