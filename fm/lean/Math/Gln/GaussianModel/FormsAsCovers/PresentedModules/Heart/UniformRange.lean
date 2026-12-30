import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.IdealConditionConstant
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.RegularComplexes

namespace FormsAsCovers.Language
open FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Ordinary FormsAsCovers.Hall.Angles.Regular

section
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology MeasureTheory
variable {r : ℕ} {𝒮 : Stock}

private theorem exists_explicit'' {ι : Type*} {s : ι → Setting r} (α : ∀ i, Action 𝒮 (s i)) {H ν : ∀ i, (s i).D → ℝ} (koszul : ∀ i, HasKoszul (s i)) (len : ∀ i, IsLength (H i))
    (P : CentralCharge r → ℝ → ∀ i, Stability (s i).D → Prop)
    (base : ∀ δ > 0, ∀ e > 0, ∀ e' > 0, ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0, ∀ i, ∃ σ, Good σ z K ∧ Sees σ e W (H i) ∧ Sees σ e' W (H i) ∧
      P z K i σ ∧ ∀ X, σ.mass X ≤ K * ν i X ∧ ν i X ≤ K * σ.mass X) :
    ∃ (C : ℝ) (τ : ∀ i, Stability (s i).D), (∀ i, Good (τ i) (ideal r) (idealBound r)) ∧ (∀ i X, (τ i).mass X ≤ C * ν i X ∧ ν i X ≤ C * (τ i).mass X) ∧
      (∃ z, ∃ K > 0, ∃ ξ > 0, Admissible z ∧ ∀ i, ∃ σ, P z K i σ ∧ Good σ z K ∧ ∀ ρ w, ImChain ξ σ z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) ∧
      ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), ∀ i, Computes (τ i) θ ε fun X => H i ((α i).apply V X) / N := by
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
    quarter.eventually_all.2 fun θ (e : _ = _) => exists_computes r 𝒮 (θ := θ) (ε := 1 / 100) (by angles) (by simp) K0).exists_gt
  obtain ⟨e₀, e0, l₀⟩ := exists_pos_rat_lt δ0
  obtain ⟨z₀, near₀, adm₀, K, Kp, W₀, W0, ξ₀, ξ0, C, h⟩ := level δ₀ δ0 e₀ e0 e₀ e0
  choose σ₀ τ g₀ sees₀ _ good turns₀ extra mass using h
  refine ⟨C, τ, fun i => good_mono (good i) big, mass, ⟨_, _, Kp, _, ξ0, adm₀, fun i => ⟨_, extra i, g₀ i, fun _ _ c => (turns₀ i _ _ c).mono small⟩⟩, fun θ m ε pos => ?_⟩
  obtain ⟨δ, δ1, le, fine⟩ := ((eventually_le_nhds δ0).and (exists_computes r 𝒮 m pos K0)).exists_gt
  obtain ⟨e, e1, l⟩ := exists_pos_rat_lt δ1
  obtain ⟨z, near, adm, K', K1, W, W1, ξ, ξ1, _, h⟩ := level δ δ1 e₀ e0 e e1
  obtain ⟨V, N, N0, fine⟩ := fine e ((abs_of_pos (mod_cast e1)).trans_le l.le) (fun _ => z) (fun _ => near) (fun _ => adm) K' K1 ξ ξ1 W W1
  refine ⟨V, N, N0, fun i => ?_⟩
  obtain ⟨σ, ρ, g, sees, sees', g', turns, -⟩ := h i
  suffices Alike (τ i) ρ from this.eq (funext fun X => ((good i).Z X).trans (g'.Z X).symm) ▸ fine _ (α i) _ σ ρ true (koszul i) (len i) g sees' g' turns
  intro θ m X J
  obtain ⟨V, N, -, h⟩ := coarse θ m e₀ ((abs_of_pos (mod_cast e0)).trans_le l₀.le) (Bool.rec z₀ z) (Bool.rec near₀ (near.trans_le le)) (Bool.rec adm₀ adm)
    (max K K') (by positivity) (min ξ₀ ξ) (by positivity) (max W₀ W) (by positivity)
  have a := h _ (α i) _ _ _ false (koszul i) (len i) (good_mono (g₀ i) (by simp)) ((sees₀ i).mono (by simp)) (good i) (fun _ _ c => turns₀ i _ _ (c.mono (by simp))) X J
  have b := h _ (α i) _ _ _ true (koszul i) (len i) (good_mono g (by simp)) (sees.mono (by simp)) g' (fun _ _ c => (turns _ _ (c.mono (by simp))).mono le) X J
  refine (Finset.sum_le_sum fun j _ => dist_triangle_left ((τ i).rk _ X) (ρ.rk _ X) (H i ((α i).apply V (X⟦j⟧)) / N)).trans ?_
  simp only [Finset.sum_add_distrib, Real.dist_eq]; linarith only [a, b]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : RamanujanBound.Axes 𝒜 r}

section
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand
variable {R : Type} [Ring R] [BigLength R]

def RegularWithin (d : Divisible 𝔸) (K : ℝ) (X : 𝔸.Mod R) : Prop := ∀ a : ℚ, |(a : ℝ)| ≤ K → ∀ j ≠ 0, X.obj.hl (d.deg a) j = 0

private def Centred (l : Levels 𝔸) (z : CentralCharge r) (K : ℝ) (σ : Stability (l.divisible.setting R one_pos).D) : Prop :=
  (∀ v, der v = 0 → z v = v 0) ∧ ∀ X : 𝔸.Mod R, RegularWithin l.divisible K X → σ.Between (-1) 1 X

private theorem exists_base [NeZero r] (l : Levels 𝔸) (s : Scale r) (v : 1 ≤ s.v) (moment : 0 < ∑ n, (s.coef n).im * n.1)
    (std : ∀ 𝔸' : Axes 𝒜 r, (∀ n ≥ l.g, 𝔸'.Good (selfMod 𝒜) (n • 𝔸'.h)) → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸'.Mod R), Standard s σ)
    {δ : ℝ} (pos : 0 < δ) (E : Finset ℚ) (E0 : ∀ e ∈ E, 0 < e) : ∃ z, dist z (charge r 1) < δ ∧ Admissible z ∧ ∃ K > 0, ∃ W ≥ 0,
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (l.divisible.setting R one_pos).D, Regular.Good σ z K ∧ (∀ e ∈ E, Sees σ e W h₀) ∧
      Centred l z K σ ∧ ∀ X : 𝔸.Mod R, σ.mass X ≤ K * ‖X‖ ∧ ‖X‖ ≤ K * σ.mass X := by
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
  obtain ⟨𝔸', deg, no, no', reg⟩ := l.axes L⁻¹ (inv_pos.2 L0)
  let d : Divisible 𝔸' := ⟨l.deg.comp (.mulLeft L⁻¹), by simp [deg], fun a p =>
    (l.divisible.sections _ (mul_pos (inv_pos.2 L0) p)).imp fun _ k => ⟨k.1, fun i => pow_mem_of_noZero (𝔸'.central i) (no' i) k.2⟩⟩
  have same (a) : d.deg (L * a) = l.divisible.deg (1 * a) := congrArg l.deg (by simp [L0.ne'])
  obtain ⟨K₀, K0, good⟩ := good_standard s v L0
  obtain ⟨C, up⟩ := exists_norm_le 𝔸 𝔸'
  obtain ⟨C', down⟩ := exists_norm_le 𝔸' 𝔸
  obtain ⟨K, ⟨k₀, wide⟩, k₁, k₂⟩ := (((eventually_ge_atTop K₀).and
    ((Finset.Icc s.b₀ s.b₁).eventually_all.2 fun n _ => eventually_ge_atTop |((n • L⁻¹ : ℚ) : ℝ)|)).and ((eventually_ge_atTop ((∑ n, (s.coef n).re)⁻¹ * s.C * C)).and
    (eventually_ge_atTop (C' * s.C * ∑ n, (s.coef n).re)))).exists
  obtain ⟨W, W0, hW⟩ := ((eventually_ge_atTop (0 : ℝ)).and (E.eventually_all.2 fun e _ =>
    (eventually_ge_atTop (rowBound r (-m e) : ℝ)).and (eventually_ge_atTop (rowBound r (m e) : ℝ)))).exists
  refine ⟨_, near, admissible_scaled moment L0, K, K0.trans_le k₀, 2 * W * s.C * ∑ n, (s.coef n).re, by positivity, fun R _ _ _ => ?_⟩
  obtain ⟨σ, st⟩ := std 𝔸' reg R
  obtain ⟨F, _, _, _, hl, tw⟩ := exists_equivalence R no no'
  refine ⟨(σ.scale _ (inv_pos.2 N0)).comap F, good_mono (good_comap (s := l.divisible.setting R one_pos) (good d st) F (fun a X => ?_) fun X => ?_) k₀, fun e mem Y => ?_,
    ⟨fun v z => ?_, fun X z => ?_⟩, fun X => ?_⟩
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
    refine (total_stray (F.obj Y)).mono (fun j => by rw [chi, hl]; exact (congrArg (|· - _|) (h₀_shift Y j)).le) ?_
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_sub, zero_add] at le
    simp only [Stability.mass_comap, σ.mass_scale, ← mul_add, mul_assoc, mul_inv_cancel_left₀ N0.ne']
    rw [mul_add, mul_add]
    exact mul_le_mul_of_nonneg_left (le.trans (add_le_add (mul_le_mul (hW e mem).1 (st.norm_le _) (by simp) W0) (mul_le_mul (hW e mem).2 (st.norm_le _) (by simp) W0)))
      zero_le_two
  · simp only [scaled_apply, Regular.move, quot_eq (v := v) _ (by simp [z]), z, smul_zero, add_zero, ← Finset.sum_mul, sum_eq, ← Complex.ofReal_mul,
      inv_mul_cancel_left₀ N0.ne']
  · have zero {J : Set ℤ} (n : 0 ∉ J) : (F.obj X).obj.hsum s J = 0 :=
      Finset.sum_eq_zero fun k m => ENNReal.tsum_eq_zero.2 fun j => by
        have := z _ (wide k m) j (ne_of_mem_of_not_mem j.2 n); rw [map_zsmul] at this; simpa [hl, deg, Levels.divisible] using this
    exact ⟨show σ.above _ _ from (σ.mass_lo_eq_zero.1 (le_antisymm ((st.mass_lo_le _).trans (by rw [zero (by simp)]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le]),
      show σ.below _ _ from (σ.mass_hi_eq_zero.1 (le_antisymm ((st.mass_hi_le _).trans (by rw [zero (by simp)]; simp)) (σ.mass_nonneg _))).mono (by linarith only [s.le])⟩
  · have := FinPart.norm_nonneg X; have := σ.mass_nonneg (F.obj X)
    simp only [Stability.mass_comap, σ.mass_scale]
    exact ⟨by grw [st.mass_le, up R X _ (hl X), ← k₁]; linarith only,
      by grw [down R (F.obj X) X fun _ _ => (hl ..).symm, st.norm_le, ← k₂]; exact le_of_eq (by field_simp)⟩

end

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

def regulars (d : Divisible 𝔸) : Filter (Σ c : Coeffs, (d.setting c.R one_pos).D) where
  sets := {s | ∃ K, ∀ (c : Coeffs) (X : 𝔸.Mod c.R), RegularWithin d K X → ⟨c, X⟩ ∈ s}
  univ_sets := ⟨0, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨K, h⟩ l => ⟨K, fun c X k => l (h c X k)⟩
  inter_sets := fun ⟨K, a⟩ ⟨L, b⟩ => ⟨max K L, fun c X k => ⟨a c X fun x l => k x (le_max_of_le_left l), b c X fun x l => k x (le_max_of_le_right l)⟩⟩

theorem RegularWithin.twist {R : Type} [Ring R] [BigLength R] {d : Divisible 𝔸} {K} {X : 𝔸.Mod R} {a : ℚ} (h : RegularWithin d (K + |(a : ℝ)|) X) :
    RegularWithin d K (((d.setting R one_pos).T a).obj X) := fun b l j n => by
  simpa using h (b + a) (by push_cast; grw [abs_add_le, l]) j n

theorem exists_uniform [NeZero r] (l : Levels 𝔸) : ∃ (C : ℝ) (τ : ∀ c : Coeffs, Stability (l.divisible.setting c.R one_pos).D),
    (∀ c, Regular.Good (τ c) (ideal r) (idealBound r)) ∧ (∀ c (X : 𝔸.Mod c.R), (τ c).mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * (τ c).mass X) ∧
    (∀ ξ > 0, ∃ K, ∀ c (X : 𝔸.Mod c.R), RegularWithin l.divisible K X → (τ c).Between (-(2 * (r + 1) * π) - ξ) (-(2 * (r + 1) * π) + ξ) X) ∧
    ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∃ V : Construction (centralSectionMatrices l.divisible), ∃ N > (0 : ℝ), ∀ c, Computes (τ c) θ ε fun X => h₀ ((action l.divisible c.R).apply V X) / N := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r l.g
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  ·
    have z (c : Coeffs) (X : 𝔸.Mod c.R) : IsZero X := FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
    have m (c : Coeffs) (σ : Stability (𝔸.Mod c.R)) (X) := σ.mass_zero (z c X)
    obtain ⟨K, -, good⟩ := good_standard s (by simp [s]) one_pos
    choose τ g using fun c : Coeffs => (⟨_, good l.divisible (std s v.le_succ 𝔸 l.regular c.R).choose_spec⟩ :
      ∃ τ : Stability (l.divisible.setting c.R one_pos).D, Regular.Good τ (scaled s ((1 : ℚ) : ℝ)⁻¹) K)
    have χ (c : Coeffs) (X) := (l.divisible.setting c.R one_pos).additive.zero (z c X)
    exact ⟨0, τ, fun c => ⟨fun X => by rw [χ, map_zero]; exact (τ c).additive.zero (z c X), (g c).complete, le_max_right .., fun X => by rw [χ, m]; simp, (g c).rough⟩,
      fun c X => by simpa [m] using (std s v.le_succ 𝔸 l.regular c.R).choose_spec.norm_le X, 
      fun _ _ => ⟨0, fun c _ _ => ⟨.zero (z c _), .zero (z c _)⟩⟩, fun _ _ _ _ => ⟨⟨[], by simp⟩, 1, one_pos, fun c X J => by
        have k (θ) : (τ c).rk θ X = 0 := (((τ c).rk_le_mass ..).trans (m ..).le).antisymm (Stability.rk_nonneg ..)
        simp [m, k, (isLength_h₀ l.divisible).zero (z c _)]⟩⟩
  obtain ⟨C, τ, good, mass, base, main⟩ := exists_explicit'' (fun c : Coeffs => action l.divisible c.R) (H := fun _ => h₀) (ν := fun c (X : 𝔸.Mod c.R) => ‖X‖) (fun _ => hasKoszul _ _)
    (fun _ => isLength_h₀ _) (fun z K _ => Centred l z K) fun δ pos e p e' p' => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := exists_base l s (by simp [s]) moment (fun 𝔸' => std s v.le_succ 𝔸') pos {e, e'} (by simp [p, p'])
    exact ⟨z, near, adm, K, K0, W, W0, fun c => (h c.R).imp fun _ ⟨a, b, m⟩ => ⟨a, b e (by simp), b e' (by simp), m⟩⟩
  refine ⟨C, τ, good, mass, fun ξ small => ?_, main⟩
  obtain ⟨z, K, K0, _, pos, adm, base⟩ := base
  choose σ centred g turns using base
  obtain empty | ⟨⟨c⟩⟩ := isEmpty_or_nonempty Coeffs
  · exact ⟨0, empty.elim⟩
  exact EventuallyAnglesNear.ideal (σ := σ) (𝓕 := regulars l.divisible) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => Slicing.Between.mono ((centred c).2 X h)⟩ g K0 adm (fun v d => by simp [(centred c).1 v d]) good pos turns small

end FormsAsCovers.Language
