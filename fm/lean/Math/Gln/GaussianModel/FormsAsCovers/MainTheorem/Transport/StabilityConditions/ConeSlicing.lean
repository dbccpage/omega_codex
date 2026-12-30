import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FunctorImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate (Moves)
open scoped ENNReal Polynomial

variable {G B S : Type} [AddCommGroup G]

def op (h : G) : ℝ[X] →ₐ[ℝ] (G → ℝ) →L[ℝ] G → ℝ := Polynomial.aeval (.pi fun g => .proj (g + h))

theorem op_pow (h : G) (n : ℕ) (f g) : op h (.X ^ n) f g = f (g + n • h) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih => rw [pow_succ, map_mul]; exact (ih _).trans (by simp [op, add_smul, add_assoc])

theorem op_monomial (h : G) (n c f g) : op h (.monomial n c) f g = c * f (g + n • h) := by
  rw [← Polynomial.smul_X_eq_monomial, map_smul, ← op_pow h n f]; rfl

theorem exists_quot (r : ℕ) {p : ℝ[X]} (n : p.eval 1 ≠ 0) (q) : ∃ u : ℝ[X], u.natDegree < r + 1 ∧ (.X - .C 1) ^ (r + 1) ∣ u * p - q := by
  obtain ⟨a, b, e⟩ := ((Polynomial.irreducible_X_sub_C 1).coprime_iff_not_dvd.2 (mt Polynomial.dvd_iff_isRoot.1 n)).pow_left (m := r + 1)
  have m := (Polynomial.monic_X_sub_C (1 : ℝ)).pow (r + 1)
  have d : ((.X - .C 1 : ℝ[X]) ^ (r + 1)).natDegree = r + 1 := by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  generalize (.X - .C 1 : ℝ[X]) ^ (r + 1) = v at *
  exact ⟨(q * b) %ₘ v, d ▸ Polynomial.natDegree_modByMonic_lt _ m (by rintro rfl; simp at d), -(q * a) - (q * b) /ₘ v * p,
    by rw [Polynomial.modByMonic_eq_sub_mul_div]; linear_combination q * e⟩

theorem tendsto_of_le {f : ℕ → ℝ} {c : ℝ} (l : ∀ n, |f n| ≤ c * (1 / (n + 1))) : Tendsto f (hyperfilter ℕ) (𝓝 0) :=
  squeeze_zero_norm l (mul_zero c ▸ (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)

variable [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r m : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ σ' : Stability (𝔸.Mod R)} {a g h k : G} {θ ε κ x c w C K : ℝ} {X Y Z E : 𝔸.Mod R}
  {𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)} {z : Fin (r + 1) → ℂ}

def turned (z : Fin (r + 1) → ℂ) (m : ℕ) (θ : ℝ) : ℝ[X] := ∑ n, .monomial (n.1 * m) ((z n).re * cos θ + (z n).im * sin θ)

theorem eval_turned (e : ∑ n, z n = 1) : (turned z m θ).eval 1 = cos θ := by
  simp only [turned, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  simp [sum_add_distrib, ← sum_mul, ← Complex.re_sum, ← Complex.im_sum, e]

def quadrant (σ : Stability (𝔸.Mod R)) (θ : ℝ) (X : 𝔸.Mod R) : 𝔸.Mod R := σ.hi (θ - π / 4) (σ.lo (θ + π / 4) X)

theorem between_quadrant (σ : Stability (𝔸.Mod R)) (θ X) : σ.Between (θ - π / 4) (θ + π / 4) (quadrant σ θ X) := (σ.cuts _ X).below.between_hi _

def angle (i : ℤ × Bool) : ℝ := (bif i.2 then π / 4 else -(π / 4)) + i.1 * π

theorem cos_angle (i) : cos (angle i) ≠ 0 := by obtain ⟨_, _ | _⟩ := i <;> simp [angle, cos_add_int_mul_pi, zpow_ne_zero]

theorem sum_quadrant (σ : Stability (𝔸.Mod R)) {ζ : 𝔸.Mod R → ℝ} (add : TriAdditive ζ) (X) :
    ∀ᶠ N : ℕ in atTop, ∑ i ∈ Icc (-N : ℤ) N ×ˢ univ, ζ (quadrant σ (angle i) X) = ζ X := by
  obtain ⟨b, -, h⟩ := σ.exists_between X
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos).eventually_ge_atTop b] with N big
  let f (n : ℤ) := ζ (σ.lo (n * π - π / 2) X)
  have one θ : ζ (quadrant σ θ X) = ζ (σ.lo (θ + π / 4) X) - ζ (σ.lo (θ - π / 4) X) := 
    eq_sub_of_add_eq' (add (σ.cuts_lo (show θ - π / 4 ≤ θ + π / 4 by angles) X).isExt).symm
  have e (n : ℤ) : ∑ b, ζ (quadrant σ (angle (n, b)) X) = f (n + 1) - f n := by simp only [Fintype.sum_bool, one, f, angle, cond]; push_cast; ring_nf
  rw [sum_product, Int.Icc_eq_finset_map, sum_map, show (N + 1 - -N : ℤ).toNat = 2 * N + 1 by omega]
  refine .trans (sum_congr rfl fun _ _ => by rw [e]; simp [add_assoc]) ((sum_range_sub (fun k => f (-N + k)) (2 * N + 1)).trans ?_)
  simp only [f]
  rw [add.iso (h.below.mono (θ := (-N + (2 * N + 1 : ℕ) : ℤ) * π - π / 2)).loIso, add.zero (isZero_lo.2 h.above.mono), sub_zero]

def near (r : ℕ) : Finset (ℤ × Bool) := Icc (-(6 * r + 9) : ℤ) (6 * r + 9) ×ˢ univ

theorem abs_chi_le_row (X : 𝔸.Mod R) (a) : |X.obj.chi a| ≤ Tests.Mods.row X a := by
  have := abs_chi_le X a; have := len_nonneg ((coh 0 X).obj a); unfold irreg at *; grind

variable [Module ℝ G] {A : Rich 𝔸}

theorem op_chi (nef : h ∈ A.nef) (X : 𝔸.Mod R) : op h ((.X - .C 1) ^ (r + 1)) X.obj.chi = 0 := by
  obtain ⟨N, rfl, k⟩ := A.koszul nef X
  have e (n : ℕ) (f : G → ℝ) (a) : op h ((.X - .C 1) ^ n) f a = (fwdDiff 1)^[n] (fun j : ℕ => f (a + j • h)) 0 := by
    induction n generalizing f with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul]; refine (ih _).trans (congrArg ((fwdDiff 1)^[n] · 0) (funext fun _ => by simp [op, fwdDiff, add_smul, add_assoc]))
  exact funext fun a => (e ..).trans (by
    simpa only [chi_shift, zero_add] using! congrFun (Thick.koszul_fwdDiff (ζ := (·.obj.chi 0)) (GenericFibreTheory.Test.additive_chi 0) k a) 0)

theorem IsSharp.proj_tw (f : IsSharp A ((m : ℝ) • h) C z σ) (θ g X) : σ.proj θ ((tw 𝔸 R g).obj X) = op h (turned z m θ) X.obj.chi g := by
  simp only [turned, map_sum, _root_.sum_apply, Finset.sum_apply, op_monomial, Stability.proj, f.charge, chi_shift, Complex.re_sum, Complex.im_sum, mul_sum, sum_mul,
    ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [show n.1 • (m : ℝ) • h + g = g + (n.1 * m) • h by module]; simp; ring

theorem Below.chi (b : Below A h c w X E) (nef : h ∈ A.nef) (d : Dom A (K • h) g) : |w * X.obj.chi g| ≤ cost r K * (c * Transport.size h E) := by
  have := b.pos; have := cost_twist_constant_pos r K
  grw [abs_mul, abs_of_pos b.pos, abs_chi_le_row, row_le nef d, mul_left_comm, b.size]

variable (A) in
def IsLimit (𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)) (h : G) (K c : ℝ) (E : 𝔸.Mod R) (P : G → ℝ) : Prop := ∃ (w : ℕ → ℝ) (F : ℕ → 𝔸.Mod R) (x : ℝ),
  (∀ n, Below A h c (w n) (F n) E ∧ IsNearlyRegularComplex A 𝒟 (K • h) (x * (1 / (n + 1)) / w n) (F n)) ∧ Tendsto (fun n => w n • (F n).obj.chi) (hyperfilter ℕ) (𝓝 P)

theorem neat_twist_of_irreg_le {T} (d : ∀ δ ∈ 𝒟, IsDefect T δ) (ample : IsAmple A h) {s : ℝ} (l : K < s) (reg : ∀ a, Dom A (((r + 5) * (K + s)) • h) a → irreg X a ≤ x)
    (one : ∀ δ ∈ 𝒟, stray δ (coh 0 X) 0 ≤ x) : IsNearlyRegularComplex A 𝒟 (K • h) ((r + 1 + defectConstantCost r) * x) ((tw 𝔸 R (s • h)).obj X) := fun a m => by
  have k : IsAmple A (a + s • h) := by convert (ample.smul (sub_pos.2 l)).add m.1 using 1; module
  have e (p : ℤ) (l : |p| ≤ r + 5) : irreg X (p • (a + s • h) + 0) ≤ x := reg _ <|
    ((Dom.of_abs (x := p) (y := r + 5) k.nef (mod_cast l)).mono (by convert A.nef.smul_mem (r := (r + 5 : ℝ)) (by positivity) m.2 using 1; module)).congr rfl
  have i : irreg X (a + s • h) ≤ x := by simpa using e 1 (by simp; omega)
  have x0 := (irreg_nonneg ..).trans i
  have c0 : 0 ≤ defectConstantCost r := by unfold defectConstantCost; positivity
  refine ⟨irreg_tw.trans_le (i.trans (le_mul_of_one_le_left x0 (by linarith))), fun δ m => ?_⟩
  rw [(d δ m).stray_tw]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have := ((d δ m).generate k.axes rfl _).trans (add_le_add le_rfl (defect_le (𝔸' := k.axes) e))
  rw [zero_add, IsAmple.axes_h] at this
  grw [this, (d δ m).ofReal, one δ m, add_mul _ _ x, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := r + 1) (by positivity)]
  norm_cast

theorem exists_second (f : IsSharp A k C z σ) {u v : G} (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A u g} δ) {y : ℝ} (y0 : 0 < y) (l : C * y ≤ 3 / 4) (hu : u = y • k) (hv : v = u + u)
    (n : cos θ ≠ 0) (p : 0 < ε) : ∃ (k' : G) (L : Lens A σ θ ε k'), ∃ c ≥ 0, ∀ {X Y Z x}, 0 ≤ x → IsExt X Y Z → IsNearlyRegularComplex A 𝒟 v x X → IsNearlyRegularComplex A 𝒟 v x Y → ∀ δ ∈ 𝒟,
      L.w * stray δ (coh 0 (L.on (quadrant σ θ Z))) 0 ≤ c * x + ε * (2 * (C * cost r y * (C * σ.mass Z))) := by
  subst hv hu
  obtain ⟨L⟩ := f.lens n p (δ := (4 * (r + 1) : ℝ)⁻¹ * y) (by positivity)
  have nef := A.nef.smul_mem y0.le f.ample.nef
  obtain ⟨c, c0, h⟩ := L.exists_cone d (A.nef.smul_mem (by positivity) f.ample.nef) nef
  have := L.pos; have := pi_gt_three; have := f.one_le; have := cost_twist_constant_pos r y
  refine ⟨_, L, L.w * c, by positivity, fun {X Y Z x} x0 t a b δ m => ?_⟩
  have top := σ.cuts (θ + π / 4) Z; have bottom := σ.cuts (θ - π / 4) (σ.lo (θ + π / 4) Z)
  grw [(d δ m).stray_iso (L.iso _), quadrant, L.stray_quot f p.le y0.le bottom.isExt (d δ m) (.zero nef) (bottom.below.mono (by linarith)),
    L.stray_sub f p.le y0.le top.isExt (d δ m) (.zero (by simp)) (top.above.mono (by linarith)),
    h x0 t a b (.zero (by rw [smul_smul, mul_inv_cancel_left₀ (by positivity)]; simp)) δ m, f.le_mass, f.le_mass, σ.mass_hi_le, σ.mass_lo_le, σ.mass_lo_le]
  linarith

theorem IsSharp.quadrant (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ) (θ X) : Below A h (2 * cutCostErrorConstant r C * (cutCostErrorConstant r C + 1)) 1 (quadrant σ θ X) X := by
  have one θ X := f.cut M (σ.cuts θ X).isExt (σ.cuts θ X).below.mono (σ.cuts θ X).above
  simpa only [mul_one] using! ((one (θ - π / 4) _).third (σ.cuts ..).isExt).trans (one (θ + π / 4) X)

def partCostConstant (r m : ℕ) (C : ℝ) : ℝ := 2 * lensCostConstant r C * (cost r 1 * (2 * (2 * cutCostErrorConstant r C * (cutCostErrorConstant r C + 1)) * lensCostConstant r C * cost r m))

section
variable (f : IsSharp A h C z σ) (f' : IsSharp A ((m : ℝ) • h) C z σ') (M : Moves 𝒜 .univ) (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A (κ • h) g} δ)
  (κ0 : 0 < κ) (small : C * κ ≤ 1 / 12) (m1 : (1 : ℝ) ≤ m) (t : IsExt X Y E)
  (seen : ∀ W ∈ [X, Y], Seen A σ 𝒟 (κ • h) ((2 * κ) • h) W ∧ σ.Between (-(2 * π / 3)) (π / 6) W)
include f f' M d κ0 small m1 t seen

set_option maxHeartbeats 800000 in
theorem exists_slices : ∃ Q : ℤ × Bool → G → ℝ, ∑ i ∈ near r, Q i = op h (turned z 1 (-(π / 4))) E.obj.chi ∧ ∀ i ∈ near r, op h ((.X - .C 1) ^ (r + 1)) (Q i) = 0 ∧
    ∀ (K T : ℝ) (s : ℕ), 0 ≤ K → K < s → s ≤ T → C * ((r + 5) * (K + s) / m) ≤ 3 / 4 →
      IsLimit A 𝒟 h K (2 * partCostConstant r m C * cost r T) E (op h (.X ^ s * turned z m (angle i)) (Q i)) := by
  have nef := f.ample.nef; have C1 := f.one_le; have := pi_gt_three
  have e0 (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have e1 (n : ℕ) : (1 / (n + 1) : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
  choose _ L' c c0 second using fun n i => exists_second (v := (2 * κ) • h) f' d (y := κ / m) (by positivity) (by grw [← m1]; linarith)
    (by rw [smul_smul]; field_simp) (by module) (cos_angle i) (e0 n)
  choose c' c1 far using fun n b => f'.exists_far (𝒟 := 𝒟) (κ := 2 * κ / m) (cos_angle (0, b)) (by cases b <;> simp [angle, abs_le] <;> constructor <;> linarith) (e0 n) (by positivity)
  rw [show (2 * κ / m) • (m : ℝ) • h = (2 * κ) • h by rw [smul_smul]; field_simp] at far
  choose x x0 l l' using fun n => (((near r).eventually_all.2 fun i _ => Hall.Angles.Ordinary.small_mul (c n i) (e0 n)).and
    (eventually_all.2 fun b => Hall.Angles.Ordinary.small_mul (c' n b) (e0 n))).exists_gt
  have neat W w n := (seen W w).1.eventually_isNearlyRegularComplex f d κ0.le small (seen W w).2 (x0 n)
  choose ε ε0 ε1 obj577 obj578 using fun n => (eventually_mem_nhdsWithin.and (((eventually_le_nhds (e0 n)).filter_mono nhdsWithin_le_nhds).and
    ((neat X (by simp) n).and (neat Y (by simp) n)))).exists
  have L n := (f.lens (θ := -(π / 4)) (by simp) (ε0 n) κ0).some
  have w0 n := (L n).pos
  replace second n i := second n i (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  replace far n b := far n b (div_pos (x0 n) (w0 n)).le ((L n).ext t) (obj577 n _) (obj578 n _)
  have below n := (L n).below f M ((ε1 n).trans (e1 n)) E
  have first g : Tendsto (fun n => (L n).w * ((L n).on E).obj.chi g) (hyperfilter ℕ) (𝓝 (op h (turned z 1 (-(π / 4))) E.obj.chi g)) := by
    rw [← IsSharp.proj_tw (A := A) (C := C) (σ := σ) (by simpa using f), ← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_le fun n => ((L n).euler E g).trans ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left (ε1 n) (σ.mass_nonneg _)))
  obtain ⟨⟨w, ew⟩, Z, eZ⟩ : (∃ w : ℕ → ℝ, ∀ n, (L n).w = w n) ∧ ∃ Z : ℕ → _, ∀ n, (L n).on E = Z n := ⟨⟨_, fun _ => rfl⟩, _, fun _ => rfl⟩
  simp only [ew, eZ] at w0 second far below first
  clear ew eZ L obj577 obj578 neat ε0 ε1 seen t
  obtain ⟨μ, mass⟩ : ∃ μ, ∀ n, w n * σ'.mass (Z n) ≤ μ := ⟨C * (cost r m * (lensCostConstant r C * size h E)), fun n => by
    have := w0 n; have := cost_twist_constant_pos r m
    grw [f'.mass_le, size_le nef (.refl f'.ample.nef), ← (below n).size]; linarith⟩
  have tmass {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) n θ : w n * σ'.mass ((tw 𝔸 R g).obj (quadrant σ' θ (Z n))) ≤ C * cost r K * C * μ := by
    have := w0 n; have := cost_twist_constant_pos r K
    grw [f'.mass_tw d, f'.le_mass, quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith
  have chi {K : ℝ} {g} (d : Dom A (K • (m : ℝ) • h) g) (X : 𝔸.Mod R) : |X.obj.chi g| ≤ cost r K * C * σ'.mass X := by
    have := cost_twist_constant_pos r K; grw [abs_chi_le_row, row_le f'.ample.nef d, f'.le_mass, mul_assoc]
  choose K dom using fun g => (f'.ample.eventually g).exists
  have this i g : ∃ q, Tendsto (fun n => w n * (quadrant σ' (angle i) (Z n)).obj.chi g) (hyperfilter ℕ) (𝓝 q) :=
    ((isCompact_closedBall (0 : ℝ) (cost r (K g) * C * μ)).ultrafilter_le_nhds' ((hyperfilter ℕ).map _) (Eventually.of_forall (f := (hyperfilter ℕ).1) fun n => by
      have := w0 n; have := cost_twist_constant_pos r (K g)
      refine mem_closedBall_zero_iff.2 ?_
      grw [norm_eq_abs, abs_mul, abs_of_pos (w0 n), chi (dom g), quadrant, σ'.mass_hi_le, σ'.mass_lo_le, ← mass n]; linarith)).imp fun _ => And.right
  choose Q lim using this
  have lims i : Tendsto (fun n => w n • (quadrant σ' (angle i) (Z n)).obj.chi) (hyperfilter ℕ) (𝓝 (Q i)) := tendsto_pi_nhds.2 (lim i)
  refine ⟨Q, funext fun g => ?_, fun i mem => ⟨tendsto_nhds_unique (((op h _).continuous.tendsto _).comp (lims i))
    (tendsto_const_nhds.congr fun n => by rw [Function.comp_apply, map_smul, op_chi nef, smul_zero]), fun K' T s K0 lt le long => ?_⟩⟩
  · rw [Finset.sum_apply, eq_comm, ← sub_eq_zero]
    refine tendsto_nhds_unique ((first g).sub (tendsto_finsetSum _ fun i _ => lim i g)) (tendsto_of_le (c := cost r (K g) * C * 4 * (μ + 1)) fun n => ?_)
    obtain ⟨N, e, big⟩ := ((sum_quadrant σ' (GenericFibreTheory.Test.additive_chi g) (Z n)).and (eventually_ge_atTop (6 * r + 9))).exists
    have := w0 n; have := cost_twist_constant_pos r (K g)
    have one θ : |(quadrant σ' θ (Z n)).obj.chi g| ≤ cost r (K g) * C * (2 * σ'.rk θ (Z n)) := by
      grw [chi (dom g), Rate.Fast.mass_le_two_mul (θ := θ) (between_quadrant ..).mono, ← σ'.rk_eq_proj (between_quadrant ..).mono, quadrant, σ'.rk_hi_le, σ'.rk_lo_le]
    have two b : w n * ∑ j ∈ Icc (-N : ℤ) N \ Icc (-(6 * r + 9) : ℤ) (6 * r + 9), σ'.rk (angle (j, b)) (Z n) ≤ (μ + 1) * (1 / (n + 1)) := by
      rw [sum_congr rfl fun j _ => by rw [show angle (j, b) = angle (0, b) + j * π by simp [angle]]]
      grw [far n b _ fun j m => by simp at m; grind, add_one_mul, ← mass n, mul_add]
      exact add_le_add (by linarith) (le_of_eq_of_le (by field_simp) (l' n b).le)
    beta_reduce at e
    rw [← mul_sum, ← mul_sub, abs_mul, abs_of_pos (w0 n), ← e, near, sum_product, sum_product, ← sum_sdiff_eq_sub (Icc_subset_Icc (by omega) (by omega)), sum_comm]
    grw [Fintype.sum_bool, abs_add_le, abs_sum_le_sum_abs, abs_sum_le_sum_abs, sum_le_sum fun _ _ => one _, sum_le_sum fun _ _ => one _]
    simp only [← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (two true) (two false)) (show 0 ≤ cost r (K g) * C by positivity)]
  obtain ⟨y, l₁, l₂⟩ := exists_ge_ge (C * cost r ((r + 5) * (K' + s) / m) * C * μ) (1 + 2 * (C * cost r (κ / m) * C * μ))
  refine ⟨fun n => w n * (L' n i).w, fun n => (tw 𝔸 R ((s : ℝ) • h)).obj ((L' n i).on (quadrant σ' (angle i) (Z n))), (r + 1 + defectConstantCost r) * y, fun n => ⟨?_, ?_⟩, ?_⟩
  · have := (Below.twist nef (.of_abs (x := s) nef ((Nat.abs_cast s).trans_le le)) _).trans
      (((((L' n i).below f' M (e1 n) _).trans (f'.quadrant M (angle i) (Z n))).of_smul nef m1).trans (below n))
    rwa [mul_one, one_mul] at this
  · have p := mul_pos (w0 n) (L' n i).pos; have := w0 n; have := cost_twist_constant_pos r (κ / m)
    rw [mul_assoc, mul_div_assoc]
    refine neat_twist_of_irreg_le d f.ample lt (fun a e => (le_div_iff₀' p).2 ?_) fun δ e => (le_div_iff₀' p).2 ?_
    · replace e : Dom A (((r + 5) * (K' + s) / m) • (m : ℝ) • h) a := by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)]
      grw [mul_assoc, (L' n i).irreg_le (((f'.turns (by positivity) e).between (between_quadrant ..)).mono (by linarith) (by linarith)), mul_left_comm, tmass e, l₁, mul_comm]
    · grw [mul_assoc, second n i δ e, ← l₂, one_add_mul, ← mass n, mul_add]
      exact add_le_add (le_of_eq_of_le (by field_simp) (l n i mem).le) (by linarith)
  refine tendsto_pi_nhds.2 fun g => ?_
  have e := (tendsto_pi_nhds.1 (((op h (turned z m (angle i))).continuous.tendsto _).comp (lims i)) (g + s • h)).add <|
    tendsto_of_le (f := fun n => w n * ((L' n i).w * ((L' n i).on (quadrant σ' (angle i) (Z n))).obj.chi (g + s • h) -
      σ'.proj (angle i) ((tw 𝔸 R (g + s • h)).obj (quadrant σ' (angle i) (Z n)))))
      (c := C * cost r (K (g + s • h)) * C * μ) fun n => by
        have := w0 n
        grw [abs_mul, abs_of_pos this, (L' n i).euler, mul_left_comm, tmass (dom _), mul_comm]
  rw [map_mul]
  convert e using 2
  · simp only [Pi.smul_apply, smul_eq_mul, chi_shift, Function.comp_apply, map_smul, f'.proj_tw, Nat.cast_smul_eq_nsmul]; ring
  · exact (op_pow ..).trans (add_zero _).symm

end

end FormsAsCovers.Summit.Transport.Frame
