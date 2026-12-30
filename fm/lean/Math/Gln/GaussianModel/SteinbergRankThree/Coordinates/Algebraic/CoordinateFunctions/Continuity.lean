import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Value

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K : Lin} [Tensor K] {J : Type} [Fintype J] {ε c : ℝ}

namespace CoordinateFunctions

def gap (w w' : ℝ) (A A' : Option J → Addr → ℝ) : ℝ :=
  (2 * (|w ^ 3 - w' ^ 3| + ∑ a, massDist (A a) (A' a)) + |mass (A none) - mass (A' none)|) / mass (A none)

theorem gap_scale (p : 0 < c) (g : Addrˣ) (w w') (A A' : Option J → Addr → ℝ) :
    gap (c / modulus g * w) (c / modulus g * w') (fun a u => c * A a (u * g)) (fun a u => c * A' a (u * g)) = gap w w' A A' := by
  have m (A : Addr → ℝ) : (mass fun u => c * A (u * g)) = (c / modulus g) ^ 3 * mass A := by rw [mass_const_mul _ p.le, mass_comp_mul]; ring
  have d (A B : Addr → ℝ) : massDist (fun u => c * A (u * g)) (fun u => c * B (u * g)) = (c / modulus g) ^ 3 * massDist A B := by
    simp only [massDist, mul_sub, ← m, Pi.sup_def, Pi.inf_def, mul_max_of_nonneg _ _ p.le, mul_min_of_nonneg _ _ p.le]
  have k := pow_pos (div_pos p (modulus_pos g)) 3
  simp only [gap, m, d, mul_pow, ← mul_sub, abs_mul, abs_of_pos k, ← Finset.mul_sum, ← mul_add, mul_left_comm (2 : ℝ), mul_div_mul_left _ _ k.ne']

end CoordinateFunctions
open CoordinateFunctions

namespace Reader
variable (q : Reader K)

def moved (g : Addrˣ) (u : Addr) (t : ℝ) (a : Option (Fin q.n)) (x : Addr) : ℝ := Real.exp t * a.elim q.scaledThicknessAt (q.thickAt 0) (x * g + u)

theorem isThickness_elim : ∀ a : Option (Fin q.n), IsThickness (a.elim q.scaledThicknessAt (q.thickAt 0))
  | none => q.isThickness_scaledThicknessAt | some a => q.isThickness_thickAt 0 a

variable [Complete K]

theorem dist_valueOver_le [IsUltrametricDist F] (𝒜 : Adic σ F K) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (ζ g g' u u' s s' t t') :
    dist (((q.pull g u).scale s t).valueOver 𝒜 z ζ) (((q.pull g' u').scale s' t').valueOver 𝒜 z ζ) ≤
      √(2 * gap (Real.exp s * q.degreeAt 0) (Real.exp s' * q.degreeAt 0) (q.moved g u t) (q.moved g' u' t')) := by
  let μ (g u t X) (a : Option (Fin q.n)) : Mark F K := ⟨a.elim 0 fun _ => ζ, q.moved g u t a, a.elim X q.sub⟩
  have b (g u s t) : ((q.pull g u).scale s t).scaledThicknessAt = q.moved g u t none := scaledThicknessAt_scale ..
  have p (g u t) := b g u 0 t ▸ mass_scaledThicknessAt _
  have e (g u s t X) : ((q.pull g u).scale s t).withinAt 𝒜 z ζ X * mass (q.moved g u t none) =
      count 𝒜 z (Real.exp s * q.degreeAt 0) (range (μ g u t X)) - count 𝒜 z (Real.exp s * q.degreeAt 0) (range (μ g u t ⊥)) := by
    have : ((q.pull g u).scale s t).problem 0 ζ = range fun a => μ g u t X (some a) :=
      congrArg range (funext fun a => Mark.ext rfl (funext fun _ => mul_assoc ..) rfl)
    rw [withinAt, within_eq, b, div_mul_cancel₀ _ (p ..).ne', this, Option.range_eq, Option.range_eq, scale_toPattern, Pattern.degreeAt_scale]; rfl
  have th (g u t a) : IsThickness (q.moved g u t a) := ((q.isThickness_elim a).pull g u).const_mul (Real.exp_nonneg t)
  have w (s) := mul_pos (Real.exp_pos s) (q.degreeAt_pos 0)
  have k (X) := (abs_sub_le ..).trans (add_le_add (abs_count_sub_le_degree 𝒜 hz (w s) (.range (μ := μ g u t X) (th _ _ _)) (w s'))
    (abs_count_sub_le 𝒜 hz (w s') (μ := μ g u t X) (ν := μ g' u' t' X) (th _ _ _) (th _ _ _) fun _ => rfl))
  refine (q.uniform.dist_eq_dist (((q.pull g u).scale s t).hasIntegral 𝒜 hz ζ) (((q.pull g' u').scale s' t').hasIntegral 𝒜 hz ζ)
    (flag_lawSupportedIn_Icc _ 𝒜 hz ζ) (flag_lawSupportedIn_Icc _ 𝒜 hz ζ)).trans_le <|
    dist_le_sqrt (isShadow _ 𝒜 hz ζ) (isShadow _ 𝒜 hz ζ) (flag_lawSupportedIn_Icc _ 𝒜 hz ζ) (flag_lawSupportedIn_Icc _ 𝒜 hz ζ) fun X _ => ?_
  have S := ((q.pull g' u').scale s' t').supermodular 𝒜 hz ζ
  have one : |((q.pull g' u').scale s' t').withinAt 𝒜 z ζ X * (mass (q.moved g u t none) - mass (q.moved g' u' t' none))| ≤
      |mass (q.moved g u t none) - mass (q.moved g' u' t' none)| := by
    rw [abs_mul]; refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [S.bot, S.le (bot_le (a := X)), S.ge (bot_le (a := X)), rk_le_one X, rk_nonneg (⊥ : K.Sub Unit)]
  have e' := e g' u' s' t' X; have e := e g u s t X
  rw [gap, le_div_iff₀ (p ..)]
  conv_lhs => rw [← abs_of_pos (p g u t), ← abs_mul]
  simp only [μ, dist_self, mul_zero, add_zero] at k e e'
  have x := abs_le.1 (k X); have y := abs_le.1 (k ⊥); have one := abs_le.1 one
  rw [abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, one.1, one.2]

variable [AdicAction σ K] {X : Type*} [TopologicalSpace X] {g : X → Addrˣ} {u : X → Addr} {s t : X → ℝ}

theorem eventually_dist_value (hg : Continuous g) (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) (a : X) (e : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ r h z ζ, dist (((((q.pull (g a) (u a)).scale (s a) (t a)).scale r r).translate h).value z ζ)
      (((((q.pull (g x) (u x)).scale (s x) (t x)).scale r r).translate h).value z ζ) < ε := by
  have f (i) : IsFamily fun x => q.moved (g x) (u x) (t x) i := ((q.isThickness_elim i).family.pull hg hu).mul ht.rexp fun _ => Real.exp_nonneg _
  have c : Continuous fun x => √(2 * gap (Real.exp (s a) * q.degreeAt 0) (Real.exp (s x) * q.degreeAt 0) (q.moved (g a) (u a) (t a))
      (q.moved (g x) (u x) (t x))) := by
    have := fun i => ((f i).isThickness a).family.continuous_massDist (f i)
    have := (f none).continuous_mass
    unfold gap; fun_prop
  filter_upwards [(c.tendsto a).eventually_lt_const (u := ε) (by simpa [gap])] with x l r h z ζ
  obtain ⟨𝕜, z', ζ', e, e'⟩ := Pattern.exists_columns z ζ
  simp only [translate, pull_scale, pull_pull, scale_scale, zero_mul, zero_add, value_eq _ e e']
  refine (q.dist_valueOver_le _ (Pattern.indep_of_coe e) ..).trans_lt (Eq.trans_lt ?_ l)
  have m (g u t) : q.moved (h * g) u (r + t) = fun a x => Real.exp r * q.moved g u t a (x * h) := by ext; simp [moved, Real.exp_add, mul_assoc]
  have w (s) : Real.exp (-Real.log (modulus h) + (r + s)) * q.degreeAt 0 = Real.exp r / modulus h * (Real.exp s * q.degreeAt 0) := by
    simp only [Real.exp_add, Real.exp_neg, Real.exp_log (modulus_pos h)]; ring
  rw [m, m, w, w, gap_scale (Real.exp_pos r)]

theorem equicontinuous_value (hg : Continuous g) (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) :
    Equicontinuous fun (y : Hs × (Fin 3 → Cl)) x => ((q.pull (g x) (u x)).scale (s x) (t x)).value y.1 y.2 := fun a =>
  Metric.equicontinuousAt_iff_right.2 fun _ e => (q.eventually_dist_value hg hu hs ht a e).mono fun _ h y => by simpa using h 0 1 y.1 y.2

theorem continuous_value (hg : Continuous g) (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) (z ζ) :
    Continuous fun x => ((q.pull (g x) (u x)).scale (s x) (t x)).value z ζ := (q.equicontinuous_value hg hu hs ht).continuous (z, ζ)

theorem equicontinuous_scales (hg : Continuous g) (hs : Continuous s) (ht : Continuous t) :
    Equicontinuous fun (y : ℝ × Addrˣ × Hs) x => (((q.translate (g x)).scale (s x) (t x)).scale y.1 y.1).coord y.2.1 y.2.2 := fun a =>
  Metric.equicontinuousAt_iff_right.2 fun _ e => (q.eventually_dist_value hg continuous_zero
    (hs.add ((continuous_modulus.comp hg).log fun _ => (modulus_pos _).ne').neg) ht a e).mono fun _ h y => by
      simpa [coord, translate, scale_scale] using h y.1 y.2.1 y.2.2 0

theorem equicontinuous_scale (hg : Continuous g) (hs : Continuous s) (ht : Continuous t) :
    Equicontinuous fun (y : Addrˣ × Hs) x => ((q.translate (g x)).scale (s x) (t x)).coord y.1 y.2 := by
  simpa [Function.comp_def] using (q.equicontinuous_scales hg hs ht).comp (0, ·)

theorem eventually_dist_scale (e : 0 < ε) : ∀ᶠ x : Addrˣ × ℝ × ℝ in 𝓝 (1, 0), ∀ s g z,
    dist ((q.scale (s + x.2.1) (s + x.2.2)).coord (g * x.1) z) ((q.scale s s).coord g z) ≤ ε := by
  filter_upwards [Metric.equicontinuousAt_iff_right.1 (q.equicontinuous_scales continuous_fst continuous_snd.fst continuous_snd.snd (1, 0)) ε e] with x h s g z
  rw [dist_comm]; simpa [coord_mul, translate_scale, scale_scale] using (h (s, g, z)).le

theorem eventually_dist_coord (e : 0 < ε) : ∀ᶠ h in 𝓝 1, ∀ g z, dist (q.coord (g * h) z) (q.coord g z) ≤ ε :=
  (q.eventually_dist_scale e).curry_nhds.mono fun _ h => by simpa using h.self_of_nhds 0

theorem equicontinuous_coord : Equicontinuous fun z g => q.coord g z :=
  (q.equicontinuous_value continuous_id continuous_zero (continuous_modulus.log fun h => (modulus_pos h).ne').neg continuous_zero).comp (·, 0)

theorem continuous_coord (z) : Continuous fun g => q.coord g z := q.equicontinuous_coord.continuous z

end SteinbergRankThree.Coordinates.Reader
