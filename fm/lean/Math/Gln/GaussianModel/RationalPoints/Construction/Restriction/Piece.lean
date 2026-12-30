import Gln.GaussianModel.RationalPoints.Construction.Restriction.ObliqueEstimate
import Gln.GaussianModel.RationalPoints.Construction.Restriction.DivisorIntegrals

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Probe
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Zeros.Spectrum Z} {ψ b : Z → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {n g : Form E} {h : E → ℝ → ℝ} {x v : E}
  {R c θ K : ℝ} {m m' : ℝ → ℝ} {Q : ℝ → S.N → ℝ}

structure Slopes (R : ℝ) (d : Form E) (h : E → ℝ → ℝ) : Prop where
  exists_subgradient (x : E) : ∃ r, HarderNarasimhanLattice.HasSubgradient (h x) r
  mono (x : E) : Monotone (h x)
  anti (x : E) : Antitone fun a => h x a - R * a
  nonneg (x : E) (a) : 0 ≤ h x a
  ge (x : E) (a) : d x + R * a ≤ h x a
  scale (z : Z) (x : E) (a) : h (shift z x) (Z.exp z * a) = Z.exp z * h x a
  bdd : ∃ f : Form E, ∀ x, h x 0 ≤ f x
  continuous (x v : E) {b : Z → ℝ} : Continuous b → Continuous fun z => h (shift z x + v) (b z)

theorem Slopes.le_add (s : Slopes R g h) (x a u) : h x (a + u) ≤ h x a + R * |u| := by
  obtain p | p := le_total 0 u
  · rw [abs_of_nonneg p]; linarith [s.anti x (le_add_of_nonneg_right (a := a) p)]
  · rw [abs_of_nonpos p]; linarith [s.anti x (add_le_of_nonpos_right (a := a) p), s.mono x (add_le_of_nonpos_right (a := a) p)]

def cost (h : E → ℝ → ℝ) (x v : E) (ψ b : Z → ℝ) (b₀ a : ℝ) (t : S.N) : ℝ :=
  ((∫ z, ψ z * h (shift z x + v) ((a + mass ψ) * Z.exp z + 2 * t.eval z + b z)) +
    ∫ z, ψ z * h (shift z x + v) (a * Z.exp z + 2 * (t + S.classOf ψ).eval z - comass ψ + b z)) / 2 - comass ψ * h x a - b₀ * (h x (a + mass ψ) - h x a)

structure Sections (h : E → ℝ → ℝ) (x v : E) (c : ℝ) (m m' : ℝ → ℝ) (Q : ℝ → S.N → ℝ) : Prop where
  peel (a t s) {δ} : 0 ≤ δ → Q (a + δ) t - Q a t + s * (h x (a + δ) - h x a) ≤ δ * m s
  cut (a t s) {ψ b : Z → ℝ} {b₀} : S.Divisor ψ → Continuous b → (Integrable fun z => ψ z * b z) → ∫ z, ψ z * b z = mass ψ * b₀ →
    Q (a + mass ψ) t - Q a (t + S.classOf ψ) + s * (h x (a + mass ψ) - h x a) ≤ mass ψ * m' s + c * cost h x v ψ b b₀ a t

theorem exists_sections {τ : Type*} {l : Filter τ} [l.NeBot] {W : τ → ℝ → S.N → ℝ} {W' : τ → ℝ → ℝ} {lo hi : ℝ → S.N → ℝ} (p : 0 < c)
    (cut : ∀ (a t) {ψ b : Z → ℝ} {b₀ ε}, S.Divisor ψ → Continuous b → (Integrable fun z => ψ z * b z) → ∫ z, ψ z * b z = mass ψ * b₀ → 0 < ε →
      ∀ᶠ i in l, W i (a + mass ψ) t - W i a (t + S.classOf ψ) ≤ cost h x v ψ b b₀ a t + ε)
    (peel : ∀ a t s, ∀ δ ≥ 0, ∀ ε > 0, ∀ᶠ i in l, c * (W i (a + δ) t - W i a t) + (W' i (a + δ) - W' i a) + s * (h x (a + δ) - h x a) ≤ δ * m s + ε)
    (rest : ∀ a s, ∀ δ ≥ 0, ∀ ε > 0, ∀ᶠ i in l, W' i (a + δ) - W' i a + s * (h x (a + δ) - h x a) ≤ δ * m' s + ε)
    (ends : ∀ a t, ∀ ε > 0, ∀ᶠ i in l, c * W i a t + W' i a ∈ Set.Icc (lo a t - ε) (hi a t + ε)) :
    ∃ Q, Sections h x v c m m' Q ∧ ∀ a t, Q a t ≤ hi a t ∧ lo a t ≤ Q a t := by
  obtain ⟨U, le⟩ := exists_ultrafilter_le l
  have lim (a t) : ∃ q, Tendsto (fun i => c * W i a t + W' i a) U (𝓝 q) :=
    (isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => c * W i a t + W' i a) (le (ends a t 1 one_pos))).imp fun _ h => h.2
  choose Q T using lim
  refine ⟨Q, ⟨fun a t s δ q => ?_, fun a t s ψ b b₀ d k i e => ?_⟩, fun a t => ⟨?_, ?_⟩⟩ <;> refine le_of_forall_pos_le_add fun ε o => ?_
  · exact le_of_tendsto (((T _ _).sub (T _ _)).add_const _) (le ((peel a t s δ q ε o).mono fun _ h => h.trans_eq' (by ring)))
  · obtain ⟨η, o, small⟩ := exists_pos_mul_lt o (c + 1)
    refine le_of_tendsto (((T _ _).sub (T _ _)).add_const _) (le ?_)
    filter_upwards [cut a t d k i e o, rest a s _ d.profile.mass_nonneg η o] with _ h k
    linarith [mul_le_mul_of_nonneg_left h p.le]
  · exact le_of_tendsto (T a t) (le ((ends a t ε o).mono fun _ h => h.2))
  · exact sub_le_iff_le_add.1 (ge_of_tendsto (T a t) (le ((ends a t ε o).mono fun _ h => h.1)))

variable [FiniteDimensional ℝ E]

theorem Slopes.integrable (s : Slopes R g h) (d : S.Divisor ψ) (x v) (k : Continuous b) (i : Integrable fun z => ψ z * b z) :
    Integrable fun z => ψ z * h (shift z x + v) (b z) := by
  obtain ⟨f, l⟩ := s.bdd
  refine ((f.integral x v d.fin).1.fun_add (i.abs.const_mul R)).mono' (d.smooth.continuous.mul (s.continuous x v k)).aestronglyMeasurable (.of_forall fun z => ?_)
  have p : 0 ≤ ψ z := d.nonneg z
  grw [Real.norm_of_nonneg (mul_nonneg p (s.nonneg ..)), abs_mul, abs_of_nonneg p, mul_left_comm, ← mul_add, ← l, ← s.le_add, zero_add]

theorem continuous_spread (g : Form E) (x : E) : Continuous fun z : Z => g (shift z x - x) :=
  (((Z.continuous_exp.mul_const (g x)).fun_sub ((g.kappa x x).continuous_eval.const_mul 2)).add_const (g x)).congr fun z => by rw [g.apply_sub, g.apply_shift, g.eval_kappa]

theorem centred_graph (n g : Form E) (d : S.Divisor ψ) (x : E) (a : ℝ) : (Continuous fun z : Z => n (shift z x - x) * a - g (shift z x - x)) ∧
    (Integrable fun z => ψ z * (n (shift z x - x) * a - g (shift z x - x))) ∧ ∫ z, ψ z * (n (shift z x - x) * a - g (shift z x - x)) =
      spread n ψ x * a - (comass ψ * g x + 2 * ⟪g.kappa x (-x), S.classOf ψ⟫ + mass ψ * g x) := by
  have i := (integrable_spread n d x).mul_const a
  have j := integrable_spread g d x
  simp only [mul_sub, ← mul_assoc, integral_sub i j, integral_mul_const]
  refine ⟨?_, i.sub j, congrArg _ (by simpa only [sub_eq_add_neg, g.apply_neg] using (g.integral x (-x) d.fin).2)⟩
  exact ((continuous_spread n x).mul_const a).sub (continuous_spread g x)

theorem Slopes.integrable_centred {f} (s : Slopes R f h) (d : S.Divisor ψ) (x a) :
    Integrable fun z => ψ z * h (shift z x - x) (n (shift z x - x) * a - g (shift z x - x)) := by
  simpa only [← sub_eq_add_neg] using s.integrable d x (-x) (centred_graph n g d x a).1 (centred_graph n g d x a).2.1

theorem Slopes.mono_centred {f} (s : Slopes R f h) (p : n.PosDef) (d : S.Divisor ψ) (x) :
    Monotone fun a => ∫ z, ψ z * h (shift z x - x) (n (shift z x - x) * a - g (shift z x - x)) := fun _ _ l =>
  integral_mono (s.integrable_centred d ..) (s.integrable_centred d ..) fun z =>
    mul_le_mul_of_nonneg_left (s.mono _ (sub_le_sub_right (mul_le_mul_of_nonneg_left l (p.nonneg _)) _)) (d.nonneg z)

theorem Sections.exists_cut (k : Sections h x v c m m' Q) (s : Slopes R g h) (p : 0 ≤ c) (d : S.Divisor ψ) (μ : mass ψ = 1) (ν : comass ψ = 1) :
    ∃ C, ∀ (a t σ) {u : Z → ℝ} {δ : ℝ}, 0 ≤ δ → Continuous u → (Integrable fun z => ψ z * u z) →
      Q (a + δ) (t - δ • S.classOf ψ) - Q a t + (σ + c * ((∫ z, ψ z * u z) - a - 2 * ⟪t, S.classOf ψ⟫)) * (h x (a + δ) - h x a) ≤
        δ * (m' σ + c * ((∫ z, ψ z * h (shift z x + v) (u z)) - h x a)) + C * δ ^ 2 := by
  let e (z) := 1 * Z.exp z + 2 * (-S.classOf ψ).eval z + 1
  have ie : Integrable fun z => ψ z * e z := (integral_affine d ..).1
  refine ⟨c * R * (∫ z, |ψ z * e z|) / 2, fun a t σ u δ q cu iu => ?_⟩
  obtain ⟨i, mean⟩ := integral_affine d a t (-δ)
  have ⟨_, _⟩ := And.intro t.continuous_eval (-S.classOf ψ).continuous_eval
  have cut := k.cut a (t - δ • S.classOf ψ) σ (b := fun z => u z - (a * Z.exp z + 2 * t.eval z + -δ)) (b₀ := (∫ z, ψ z * u z) - a - 2 * ⟪t, S.classOf ψ⟫ + δ)
    (d.smul q) (by fun_prop) (by simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc δ, mul_sub (ψ _)] using (iu.sub' i).const_mul δ)
    (by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc δ, mul_sub (ψ _), integral_const_mul, integral_sub iu i, mean, mass_smul, μ, ν]; ring)
  have e₀ (z) : (a + δ) * Z.exp z + 2 * (t - δ • S.classOf ψ).eval z + (u z - (a * Z.exp z + 2 * t.eval z + -δ)) = u z + δ * e z := by
    simp [e, Zeros.Spectrum.N.eval]; ring
  have e₁ (z) : a * Z.exp z + 2 * t.eval z - δ + (u z - (a * Z.exp z + 2 * t.eval z + -δ)) = u z := by ring
  simp only [cost, mass_smul, comass_smul, μ, ν, mul_one, S.classOf_smul d.fin, sub_add_cancel, e₀, e₁, Pi.smul_apply, smul_eq_mul, mul_assoc δ, integral_const_mul] at cut
  have j := s.integrable d x v cu iu
  have le := integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (d.nonneg z) (s.nonneg (shift z x + v) (u z + δ * e z))) (j.fun_add (ie.abs.const_mul (R * δ)))
    (.of_forall fun z => by have p : 0 ≤ ψ z := d.nonneg z; dsimp only; grw [s.le_add, abs_mul, abs_mul, abs_of_nonneg p, abs_of_nonneg q]; linarith)
  rw [integral_add j (ie.abs.const_mul _), integral_const_mul] at le
  grw [le] at cut
  linarith [mul_le_mul_of_nonneg_left (s.mono x (le_add_of_nonneg_right (a := a) q)) (mul_nonneg p q)]

structure Variance (R γ I : ℝ) (m : ℝ → ℝ) : Prop where
  mono : Monotone m
  le {b : ℝ} : 0 ≤ b → ∫ s in -b..b, m (s - γ) ≤ (R * b ^ 2 + I) / 2

theorem Variance.scale {γ I κ b : ℝ} (k : Variance R γ I m) (p : 0 < κ) (l : 0 ≤ b) :
    (Monotone fun a => m (κ * a - γ)) ∧ 0 ≤ I ∧ ∫ a in -b..b, m (κ * a - γ) ≤ κ * (R * b ^ 2 / 2) + I / (2 * κ) := by
  refine ⟨fun _ _ _ => k.mono (by gcongr), by have := k.le le_rfl; simp at this; linarith, ?_⟩
  grw [intervalIntegral.integral_comp_mul_left (fun s => m (s - γ)) p.ne', mul_neg, smul_eq_mul, k.le (mul_nonneg p.le l)]
  apply le_of_eq; field_simp

theorem Sections.integral_le {γ I I' Δ : ℝ} (k : Sections h x (-x) c m m' Q) (s : Slopes R (R • g) h) (pos : n.PosDef) (p : 0 < c) (t : θ ∈ Set.Ioc 0 1)
    (d : S.Divisor ψ) (μ : mass ψ = 1) (ν : comass ψ = 1) (near : spread n ψ x ≤ 1 / 4) (small : θ * ‖S.classOf ψ‖ ^ 2 ≤ 1 / 8)
    (var : Variance R γ I m) (var' : Variance R (γ - c * g x) I' m') (bot : ∀ a t, Q a t ≤ K * h x a)
    (top : ∀ a t, R * (γ * (a + g x) - c * ‖t + g.kappa x (-x)‖ ^ 2) - Δ - K * (h x a - R * (a + g x)) ≤ Q a t) {b : ℝ} (l : 0 ≤ b) :
    let H (x a) := h x (a - g x)
    ∫ a in -b..b, H x a ≤ (∫ a in -b..b, ∫ z, ψ z * H (shift z x - x) (n (shift z x - x) * a)) + (1 - spread n ψ x) * (R * b ^ 2 / 2) +
      (Δ + (I + I') / (c * θ)) / (c * θ) + (K + |γ|) / (c * θ) * (H x b - R * b + H x (-b)) := by
  intro H
  have ⟨t₀, t₁⟩ := And.intro t.1 (sub_nonneg.2 t.2)
  have cθ := mul_pos p t₀
  obtain ⟨κ, eκ⟩ := exists_eq (a' := c * θ * (1 - spread n ψ x - 2 * θ * ‖S.classOf ψ‖ ^ 2))
  have lκ : c * θ ≤ 2 * κ := by nlinarith
  have pκ : 0 < κ := by linarith
  obtain ⟨m₁, p₁, l₁⟩ := var.scale pκ l
  obtain ⟨m₂, p₂, l₂⟩ := var'.scale pκ l
  obtain ⟨C, cut⟩ := k.exists_cut s p.le d μ ν
  have m₃ := s.mono_centred (g := g) pos d x
  have key := oblique (q := fun a => Q (a - g x) (-(θ * a) • S.classOf ψ - g.kappa x (-x)) - γ * H x a) (n := H x) (r := fun a => (s.exists_subgradient x).choose (a - g x))
    (C := C * θ ^ 2) (fun a u => by simpa using (s.exists_subgradient x).choose_spec (a - g x) (u - g x)) (fun _ _ _ => s.mono x (by gcongr))
    (((m₁.const_mul t₁).add (m₂.const_mul t₀.le)).add (m₃.const_mul cθ.le)) (div_pos pκ t₀).le cθ.le ⟨t₀.le, t.2⟩ l fun a δ q => by
      obtain ⟨cu, iu, mean⟩ := centred_graph n g d x a
      have h₁ := cut (a - g x) (-(θ * a) • S.classOf ψ - g.kappa x (-x)) (κ * a - (γ - c * g x)) (mul_pos t₀ q).le cu iu
      have h₂ := k.peel (a - g x + θ * δ) (-(θ * (a + δ)) • S.classOf ψ - g.kappa x (-x)) (κ * a - γ) (mul_nonneg t₁ q.le)
      rw [show -(θ * a) • S.classOf ψ - g.kappa x (-x) - (θ * δ) • S.classOf ψ = -(θ * (a + δ)) • S.classOf ψ - g.kappa x (-x) by module, mean, μ, ν, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq] at h₁
      rw [show a - g x + θ * δ + (1 - θ) * δ = a + δ - g x by ring] at h₂
      simp only [H, ← sub_eq_add_neg, sub_add_eq_add_sub a] at h₁ h₂ ⊢
      rw [show κ / θ = c * (1 - spread n ψ x - 2 * θ * ‖S.classOf ψ‖ ^ 2) by rw [eκ]; field_simp]
      linear_combination h₁ + h₂ - a * (h x (a + δ - g x) - h x (a - g x)) * eκ
  rw [intervalIntegral.integral_add ((m₁.const_mul t₁).add (m₂.const_mul t₀.le)).intervalIntegrable (m₃.const_mul cθ.le).intervalIntegrable,
    intervalIntegral.integral_add (m₁.const_mul t₁).intervalIntegrable (m₂.const_mul t₀.le).intervalIntegrable] at key
  simp only [intervalIntegral.integral_const_mul] at key
  grw [← lκ] at l₁ l₂
  grw [l₁, l₂, ← top (b - g x), bot (-b - g x)] at key
  simp only [sub_add_cancel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at key
  refine le_of_mul_le_mul_left ?_ cθ
  rw [mul_add, mul_add, ← mul_assoc _ (_ / _), mul_div_cancel₀ _ cθ.ne', mul_div_cancel₀ _ cθ.ne', add_div]
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self γ) (by have := s.ge x (b - g x); rw [Form.smul_apply] at this; linarith : 0 ≤ h x (b - g x) - R * b)
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs γ) (s.nonneg x (-b - g x))
  have h₃ : 0 ≤ θ * (I / (c * θ)) + (1 - θ) * (I' / (c * θ)) := by positivity
  simp only [H, eκ] at key ⊢; linarith

end GaussianFoundations.Points.Construction.Cut
