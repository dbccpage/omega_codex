import Gln.GaussianModel.RankTwo.TameSystems.Heights.SlopeSectionBound

namespace Maass.Varieties.TwoHeights
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z Z' Z'' : ∀ n, (Ω n).Sub Unit} {i : Fin 2} {a b c e κ γ : ℝ}

open Growth (HasRoots)

variable (𝓕) in
def Link (i : Fin 2) (e : ℝ) (Z Z' : ∀ n, (Ω n).Sub Unit) (c : ℝ) : Prop := ∀ δ > 0, ∀ᶠ x : ℝ in atTop, ∀ ⦃V a⦄, HasRoots 𝓕 V a → a i = e ^ 2 * x → a (i + 1) = x →
  Adds 𝓕 V Z Z' ((𝓕.corank Z - 𝓕.corank Z') * (e * x) ^ 2 + x * (𝓕.dot (slant 𝓕 i (e ^ 2)) (𝓕.chern Z) - 𝓕.dot (slant 𝓕 i (e ^ 2)) (𝓕.chern Z')) + c + δ)

omit [∀ n, Complete (Ω n)] in
theorem Link.trans (h : Link 𝓕 i e Z Z' a) (k : Link 𝓕 i e Z' Z'' b) (l : a + b ≤ c) : Link 𝓕 i e Z Z'' c := fun δ d => by
  filter_upwards [h _ (half_pos d), k _ (half_pos d)] with x h k V _ v p q using (h v p q).trans (k v p q) (by linarith)

theorem Link.nonneg (h : Link 𝓕 i e ⊥ ⊤ c) : 0 ≤ c := le_of_forall_pos_le_add fun δ d => by
  obtain ⟨x, h, p⟩ := ((h δ d).and (eventually_ge_atTop 0)).exists
  obtain ⟨V, v, line⟩ := 𝓕.exists_box_line (a := fun j => if j = i then e ^ 2 * x else x) fun j => by positivity
  have := h line.roots (by simp [v.even.deg_eq]) (by simp [v.even.deg_eq]) 0 (by simp) ((e * x) ^ 2) (sq_nonneg _)
  rw [show quot (⊥ : ∀ n, (Ω n).Sub Unit) = 1 from rfl, mul_one, v.hull_eq (sq_nonneg _), min_eq_right (by fin_cases i <;> simp <;> linarith)] at this
  simpa [add_assoc] using this

theorem link_of_slopes (z : 𝓕.Subsheaf Z) (z' : 𝓕.Subsheaf Z') (le : Z ≤ Z') (e0 : 0 < e) (g0 : 0 < γ)
    (h : ∀ X, 𝓕.Subsheaf X → Z ≤ X → X ≤ Z' → letI f X := 𝓕.dot (slant 𝓕 i (e ^ 2)) (𝓕.chern X)
      f Z - f X ≤ (2 * e * κ + e * γ) * (𝓕.corank Z - 𝓕.corank X) ∧ (2 * e * κ - e * γ) * (𝓕.corank X - 𝓕.corank Z') ≤ f X - f Z') :
    Link 𝓕 i e Z Z' (2 * e * κ * (𝓕.degree (i + 1) (𝓕.chern Z) - 𝓕.degree (i + 1) (𝓕.chern Z')) + γ ^ 2 * (𝓕.corank Z - 𝓕.corank Z')) := fun δ d => by
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt d |κ * (e + e)|
  set f := fun X => 𝓕.dot (slant 𝓕 i (e ^ 2)) (𝓕.chern X)
  set g := fun X => 𝓕.degree (i + 1) (𝓕.chern X)
  obtain ⟨R, near⟩ : ∃ R, ∀ X, 𝓕.Subsheaf X → Z ≤ X → X ≤ Z' → |g X - g Z'| ≤
      ε + (f X - f Z' - (2 * e * κ - e * γ) * (𝓕.corank X - 𝓕.corank Z')) / e ^ 2 + R * (𝓕.corank X - 𝓕.corank Z') := by
    obtain ⟨R, -, p⟩ := lower_degree z' i (show 0 < e ^ 2 * ε by positivity)
    obtain ⟨S, -, q⟩ := lower_degree z' (i + 1) ε0
    obtain ⟨T, r, s⟩ := exists_ge_ge ((R + 2 * e * κ - e * γ) / e ^ 2) S
    refine ⟨T, fun X x lo hi => abs_sub_le_iff.2 ?_⟩
    have k := sub_nonneg.2 (corank_anti (𝓕 := 𝓕) hi)
    have p := gap_of_le (𝓕 := 𝓕) hi ▸ p X x
    have q := gap_of_le (𝓕 := 𝓕) hi ▸ q X x
    constructor
    · rw [div_le_iff₀ (by positivity)] at r
      rw [← sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      simp only [f, g, dot_slant]
      linear_combination p + (𝓕.corank X - 𝓕.corank Z') * r
    · have : 0 ≤ (f X - f Z' - (2 * e * κ - e * γ) * (𝓕.corank X - 𝓕.corank Z')) / e ^ 2 := div_nonneg (sub_nonneg.2 (h X x lo hi).2) (sq_nonneg e)
      simp only [g]
      linear_combination q + this + (𝓕.corank X - 𝓕.corank Z') * s
  have ev (F : ℝ → ℝ) (p : 0 < F e) (k : Continuous F) : ∀ᶠ x : ℝ in atTop, 0 < F (e + κ / x) :=
    ((k.tendsto e).comp (by simpa using (tendsto_const_nhds (x := κ)).div_atTop tendsto_id |>.const_add e)).eventually_const_lt p
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop ((γ - κ) / e), ev (·) e0 (by fun_prop), ev (fun w => 1 - |w ^ 2 - e ^ 2| / e ^ 2) (by simp) (by fun_prop),
    ev (fun w => κ * (e - w) + (2 * w - e) * γ - |w ^ 2 - e ^ 2| * R) (by simp [two_mul, e0, g0]) (by fun_prop),
    ev (fun w => δ - κ * (w - e) * (g Z - g Z') - |κ * (e + w)| * ε) (by simpa using lt) (by fun_prop)] with x x0 large w0 one two three V a v ai aj
  have eq : κ = (e + κ / x - e) * x := by field_simp; ring
  generalize e + κ / x = w at *
  rw [div_lt_iff₀ e0] at large
  have r := v.even.rational
  have deg (j) : 𝓕.degree j (𝓕.cls V) = a j := by rw [degree_cls r, v.even.deg_eq]
  obtain ⟨Φ, φ⟩ : ∃ Φ, 2 * w * Φ = f Z - f Z' + (w ^ 2 - e ^ 2) * (g Z - g Z') +
    (𝓕.corank Z - 𝓕.corank Z') * ((e ^ 2 - w ^ 2) * x + 2 * w * γ) + |w ^ 2 - e ^ 2| * ε := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  subst eq
  have top : Bound 𝓕 V Z Z' (w * x + γ) 0 := ⟨i, e, e0, fun X s lo hi => by
    have := (h X s lo hi).1
    simp only [f, map_add, map_sub, map_smul, smul_eq_mul, dot_slant, deg, ai, aj] at this ⊢
    linear_combination this + e * γ * corank_anti (𝓕 := 𝓕) lo⟩
  have mid : Bound 𝓕 V Z Z' (w * x - γ) Φ := ⟨i, w, w0, fun X s lo hi => by
    have p := (neg_abs_le ((w ^ 2 - e ^ 2) * (g X - g Z'))).trans' (neg_le_neg ((abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (near X s lo hi) (abs_nonneg _))))
    have q := mul_nonneg one.le (sub_nonneg.2 (h X s lo hi).2)
    simp only [f, g, map_add, map_sub, map_smul, smul_eq_mul, dot_slant, deg, ai, aj] at p q φ ⊢
    linear_combination p + q - φ + mul_nonneg two.le (sub_nonneg.2 (corank_anti (𝓕 := 𝓕) hi))⟩
  intro c b Λ l
  rw [show (w - e) * x * (e + w) = (w ^ 2 - e ^ 2) * x by ring, abs_mul, abs_of_pos x0] at three
  simp only [f, g] at φ three
  linear_combination mid.adds v r z z' le top (by linarith) (by linarith) c b Λ l + x * φ + three.le

end
end Maass.Varieties.TwoHeights
