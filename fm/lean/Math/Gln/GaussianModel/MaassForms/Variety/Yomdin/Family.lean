import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.Variety.Degree.Family
import Gln.GaussianModel.MaassForms.Variety.Yomdin.Layers

namespace Maass.Yomdin
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real Varieties
noncomputable section

theorem two_hulls {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {ι : Type} {s : Finset ι} {ε η L ν μ w : ℝ} {X : Sys Ω} (r : k.Rich)
    (f : Fine (#s + 2) ε η L) {h : ι → Height k F} {V : ι → Sys Ω} {D u : ι → ℝ}
    (v : ∀ i ∈ s, (V i).Over k F ∧ (h i).Even (V i) (D i) (η * u i) η ∧ 0 < u i ∧ 0 < D i)
    (o : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (h i).Even (V j) 0 (η * u i) η) (small : 2 * (1 + L) * η ≤ ε) (x : X.Over k F) (ν0 : 0 < ν) (w0 : 0 ≤ w)
    (e : ν * ∏ i ∈ s, (1 - ε) * D i / u i = μ) (μ0 : 0 < μ) : (#s + 1 + w - w ^ 2) * (X.hull k ν / ν) ≤
      (w * (X * ∏ i ∈ s, V i).hull k μ + (X * ∏ i ∈ s, V i).hull k ((#s + 1) * μ)) / μ + ∑ i ∈ s, (h i).tilt X (L * u i) / u i + #s * (#s + 3) * ε := by
  have := steps (G := fun Y => (w * Y.raw k μ + Y.raw k ((#s + 1) * μ)) / μ) (α := #s + 1 + w - w ^ 2) s
    (fun M => (((IsSuperadditive.raw M μ0.le).mul w0).add (.raw M (by positivity))).div μ0.le) r f v (fun i a j b n X x => by
      have u0 := (v i a).2.2.1
      have p := (mul_pos f.L0 u0).le
      have t := (o i a j b n).tilt_le (v j b).1 p
      rw [abs_zero] at t
      linear_combination (h i).tilt_mul_le_two x (v j b).1 p + 2 * t + u i * small) ν0 (by nlinarith) (fun z z0 Y y => by
      rw [e]
      have p : 0 < μ * exp (#s - z) := by positivity
      obtain ⟨q, q0, eq⟩ : ∃ q, 0 ≤ q ∧ Y.raw k (μ * exp (#s - z)) / (μ * exp (#s - z)) = q := ⟨_, div_nonneg (Sys.unnormalised_nonneg p.le) p.le, rfl⟩
      have key {a} (a0 : 0 < a) : min a (exp (#s - z)) * q ≤ Y.raw k (a * μ) / μ := by
        obtain l | l := le_total a (exp (#s - z))
        · grw [min_eq_left l, ← eq, raw_div_anti (mul_pos a0 μ0) (by nlinarith)]; apply le_of_eq; field_simp
        · grw [min_eq_right l, ← eq, Sys.unnormalizedHull_mono p.le (show _ ≤ a * μ by nlinarith)]; apply le_of_eq; field_simp
      have l : #s + 1 + w - w ^ 2 - z ≤ w * min 1 (exp (#s - z)) + min (#s + 1 : ℝ) (exp (#s - z)) := by
        have c : (0 : ℝ) ≤ #s := by positivity
        obtain l | l := le_total 1 (exp (#s - z))
        · rw [min_eq_left l]; nlinarith [le_min (show #s - z + 1 ≤ (#s + 1 : ℝ) by linarith) (add_one_le_exp (#s - z))]
        have a := add_one_le_exp (#s - z + log (1 + w))
        have b : w - w ^ 2 ≤ 1 - (1 + w)⁻¹ := by field_simp; nlinarith [pow_nonneg w0 3]
        rw [exp_add, exp_log (by positivity)] at a
        rw [min_eq_right l, min_eq_right (by linarith)]
        linarith [one_sub_inv_le_log_of_pos (show 0 < 1 + w by positivity)]
      have a := key one_pos
      rw [one_mul] at a
      rw [eq]
      linear_combination q * l + w * a + key (a := #s + 1) (by positivity)) (in_of_over x)
  have x0 := x.pos
  simp only [mul_div_assoc X.rank, ← mul_sum] at this
  simp only [Sys.hull_eq_div, Sys.rank_mul]
  convert div_le_div_of_nonneg_right this x0.le using 1 <;> field_simp

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X : ∀ n, Sys (Ω n)} {V : ∀ n, ι → Sys (Ω n)} {t : I → ι → ℝ} {b : ι → ℝ} {κ : I → ℝ} {c w : ℝ} {s : Finset ι}

structure Axes (𝓕 : Varieties Ω ι) (s : Finset ι) (V : ∀ n, ι → Sys (Ω n)) (t : I → ι → ℝ) : Prop where
  pos (n) : ∀ i ∈ s, 0 < t n i
  even : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ i ∈ s, (V n i).Over (𝓕.const n) (𝓕.field n) ∧ ((𝓕.term n).height i).Even (V n i) (t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε ∧
    ∀ j ∈ s, j ≠ i → ((𝓕.term n).height j).Even (V n i) 0 (ε * 𝓕.unit n) ε

theorem Axes.of_box (p : ∀ n, ∀ i ∈ s, 0 < t n i)
    (v : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Height.IsBox (𝓕.term n).height (V n) (fun i => t n i * 𝓕.unit n) (ε * 𝓕.unit n) ε) : Axes 𝓕 s V t :=
  ⟨p, fun ε e => (v ε e).mono fun _ v i _ => ⟨v.1 i, v.2 i, fun _ _ => v.3⟩⟩

theorem Axes.prod (v : Axes 𝓕 s V t) : 𝓕.Over fun n => ∏ i ∈ s, V n i := (v.even 1 one_pos).mono fun _ v => .prod fun i m => (v i m).1
theorem Axes.mul (v : Axes 𝓕 s V t) (x : 𝓕.Over X) : 𝓕.Over fun n => X n * ∏ i ∈ s, V n i := x.mul v.prod
theorem Axes.unit (v : Axes 𝓕 s V t) (p : ∀ n, 0 < κ n) (n) : 0 < κ n * ∏ i ∈ s, t n i := mul_pos (p n) (prod_pos (v.pos n))

variable [∀ n, Complete (Ω n)]

theorem Axes.yomdin (v : Axes 𝓕 s V t) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (c0 : 0 < c) (full : 𝓕.hullIn X κ c = c) (b0 : ∀ i ∈ s, 0 < b i)
    (d : ∀ i ∈ s, ∀ Λ : ℕ, 𝓕.tilt X i Λ ≤ b i) (w0 : 0 ≤ w) :
    (1 + w - w ^ 2) * c ≤ w * 𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i / b i) c +
      𝓕.hullIn (fun n => X n * ∏ i ∈ s, V n i) (fun n => κ n * ∏ i ∈ s, t n i / b i) ((#s + 1) * c) := by
  have p' n : 0 < κ n * ∏ i ∈ s, t n i / b i := mul_pos (p n) (prod_pos fun i m => div_pos (v.pos n i m) (b0 i m))
  have lim := ((tendsto_hullIn (v.mul x) p' c0.le).const_mul w).add (tendsto_hullIn (Λ := (#s + 1) * c) (v.mul x) p' (by positivity))
  generalize w * 𝓕.hullIn .. + 𝓕.hullIn .. = H at lim ⊢
  suffices h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (#s + 1 + w - w ^ 2) * (c / c) ≤ H / c + #s * ((1 + ε) / (1 - ε)) + #s * (#s + 3) * ε by
    have := ge_of_tendsto (ContinuousAt.tendsto (x := 0) (by fun_prop (disch := simp)) |>.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) h)
    rw [div_self c0.ne'] at this
    rw [← le_div_iff₀ c0]; linarith
  intro ε ⟨ε0, ε1⟩
  rw [← sub_pos] at ε1
  obtain ⟨L, hL⟩ := exists_nat_ge ((#s + 2) / ε + ε)
  obtain ⟨η, ⟨s₁, s₂⟩, η0⟩ := ((((ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => η + (#s + 2) / ε * (η + η / ε)) (g := fun _ => ε)
    (by fun_prop) (by fun_prop) (by simpa)).and (ContinuousAt.eventually_lt (f := fun η : ℝ => 2 * (1 + L) * η) (g := fun _ => ε)
    (by fun_prop) (by fun_prop) (by simpa))).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  rw [Set.mem_Ioi] at η0
  have tilt : ∀ i ∈ s, ∀ᶠ n in 𝓕.𝒰, ((𝓕.term n).height i).tilt (X n) (L * ((1 - ε) * b i * 𝓕.unit n)) / ((1 - ε) * b i * 𝓕.unit n) ≤ (1 + ε) / (1 - ε) := by
    intro i m
    have b0 := b0 i m
    obtain ⟨Λ, l⟩ := exists_nat_ge (L * ((1 - ε) * b i))
    filter_upwards [(x.tendsto_tilt i Λ.cast_nonneg).eventually_le_const (show _ < (1 + ε) * b i by nlinarith [d i m Λ])] with n h
    have u := 𝓕.unit_pos n
    grw [Height.tilt_mono _ _ (by positivity) (show _ ≤ Λ * 𝓕.unit n by linear_combination 𝓕.unit n * l), (div_le_iff₀ u).1 h]
    apply le_of_eq; field_simp
  have even i (m : i ∈ s) := v.even (min (η * ((1 - ε) * b i)) η) (by have := b0 i m; positivity)
  refine le_of_tendsto_of_tendsto (((full ▸ tendsto_hullIn x p c0.le : Tendsto _ _ (𝓝 c)).div_const c).const_mul _) (((lim.div_const c).add_const _).add_const _) ?_
  filter_upwards [x, (eventually_all_finset s).2 tilt, (eventually_all_finset s).2 even] with n x tilt even
  have u := 𝓕.unit_pos n
  have le i : min (η * ((1 - ε) * b i)) η * 𝓕.unit n ≤ η * ((1 - ε) * b i * 𝓕.unit n) := by grw [min_le_left, mul_assoc]
  have := two_hulls (s := s) (h := (𝓕.term n).height) (V := V n) (D := fun i => t n i * 𝓕.unit n) (u := fun i => (1 - ε) * b i * 𝓕.unit n)
    (𝓕.term n).rich ⟨by positivity, ε0, ε1, η0, s₁.le, hL⟩
    (fun i m => ⟨(even i m i m).1, (even i m i m).2.1.mono (le i) (min_le_right ..), by have := b0 i m; positivity, mul_pos (v.pos n i m) u⟩)
    (fun i m j m' ne => ((even i m j m').2.2 i m ne).mono (le i) (min_le_right ..)) s₂.le x (mul_pos c0 (p n)) w0
    (by rw [mul_assoc]; congr 2; exact prod_congr rfl fun i m => by field_simp) (mul_pos c0 (p' n))
  grw [sum_le_card_nsmul _ _ _ tilt, nsmul_eq_mul, ← mul_assoc _ c] at this
  linear_combination this

end
end Maass.Yomdin
