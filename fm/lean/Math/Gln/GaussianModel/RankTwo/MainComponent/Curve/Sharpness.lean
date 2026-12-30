import Gln.GaussianModel.RankTwo.MainComponent.Basic.ConstantExponents
import Gln.GaussianModel.RankTwo.MainComponent.Local.HilbertFunction

noncomputable section
namespace RankTwoForms.Component.Curve
open GaussianFoundations GaussianFoundations.Galois Maass Lattices ValuedField Filter Topology MeasureTheory

theorem exists_two_cells : ∃ ρ > (0 : ℝ), ∃ U : Set Lattices.Lat, MeasurableSet U ∧ ρ ≤ volume.real U ∧ ρ ≤ volume.real Uᶜ := by
  obtain ⟨t, n⟩ : ∃ t : ℝ, ((1 : G) : Lattices.Lat) ≠ (Adelic.upper (Adele.inf (t • 1)) : G) := by
    by_contra! h
    choose γ h using fun t => mk_eq_mk.1 (h t)
    refine not_injective_uncountable_countable γ fun a b e => smul_left_injective ℝ (one_ne_zero (α := Arch)) ?_
    exact congrArg (fun g : G => (g 0 1).1) ((h a).symm.trans (e ▸ h b))
  obtain ⟨U, V, u, v, x, y, d⟩ := t2_separation n
  have p {U : Set Lattices.Lat} (u : IsOpen U) (n : U.Nonempty) : 0 < volume.real U := ENNReal.toReal_pos (u.measure_ne_zero _ n) (by finiteness)
  exact ⟨_, lt_min (p u ⟨_, x⟩) (p v ⟨_, y⟩), U, u.measurableSet, min_le_left .., min_le_of_right_le (measureReal_mono d.subset_compl_left)⟩

theorem integral_posPart (c x y : ℝ) : ∫ τ in x..y, (τ - c)⁺ = (max y c - c) ^ 2 / 2 - (max x c - c) ^ 2 / 2 := by
  have e (x) : ∫ τ in c..x, (τ - c)⁺ = (max x c - c) ^ 2 / 2 := by
    obtain h | h := le_total c x
    · rw [intervalIntegral.integral_congr (g := (· - c)) fun τ i => posPart_of_nonneg (by grind [Set.mem_uIcc]), intervalIntegral.integral_comp_sub_right (·)]; simp [h]
    · rw [intervalIntegral.integral_congr (g := 0) fun τ i => posPart_of_nonpos (by grind [Set.mem_uIcc])]; simp [h]
  rw [← e, ← e, intervalIntegral.integral_interval_sub_left] <;> exact (continuous_posPart.comp (by fun_prop)).intervalIntegrable ..

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] [Maximum 𝓢 𝒰] [OppositeSectionBounds 𝓢 𝒰]
  {κ : I → ℝ} {N : Fam K P I} {x y : Level} {a b k s ρ B T : ℝ} {U : Set Lattices.Lat}

def conditions (b k : ℝ) (x : Level) : ℝ := ∫ Λ, (max (x Λ) (k - b) - (k - b)) ^ 2 / 2

theorem conditions_sub (b k : ℝ) (x y : Level) : conditions b k y - conditions b k x = ∫ Λ, ∫ τ in x Λ..y Λ, (τ + b - k)⁺ := by
  simp only [show ∀ τ, τ + b - k = τ - (k - b) from fun _ => by ring, integral_posPart]
  refine (integral_sub ?_ ?_).symm <;> exact Level.integrable_comp _ fun x => (max x (k - b) - (k - b)) ^ 2 / 2

variable (𝓢) in
theorem conditions_eq (l : ∀ Λ, k - b ≤ x Λ) : conditions b k x = 𝓢.w fun z => (x (𝓢.plane z) - (k - b)) ^ 2 / 2 := by
  rw [𝓢.mean_level_comp x fun x => (x - (k - b)) ^ 2 / 2]; simp [conditions, max_eq_left (l _)]

variable (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (p : 0 ≤ k)
include h p

omit [Unbounded (𝒰 : Filter I)] [Maximum 𝓢 𝒰] in
theorem dim_sub_le (x₀ : 0 ≤ x) (l : x ≤ y) (t : ∀ Λ, y Λ ≤ T) :
    𝓢.dim 𝒰 κ N N.lat y k - 𝓢.dim 𝒰 κ N N.lat x k ≤ (a + T) * (conditions b k y - conditions b k x) := by
  grw [OppositeSectionBounds.raise h p x₀ l, add_sub_cancel_left, conditions_sub, ← integral_const_mul]
  refine integral_mono (x.integrable_comp₂ y fun x y => ∫ τ in x..y, density a b k τ)
    (x.integrable_comp₂ y fun x y => (a + T) * ∫ τ in x..y, (τ + b - k)⁺) fun Λ => ?_
  simp only [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (l Λ) (monotone_density ..).intervalIntegrable (.const_mul ((continuous_posPart.comp (by fun_prop)).intervalIntegrable ..) _)
    fun τ i => mul_le_mul_of_nonneg_right (sup_le ?_ ?_) (posPart_nonneg _)
  all_goals linarith [i.1, i.2, t Λ, show 0 ≤ x Λ from x₀ Λ, h.flat.fst_pos]

theorem step (u : MeasurableSet U) (r : 0 < ρ) (v : ρ ≤ volume.real U) (e : ∀ Λ ∈ U, y Λ = x Λ) (mean : ∫ Λ, x Λ ≤ k) (s₀ : 0 ≤ s) (t : B + k / ρ + s ≤ T)
    (l : ∀ Λ, 0 ≤ x Λ ∧ k - b ≤ x Λ ∧ x Λ ≤ B ∧ x Λ ≤ y Λ ∧ y Λ ≤ x Λ + s) :
    (a + T) * (conditions b k y - conditions b k x) ≤ 𝓢.dim 𝒰 κ N N.lat y k - 𝓢.dim 𝒰 κ N N.lat x k + (T * b * s + (a + T) * s ^ 2 / 2) := by
  have n := h.sized
  obtain ⟨z, z₀, sum⟩ : ∃ z : Level, (∀ Λ, 0 ≤ z Λ ∧ z Λ ≤ k / ρ ∧ (z Λ = 0 ∨ y Λ = x Λ)) ∧ ∫ Λ, (x + z) Λ = k := by
    have : 0 ≤ ∫ Λ, x Λ := integral_nonneg fun Λ => (l Λ).1
    refine ⟨.restrict (.const _ ((k - ∫ Λ, x Λ) / volume.real U)) U, fun Λ => ?_, ?_⟩
    · by_cases i : Λ ∈ U <;> simp [SimpleFunc.restrict_apply _ u, i, e, div_nonneg p r.le, div_nonneg (sub_nonneg.2 mean)]
      gcongr; linarith
    · rw [SimpleFunc.coe_add, integral_add' (Level.integrable _) (Level.integrable _)]
      simp [SimpleFunc.coe_restrict _ u, integral_indicator u, mul_div_cancel₀ _ (r.trans_le v).ne']
  have x₀ : 0 ≤ x + z := fun Λ => add_nonneg (l Λ).1 (z₀ Λ).1
  have sub := n.dim_submodular_right le_rfl (x + z) y k k
  rw [show (x + z) ⊔ y = y + z by ext Λ; dsimp; grind, show (x + z) ⊓ y = x by ext Λ; dsimp; grind, max_self, min_self] at sub
  have free : 𝓢.dim 𝒰 κ N N.lat (x + z + s) (k + s) ≤ 𝓢.dim 𝒰 κ N N.lat (x + z + s) k := by
    have j := n.has_largest (x + z + s) k
    refine n.dim_le (.of_le_zero n.toEven j.le j.points.le ?_) (n.lengthLe_dim le_rfl _ _)
    have := Maximum.gaussShare_le (m := x + z + s) h.flat.toRect j.le fun Λ => add_nonneg (x₀ Λ) s₀
    rw [SimpleFunc.coe_add, integral_add' (Level.integrable _) (Level.integrable _), sum, j.points] at this
    simpa using this
  rw [h.flat.dim_add_const x₀ p s₀] at free
  have rest := dim_sub_le (x := y + z) (y := x + z + s) (T := T) h p (fun Λ => by dsimp; grind) (fun Λ => by dsimp; grind) fun Λ => by dsimp; grind
  have : conditions b k (x + z + s) - conditions b k (y + z) + (conditions b k y - conditions b k x) = s * ((∫ Λ, (x + z) Λ) - (k - b)) + s ^ 2 / 2 := by
    trans 𝓢.w fun w => s * ((x + z) (𝓢.plane w) - (k - b)) + s ^ 2 / 2
    · iterate 4 rw [conditions_eq 𝓢 fun Λ => by (try dsimp); grind]
      simp only [← Weight.map_sub, ← Weight.map_add]
      exact 𝓢.w.congr fun w => by dsimp; obtain e | e := (z₀ (𝓢.plane w)).2.2 <;> rw [e] <;> ring
    · simp [-SimpleFunc.coe_add]
  rw [sum] at this
  linear_combination rest + free + sub + (a + T) * this

theorem le_dim_sub (u : MeasurableSet U) (r : 0 < ρ) (v : ρ ≤ volume.real U) (v' : ρ ≤ volume.real Uᶜ) (mean : ∫ Λ, y Λ ≤ k) (t : 2 * B + k / ρ ≤ T)
    (l : ∀ Λ, 0 ≤ x Λ ∧ k - b ≤ x Λ ∧ x Λ ≤ y Λ ∧ y Λ ≤ B) :
    (a + T) * (conditions b k y - conditions b k x) ≤ 𝓢.dim 𝒰 κ N N.lat y k - 𝓢.dim 𝒰 κ N N.lat x k + (2 * T * b * B + B ^ 2) := by
  have B₀ : 0 ≤ B := by have := l (1 : G); grind
  obtain ⟨n, big⟩ := exists_nat_ge (max (a + T) 1)
  obtain ⟨big, one⟩ := max_le_iff.1 big
  obtain ⟨s, s₀, s₁, e⟩ : ∃ s ≥ 0, s ≤ B ∧ n * s = B := ⟨B / n, by positivity, div_le_self B₀ one, by field_simp⟩
  let f (t : ℝ) : Level := y ⊓ (x + t)
  have m {z : Level} (i : z ≤ y) : ∫ Λ, z Λ ≤ k := (integral_mono z.integrable y.integrable i).trans mean
  have all (j : ℕ) : (a + T) * (conditions b k (f (j * s)) - conditions b k x) ≤
      𝓢.dim 𝒰 κ N N.lat (f (j * s)) k - 𝓢.dim 𝒰 κ N N.lat x k + 2 * j * (T * b * s + (a + T) * s ^ 2 / 2) := by
    induction j with
    | zero => simp [show f 0 = x by ext Λ; simp [f, l]]
    | succ j ih =>
      have : 0 ≤ j * s := by positivity
      rw [Nat.cast_succ, add_one_mul (j : ℝ)]
      generalize j * s = w at *
      let z : Level := .piecewise U u (f w) (f (w + s))
      have := step (x := f w) (y := z) (B := B) (T := T) h p u r v (by simp +contextual [z]) (m inf_le_left) s₀ (by linarith) fun Λ => by
        have := l Λ; dsimp [z, f, Set.piecewise]; grind
      have := step (x := z) (y := f (w + s)) (B := B) (T := T) h p u.compl r v' (by simp +contextual [z])
        (m fun Λ => by dsimp [z, f, Set.piecewise]; split <;> simp) s₀ (by linarith) fun Λ => by have := l Λ; dsimp [z, f, Set.piecewise]; grind
      linarith
  have := all n
  rw [e, show f B = y by ext Λ; have := l Λ; dsimp [f]; grind] at this
  subst e
  linear_combination this + n * s ^ 2 * big

omit h p in
theorem integral_le_dim_sub_dim {m : Level} (m₀ : 0 ≤ m) (mean : ∫ Λ, max (m Λ) (k - b) ≤ k) (ε) (e : 0 < ε) : ∀ᶠ a in atTop, ∀ (N : Fam K P I) κ,
    𝓢.IsFrame 𝒰 N.familySample κ a b → a * ((∫ Λ, ∫ τ in 0..m Λ, (τ + b - k)⁺) - ε) ≤ 𝓢.dim 𝒰 κ N N.lat m k - 𝓢.dim 𝒰 κ N N.lat 0 k := by
  have p : 0 ≤ k := (integral_nonneg fun Λ => le_max_of_le_left (m₀ Λ)).trans mean
  obtain ⟨ρ, r, U, u, v, v'⟩ := exists_two_cells
  obtain ⟨B, B₀, mB, kB⟩ := Surface.exists_bound m (k - b)
  let T := 2 * B + k / ρ
  filter_upwards [eventually_ge_atTop ((2 * T * b * B + B ^ 2) / ε)] with a big N κ h
  have c (x : Level) : conditions b k (x ⊔ (k - b : ℝ)) = conditions b k x := by simp [conditions]
  have up := dim_sub_le (y := m ⊔ (k - b : ℝ)) h p m₀ le_sup_left fun Λ => max_le (mB Λ) kB
  have down := h.sized.dim_mono le_rfl le_rfl (le_sup_left (a := (0 : Level)) (b := (k - b : ℝ))) (le_refl k)
  have main := le_dim_sub (x := 0 ⊔ (k - b : ℝ)) (y := m ⊔ (k - b : ℝ)) h p u r v v' mean (le_refl T) fun Λ =>
    ⟨le_max_left .., le_max_right .., max_le_max_right _ (m₀ Λ), max_le (mB Λ) kB⟩
  simp only [c, sub_self, mul_zero] at up main
  rw [conditions_sub] at main
  have : 0 ≤ T * ∫ Λ, ∫ τ in 0..m Λ, (τ + b - k)⁺ :=
    mul_nonneg (by positivity) (integral_nonneg fun Λ => intervalIntegral.integral_nonneg (m₀ Λ) fun _ _ => posPart_nonneg _)
  simp only [SimpleFunc.coe_zero, Pi.zero_apply] at main
  linarith [(div_le_iff₀ e).1 big]

end RankTwoForms.Component.Curve
