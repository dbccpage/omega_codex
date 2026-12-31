import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.VanishingOrder
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.LocalEquations
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory
variable {Y Z : GaussianFoundations.Flow} (q : Onto Z Y) {α θ φ : Y → ℝ} {f : Z → ℝ} {ε η M : ℝ}

theorem integral_lift (c : Continuous φ) : ∫ σ, φ (q σ) = mass φ := by
  rw [mass, ← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable c.aestronglyMeasurable]

theorem Nice.lift (h : Nice φ) : Nice (φ ∘ q) :=
  have c := h.2.comp (map_continuous q)
  have s : HasCompactSupport (φ ∘ q) := .intro (Z.isCompact_preimage_pos (h.1.3.image Y.continuous_pos)) fun σ n =>
    image_eq_zero_of_notMem_tsupport (f := φ) (n ⟨_, ·, q.pos_map σ⟩)
  ⟨⟨fun _ => h.1.1 _, c.integrable_of_hasCompactSupport s, s⟩, c⟩

theorem exists_steps (x : Nice α) (y : Nice θ) (pos : 0 < mass α) (z : 0 ≤ η) (c : Continuous f) (b : ∀ σ, f σ ∈ Set.Icc 0 M) (s : Finset (Set Y))
    (h : ∀ U ∈ s, IsOpen U ∧ ∀ σ ∈ U, ∀ τ ∈ U, ∀ x, Y.shift σ α x ≤ Y.shift τ α x + η) {E : Set Z} (m : MeasurableSet E) (sub : E ⊆ q ⁻¹' ⋃₀ s) :
    ∃ l : List Z, (∀ σ ∈ l, σ ∈ E) ∧ (∀ x, mass α * (l.map fun σ => Y.shift (q σ) α x).sum ≤ ∫ σ in E, θ (q σ) * (Y.shift (q σ) α x + η)) ∧
      ∫ σ in E, θ (q σ) * f σ ≤ mass α * ((l.map f).sum + s.card * M) := by
  have int {f : Z → ℝ} (c : Continuous f) {E} : IntegrableOn (fun σ => θ (q σ) * f σ) E := (integrable_profile (y.lift q).1 c).integrableOn
  have co (u) : Continuous fun σ => Y.shift (q σ) α u + η := (x.2.comp (continuous_const.mul (map_continuous q).inv)).add continuous_const
  have M0 := (b 1).1.trans (b 1).2
  induction s using Finset.cons_induction generalizing E with
  | empty => exact ⟨[], by simp [show E = ∅ by simpa using sub]⟩
  | cons U s _ ih =>
    obtain ⟨⟨o, near⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    replace o := (o.preimage (map_continuous q)).measurableSet
    obtain ⟨l, mem, le, big⟩ := ih h (m.diff o) fun σ k => by simpa [show q σ ∉ U from k.2] using sub k.1
    suffices ∃ l : List Z, (∀ σ ∈ l, σ ∈ E) ∧ (∀ x, mass α * (l.map fun σ => Y.shift (q σ) α x).sum ≤ ∫ σ in E ∩ q ⁻¹' U, θ (q σ) * (Y.shift (q σ) α x + η)) ∧
        ∫ σ in E ∩ q ⁻¹' U, θ (q σ) * f σ ≤ mass α * ((l.map f).sum + M) by
      obtain ⟨l', mem', le', big'⟩ := this
      refine ⟨l ++ l', List.forall_mem_append.2 ⟨(mem · · |>.1), mem'⟩, fun u => ?_, ?_⟩ <;> simp only [List.map_append, List.sum_append, Finset.card_cons, Nat.cast_succ]
      exacts [by linarith [le u, le' u, integral_inter_add_sdiff (s := E) o (int (co u))], by linarith [integral_inter_add_sdiff (s := E) o (int c)]]
    obtain e | ne := (E ∩ q ⁻¹' U).eq_empty_or_nonempty
    · exact ⟨[], by simp [e, mul_nonneg pos.le M0]⟩
    set w := ∫ σ in E ∩ q ⁻¹' U, θ (q σ)
    have w0 : 0 ≤ w := integral_nonneg fun _ => y.1.1 _
    obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, n * mass α ≤ w ∧ w < (n + 1) * mass α := ⟨_, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩
    obtain ⟨σ, k, best⟩ : ∃ σ ∈ E ∩ q ⁻¹' U, ∫ σ in E ∩ q ⁻¹' U, θ (q σ) * f σ ≤ f σ * ((n + 1) * mass α) := by
      by_contra! h
      have p := w0.trans_lt hi
      have := setIntegral_mono_on (int c) (int continuous_const) (m.inter o) fun σ k => mul_le_mul_of_nonneg_left ((le_div_iff₀ p).2 (h σ k).le) (y.1.1 _)
      rw [integral_mul_const, ← mul_div_assoc, le_div_iff₀ p] at this
      nlinarith [(mul_nonneg (b _).1 p.le).trans_lt (h _ ne.some_mem)]
    refine ⟨.replicate n σ, by simp [k.1], fun u => le_trans ?_ (setIntegral_mono_on (int continuous_const) (int (co u)) (m.inter o) fun τ j =>
      mul_le_mul_of_nonneg_left (near _ k.2 _ j.2 u) (y.1.1 _)), ?_⟩ <;> simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul, integral_mul_const]
    exacts [by nlinarith [(x.shift (q σ)).1.1 u], by nlinarith [(b σ).2]]

theorem FactorDiagonalFamily.eventually_round {L : Lin} [World L] [Sheaves L] [Places L] {e : GaussianFoundations.Curve L Y} [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e]
    (k : FactorDiagonalFamily e) (h : Nice φ) (pos : 0 < ε) : ∀ᶠ i in atTop,
    ∀ (f : Z → ℝ) (M) (G : (Y → ℝ) → ℝ), Continuous f → (∀ σ, f σ ∈ Set.Icc 0 M) → (∀ ξ σ, IsProfile ξ → ξ ≤ φ → G ξ + mass (k.α i) * f σ ≤ G (ξ + Y.shift (q σ) (k.α i))) →
      ∃ ξ, IsProfile ξ ∧ ξ ≤ φ ∧ G 0 + ∫ σ, φ (q σ) * f σ ≤ G ξ + ε * M := by
  obtain ⟨θ, w, heavy, -⟩ := h.isOpen.exists_within (half_pos pos)
  have y : Nice θ := ⟨w.profile, w.continuous⟩
  obtain ⟨η, near, z : 0 < η⟩ := (((y.1.3.eventually_forall_of_forall_eventually (x₀ := (0, 1)) (P := fun (p : ℝ × Y) x => θ x + p.1 < φ (p.2 * x)) fun x m =>
    ContinuousAt.eventually_lt (by have := y.2; fun_prop) (by have := h.2; fun_prop) (by simpa using w.3 x m)).curry_nhds.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := .Ioi 0))).exists
  obtain ⟨δ, d, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 near
  obtain ⟨γ, g, small⟩ := exists_pos_mul_lt z (mass θ); obtain ⟨R, ball⟩ := y.1.3.isBounded.subset_closedBall 1
  filter_upwards [FactorDiagonalFamily.eventually_le d, FactorDiagonalFamily.eventually_le g, FactorDiagonalFamily.eventually_le (half_pos pos), tendsto_natCast_atTop_atTop.eventually_ge_atTop R] with i thin tiny half wide f M G c b step
  obtain ⟨s, few, cover, fine⟩ := k.fine i
  have diag := k.diagonal i; have x : Nice (k.α i) := ⟨diag.thin.1, diag.continuous⟩; have ρ := diag.mass_pos; have M0 := (b 1).1.trans (b 1).2
  have int {f : Z → ℝ} (c : Continuous f) : Integrable fun σ => θ (q σ) * f σ := integrable_profile (y.lift q).1 c
  obtain ⟨l, mem, le, big⟩ := exists_steps q x y ρ (by positivity) c b s fine ((isClosed_tsupport θ).preimage (map_continuous q)).measurableSet
    fun σ m => cover ((ball m).trans wide)
  have all (f : Z → ℝ) : ∫ σ in q ⁻¹' tsupport θ, θ (q σ) * f σ = ∫ σ, θ (q σ) * f σ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun σ n => by simp [image_eq_zero_of_notMem_tsupport (f := θ) n]
  have below {u σ} (m : σ ∈ tsupport θ) (n : Y.shift σ (k.α i) u ≠ 0) : θ σ + η < φ u := by simpa using near ((diag.thin.3 n).trans thin) σ m
  replace le (u) : (l.map fun σ => Y.shift (q σ) (k.α i) u).sum ≤ φ u := by
    by_cases! some : ∀ σ ∈ l, Y.shift (q σ) (k.α i) u = 0
    · exact (List.sum_eq_zero (List.forall_mem_map.2 some)).trans_le (h.1.1 u)
    obtain ⟨σ, m, n⟩ := some
    have a : Integrable fun σ => Y.shift σ (k.α i) u := (x.1.2.comp_mul_left u).comp_inv
    have co : Continuous fun σ => Y.shift σ (k.α i) u + 1 / (i + 1) * mass (k.α i) := (x.2.comp (by fun_prop)).add continuous_const
    have := (((le u).trans_eq (all _)).trans_eq (integral_lift q (y.2.mul co))).trans (integral_mono (integrable_profile y.1 co)
      ((a.const_mul (φ u - η)).add (y.1.2.mul_const (1 / (i + 1) * mass (k.α i)))) fun τ => (mul_add ..).trans_le (add_le_add ?_ le_rfl))
    · rw [integral_add' (a.const_mul _) (y.1.2.mul_const _), integral_const_mul, integral_mul_const,
        show ∫ σ, Y.shift σ (k.α i) u = mass (k.α i) from (integral_inv_eq_self (k.α i <| u * ·) _).trans (integral_mul_left_eq_self ..), ← mass] at this
      have := mass_nonneg y.1
      exact le_of_mul_le_mul_left (by linear_combination ‹_ ≤ _ + _› + mass (k.α i) * (mass θ * tiny + small.le)) ρ
    obtain e | n' := eq_or_ne (Y.shift τ (k.α i) u) 0
    · simp [e]
    refine mul_le_mul_of_nonneg_right ?_ ((x.shift τ).1.1 u)
    by_cases t : τ ∈ tsupport θ
    exacts [by linarith [below t n'], by linarith [below (mem σ m) n, y.1.1 (q σ), image_eq_zero_of_notMem_tsupport t]]
  have gain : letI ξ u := (l.map fun σ => Y.shift (q σ) (k.α i) u).sum; IsProfile ξ ∧ G 0 + mass (k.α i) * (l.map f).sum ≤ G ξ := by
    clear big mem
    induction l with
    | nil => exact ⟨IsOpenProfile.zero.profile, by simp [Pi.zero_def]⟩
    | cons σ l ih =>
      simp only [List.map_cons, List.sum_cons, add_comm (Y.shift ..)] at le ⊢
      have le (u) := (le_add_of_nonneg_right ((x.shift _).1.1 u)).trans (le u)
      exact ⟨(ih le).1.add (x.shift _).1, le_trans (by linarith [(ih le).2]) (step _ σ (ih le).1 le)⟩
  refine ⟨_, gain.1, le, ?_⟩
  have p := Nice.lift q ⟨h.1.sub y.1 (w.le h.isOpen), h.2.sub y.2⟩
  have := integral_mono (integrable_profile p.1 c) (p.1.2.mul_const M) fun σ => mul_le_mul_of_nonneg_left (b σ).2 (p.1.1 σ)
  rw [integral_mul_const, Function.comp_def, integral_lift q (h.2.sub y.2), mass_sub h.1 y.1] at this; simp only [Pi.sub_apply, sub_mul] at this
  rw [integral_sub (by exact integrable_profile (h.lift q).1 c) (int c)] at this; rw [all] at big
  linear_combination this + big + gain.2 + M * (few + half + heavy.le)

end FormsAsCovers.Summit.Prime
