import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Surjectivity
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Defect

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Crossing
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Stage
open Integers (PrimePlace placesOver window log_prime_pos)
open Marks (MeanLE)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h ξ d : ℝ} {n : ℕ} {p : Nat.Primes}

theorem meanLE_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} {f φ} (h : MeanLE μ d f)
    (m : MeasurePreserving φ ν μ) : MeanLE ν d fun x => f (φ x) :=
  let ⟨η, i, j, k⟩ := h
  ⟨η ∘ φ, m.integrable_comp_of_integrable i, (integral_map m.aemeasurable (m.map_eq ▸ i.1)).ge.trans (m.map_eq ▸ j), m.quasiMeasurePreserving.ae k⟩

variable (D) in
abbrev onPrime (p : Nat.Primes) : Measure (PrimePlace L) := (placesOver D p).map (Prod.mk p)

@[simp] theorem integral_onPrime (f : PrimePlace L → ℝ) : ∫ ω, f ω ∂onPrime D p = ∫ v, f (p, v) ∂placesOver D p :=
  (measurableEmbedding_prodMk_left p).integral_map f

instance : IsProbabilityMeasure (onPrime D p) := ⟨by simp [Measure.map_apply measurable_prodMk_left]⟩

theorem excess_pair_le {ω} (o : A.At ω) (ph : 0 < h) (l : h ≤ A.R) (X z τ) (k : ℕ) :
    letI a := D.thick (h / 4) (Z.pos z - A.t) ω
    letI z' := z * A.C.frob ω ^ k
    exc (redAt ω.2 a (A.Y z τ)) (redAt ω.2 a (A.Y z' τ)) ≤
      2 * (surplus A h z X (A.Y z τ) + surplus A h z' X (A.Y z' τ) + (rk (A.Y z τ) - filled A h X ω.2 a z)) := by
  have c := (o.crosses (u := 3 / 4 * h) (d := h / 4) (by positivity) (by positivity) (by linarith) l z k).le o.regular (Marks.thick_pos o.1 (by positivity) _)
  generalize D.thick _ _ ω = a, z * A.C.frob ω ^ k = z' at c ⊢
  have e := (excess_redAt_le ω.2 a ..).trans ((excess_mono₃ le_rfl (sup_le_sup_left (A.K_le_K' (u := 3 / 4 * h) (by positivity) (by linarith) l z') _)).trans
    (exc_sup_eq_mul_surplus (X := X) ph l (A.on_Y z' τ)).le)
  have rN := A.rk_K' (h := 3 / 4 * h) (by positivity) (by linarith) z'; have oN := A.on_K' (3 / 4 * h) z'
  generalize A.K' _ z' = N at c e rN oN
  rw [redAt_sup_indep ⟨_, A.on_Y .., oN⟩] at e
  have lies (z) := on_redAt (v := ω.2) (a := a) (A.on_Y z τ)
  have pμ := mul_pos ph A.μ_pos
  have one : exc (redAt ω.2 a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) ≤
      h * A.μ * (surplus A h z X (A.Y z τ) + (rk (A.Y z τ) - filled A h X ω.2 a z)) := by
    grw [filled_eq ph l, surplus, share, exc, exc, exc, sup_left_comm, ← sup_assoc, (redAt _ _).sup_le X (A.Y z τ), (redAt _ _).sup_le (X ⊔ _)]
    simp only [Spec.rk_eq, A.rk_K ph.le l, sub_sub_cancel]; have := A.μ_pos; field_simp; linarith
  have t := excess_triangle₄ (redAt ω.2 a (A.Y z τ)) (redAt _ _ X ⊔ redAt _ _ (A.K h z)) (redAt _ _ (A.Y z' τ) ⊔ redAt _ _ N)
  grw [one, excess_sup_le₂, e, excess_eq_zero₂.2 (le_sup_of_le_right c), exc, ← sup_assoc, A.rk_sup_red ((On _).sup (lies z) (lies z')) oN, A.rk_sup_red (lies z') oN, rN] at t
  have two := mul_le_mul_of_nonneg_right (show A.μ ≤ 3 / 2 * A.μ' by nlinarith only [A.μ_le, A.small, A.μ'_pos])
    (exc_nonneg (redAt ω.2 a (A.Y z τ)) (redAt ω.2 a (A.Y z' τ)))
  unfold exc at two ⊢
  exact le_of_mul_le_mul_left (by linear_combination 2 * t + h * two) pμ

theorem Grid.crossing (G : Grid A n) (m : h ∈ Icc A.R⁻¹ (A.R / 2)) (f : A.R ^ 7 ≤ exp ξ) (g : p ∈ A.C.good)
    (fills : ∀ i, Fills A h ξ p (G.τ i) (G.r i) (n : ℝ)⁻¹) (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ' ≤ d) (k : ℕ) :
    defect D A.Y (A.C.frob · ^ k) (onPrime D p) (h / 4) A.t ξ ≤ 16 / 3 * d + 104 * (A.b / n) := by
  choose F Ξ low fills using fills
  have pn := G.pos; have := A.b_pos; have := A.C.measurable_frob; have pε := A.ε_pos; have ph := (inv_pos.2 A.R_pos).trans_le m.1
  have l : h ≤ A.R := by linarith [m.2]
  have mean (ξ') (j : ξ ≤ ξ') := G.mean_surplus low m (by linarith [m.1, A.le_pow 7, exp_le_exp.2 j]) (H ξ' j)
  have snd := measurePreserving_snd (μ := placesOver D p) (ν := onBand Z ξ)
  have up := meanLE_comp (mean (ξ + k * log p) (by have := log_prime_pos p; simp; positivity)) <| measurePreserving_snd.comp <|
    (MeasurePreserving.id (placesOver D p)).skew_product (μc := onBand Z ξ) (g := fun v z => z * A.C.frob (p, v) ^ k) (by fun_prop)
      (.of_forall fun v => by simpa [A.C.pos_frob] using (preserving_mul (A.C.frob (p, v) ^ k) ξ).map_eq)
  have rest (i) : MeanLE ((placesOver D p).prod (onBand Z ξ)) (2 / n) fun x =>
      rk (A.Y x.2 (G.τ i)) - filled A h (Ξ i) x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) x.2 := by
    obtain ⟨S, s, v, k⟩ := ((G.level i).rk_eq f).exists_set
    refine ((meanLE_comp ((MeanLE.const _ (G.r i + A.ε)).add (.of ((integrable_const 1).indicator s))) snd).add
      (.of (integrable_filled (X := Ξ i) ph l).neg)).mono ?_ (.of_forall fun x => add_le_add_left ?_ _)
    · grw [integral_indicator_const _ s, smul_eq_mul, v, integral_neg', ← fills i, probReal_univ, div_eq_mul_inv]
      nlinarith only [A.small, pε, show 2 * A.ε ≤ (n : ℝ)⁻¹ by grw [G.small]; field_simp; linarith [G.big]]
    by_cases e : x.2 ∈ S
    · rw [indicator_of_mem e]; linarith [(G.level i).mem.1, rk_le_one (A.Y x.2 (G.τ i))]
    · rw [indicator_of_notMem e]; linarith [le_of_abs_le (k _ e)]
  have i : Integrable (fun x => flagDist x.1 (D.thick (h / 4) (Z.pos x.2 - A.t) (p, x.1)) (A.Y x.2) (A.Y (x.2 * A.C.frob (p, x.1) ^ k)))
    ((placesOver D p).prod (onBand Z ξ)) := BddReal.integrable (by fun_prop)
  simp only [defect, integral_onPrime]
  refine (integral_prod_symm _ i).ge.trans (MeanLE.integral_le ((((((meanLE_comp (mean ξ le_rfl) snd).add up).add
    ((MeanLE.sum (.range n) rest).mul (c := A.b / n) (by positivity))).add (.const _ (A.b / n))).mul (c := 8) (by simp)).mono ?_
    (Measure.quasiMeasurePreserving_fst.ae (A.ae_at g) |>.mono fun x o => ?_)) i)
  · rw [probReal_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ pn.ne']; linarith
  have e := (abs_le.1 (G.flagDist_near o.regular (Marks.thick_pos o.1 (div_pos ph four_pos) (Z.pos x.2 - A.t)) x.2 (x.2 * A.C.frob (p, x.1) ^ k))).2
  grw [Finset.sum_le_sum fun i _ => excess_pair_le o ph l (Ξ i) x.2 (G.τ i) k, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  dsimp only [Function.comp] at e ⊢; linarith

theorem stage_crossing (l : A.HasLevels) (big : (100 : ℝ) ≤ n) (small : A.ε ≤ ((n : ℝ) ^ 3)⁻¹) (m : h ∈ Icc (n : ℝ)⁻¹ n) (f : A.R ^ 20 ≤ exp ξ)
    (g : p ∈ A.C.good) (c : A.R ^ 6 ≤ log p ∨ A.Tiles ∧ log p * A.ε ≤ ((n : ℝ) ^ 3)⁻¹ ∧ 2 * h * log p + 4 * A.b ≤ A.w)
    (H : ∀ ξ' ≥ ξ, ∃ᶠ P in atTop, defect D A.Y A.C.frob (window D 1 P) h A.t ξ' ≤ d) (k : ℕ) :
    defect D A.Y (A.C.frob · ^ k) (onPrime D p) (h / 4) A.t ξ ≤ 16 / 3 * d + 104 * (A.b / n) := by
  have pn : (0 : ℝ) < n := by linarith
  have ph := (inv_pos.2 pn).trans_le m.1; have pε := A.ε_pos; have := A.R_pos
  obtain ⟨G⟩ := exists_grid l big (by grw [small]; field_simp; linarith)
  have nR : 2 * n ≤ A.R := le_trans (by field_simp; nlinarith) ((inv_le_inv₀ A.R_pos (by positivity)).1 (A.inv_le.trans small))
  have mem : h ∈ Icc A.R⁻¹ (A.R / 2) := ⟨(inv_anti₀ pn (by linarith)).trans m.1, by linarith [m.2]⟩
  refine G.crossing mem ((A.pow_le 7 20).trans f) g (fun i => ?_) H k
  obtain c | ⟨tiles, e, w⟩ := c
  · exact (fills_large (G.level i) ⟨mem.1, by linarith [m.2]⟩ ((A.le_pow 20).trans f) c).mono (by grw [small, ← m.1]; field_simp; nlinarith)
  refine (fills_small (G.level i) tiles mem ?_ ?_ g w).mono (le_of_eq_of_le (b := 8 * (log p * A.ε) * (22 + 8 / h)) (by ring) ?_)
  · grw [exp_sub, ← f, exp_one_lt_three]; field_simp; linarith [A.gap 0 10]
  · rw [← one_div, le_div_iff₀ pε]; exact e.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  · grw [e, ← m.1]; field_simp; nlinarith

end GaussianFoundations.SlidingFunctions.Cells.Crossing
