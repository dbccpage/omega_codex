import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.InertiaInvariants
import Gln.GaussianModel.QuaternionForms.Cone.LocalGroups

noncomputable section
set_option maxSynthPendingDepth 3
namespace QuaternionForms.Text.Spins
open Complex Set Filter Cone Spin Module
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {H : Subgroup S3} [IsClosed (H : Set S3)] {s : Spot}

def Expands (f : D → ℝ) (d : ℕ → ℕ) (β : ∀ n, Fin (d n) → ℝ) : Prop :=
  (∀ n, d n ≤ n + 1) ∧ ∀ σ, 0 < pos σ → HasSum (fun n => Real.exp (-pos σ / 2) ^ n • ∑ i, exp (β n i * pos σ * I)) (f σ)

theorem spinDim_le (n : ℕ) : spinDim n H ≤ n + 1 := by rify; exact (spinDim_eq n H).trans_le (le_of_abs_le (abs_spinCoeff_le n 1))

theorem exists_expands (Y : Shape D) (inj : Function.Injective (pos : D → ℝ)) : ∃ β, Expands (fun σ => (Y.density 1 1 σ).toReal) (spinDim · Y.H) β := by
  suffices h : ∀ n, ∃ β : Fin (spinDim n Y.H) → ℝ, ∀ σ, ∑ i, exp (β i * pos σ * I) = spinCoeff Y.H n (Y.rot σ) by
    choose β e using h
    exact ⟨β, spinDim_le, fun σ p => by simpa [e, Y.density_one_one] using hasSum_ofReal.2 (hasSum_newton Y.H (Factors.radius_lt p) (Y.rot σ))⟩
  intro n
  let f (σ) := spinFixed n Y.H ⟨Y.rot σ, Y.rot_mem_normalizer σ⟩
  have same {σ q} (m : (σ, q) ∈ Y.graph) (x) : spin n q (Subtype.val x) = (f σ x).1 := by
    rw [← mul_inv_cancel_left (Y.rot σ) q, map_mul]
    exact congrArg (spin n (Y.rot σ)) (x.2 ⟨⟨_, Y.H.le_normalizer (Y.mem_graph.1 m)⟩, Y.mem_graph.1 m⟩)
  let π : Representation ℂ D _ := ⟨⟨f, LinearMap.ext fun x => Subtype.ext ((same Y.graph.one_mem x).symm.trans (by simp))⟩,
    fun σ τ => LinearMap.ext fun x => Subtype.ext ((same (Y.rot_mul_mem σ τ) x).symm.trans congr($((spin n).map_mul _ _) x.1))⟩
  obtain ⟨b, β, e⟩ := exists_waves (π := π) ⟨fun σ x => (unitary_spin n).norm (Y.rot σ) x.1, fun x => continuous_induced_rng.2
    (Y.continuous_comp_rot (f := fun _ q => spin n q x.1) ((unitary_spin n).continuous x.1).snd' continuous_id fun _ _ m => same m x)⟩
    fun σ z x => by rw [inj (z.trans pos_one.symm), map_one]; rfl
  have t (σ) := (trace_diagonal b (e · σ)).symm.trans (trace_spinFixed n Y.H ⟨Y.rot σ, Y.rot_mem_normalizer σ⟩)
  have d : finrank ℂ _ = spinDim n Y.H := Nat.cast_injective (R := ℂ)
    (((LinearMap.trace_one ..).symm.trans (map_one (spinFixed n Y.H) ▸ trace_spinFixed n Y.H 1)).trans (congrArg ofReal (spinDim_eq n Y.H).symm))
  rw [← d]; exact ⟨β, t⟩

variable (D) in
def imaginaryExpCharacter₂ (β : ℝ) : D →* ℂ := ⟨⟨fun σ => exp (β * pos σ * I), by simp⟩, by simp [mul_add, add_mul, exp_add]⟩

theorem Expands.unique {f g : D → ℝ} {d d' β β'} (a : Expands f d β) (b : Expands g d' β') (e : ∀ σ, 0 < pos σ → f σ = g σ) (n : ℕ) :
    d n = d' n ∧ ∑ i, Finsupp.single (imaginaryExpCharacter₂ D (β n i)) (1 : ℂ) = ∑ i, .single (imaginaryExpCharacter₂ D (β' n i)) 1 := by
  have bound {d n : ℕ} (l : d ≤ n + 1) (x : Fin d → Circle) : ‖∑ i, (x i : ℂ)‖ ≤ n + 1 := (norm_sum_le ..).trans (by simp [Circle.norm_coe]; exact mod_cast l)
  have key {σ : D} (p : 0 < pos σ) (k : ℤ) : ∑ i, imaginaryExpCharacter₂ D (β n i) (σ ^ k) = ∑ i, imaginaryExpCharacter₂ D (β' n i) (σ ^ k) := by
    let g {d : ℕ → ℕ} (β : ∀ n, Fin (d n) → ℝ) (n i) := Circle.exp (β n i * pos σ)
    have val {d} (β n i) : (@g d β n i : ℂ) = imaginaryExpCharacter₂ D (β n i) σ := by simp [g, imaginaryExpCharacter₂]
    simpa [val, sub_eq_zero] using expansion_unique (g := (g β, g β')) (f := fun n x => ∑ i, (x.1 n i : ℂ) - ∑ i, (x.2 n i : ℂ)) (C := 2) (by fun_prop)
      (fun n x => (norm_sub_le_of_le (bound (a.1 n) _) (bound (b.1 n) _)).trans (two_mul _).ge) (Real.exp_pos _) (Cone.radius_lt p)
      ((eventually_gt_atTop 0).mono fun m z => by
        have q : 0 < pos (σ ^ m) := by simp [p, z]
        have := (a.2 _ q).sub (b.2 _ q)
        rw [e _ q, sub_self, radius_pow] at this
        exact this.congr_fun fun n => by simp only [Prod.pow_fst, Prod.pow_snd, Pi.pow_apply, Circle.coe_pow, val, ← map_pow]; exact smul_sub ..) n k
  obtain ⟨θ, p⟩ := Scaled.exists_pos (D := D)
  have card : d n = d' n := by simpa using key p 0
  refine ⟨card, linearIndependent_monoidHom D ℂ (funext fun σ => ?_)⟩
  obtain p | p | p := lt_trichotomy (pos σ) 0
  exacts [by simpa using key (σ := σ⁻¹) (by simpa) (-1), by simpa [imaginaryExpCharacter₂, p], by simpa using key p 1]

theorem unbounded [Finite H] (C : ℕ) : ∃ n, C < spinDim n H := by
  have low (q : S3) : ∃ c ≥ 0, ∀ m, 0 ≤ spinChar (2 * m) q + c := by
    have re : q.1.re = (ofCircle (.exp q.1.re.arccos)).1.re := by simp [Real.cos_arccos (abs_le.1 (abs_re_le q)).1 (abs_le.1 (abs_re_le q)).2]
    generalize Circle.exp _ = z at re
    simp only [show ∀ n, spinChar n q = spinChar n (ofCircle z) by simp only [spinChar, re, implies_true]]
    by_cases h : z.1 - z.1⁻¹ = 0
    · have : z.1 ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv₀ z.coe_ne_zero, ← sub_eq_zero, h]
      exact ⟨0, le_rfl, fun m => by rw [show spinChar _ _ = 2 * m + 1 from ofReal_injective (by simp [spinChar_ofCircle, ← mul_sub, zpow_mul, this])]; positivity⟩
    refine ⟨2 / ‖z.1 - z.1⁻¹‖, by positivity, fun m => neg_le_iff_add_nonneg.1 (abs_le.1 ((le_div_iff₀' (norm_pos_iff.2 h)).2 ?_)).1⟩
    rw [← Real.norm_eq_abs, ← norm_real, ← norm_mul, Factors.weyl]; exact (norm_sub_le ..).trans (by norm_num)
  choose c z l using low
  have := Fintype.ofFinite H
  obtain ⟨m, big⟩ := exists_nat_gt (Fintype.card H * C + ∑ h : H, c h)
  have e : spinCoeff H (2 * m) 1 = (Fintype.card H : ℝ)⁻¹ * ∑ h : H, spinChar (2 * m) h := by
    rw [spinCoeff, haarOn_finite, MeasureTheory.integral_smul_measure, MeasureTheory.integral_finsetSum_measure fun _ _ => MeasureTheory.integrable_dirac (by simp)]; simp
  have one := Finset.single_le_sum (s := .univ) (fun (h : H) _ => l h m) (Finset.mem_univ 1)
  refine ⟨2 * m, (Nat.cast_lt (α := ℝ)).1 ?_⟩
  rw [spinDim_eq, e, lt_inv_mul_iff₀ (by positivity)]
  simp [Finset.sum_add_distrib] at one; linarith [z 1, m.cast_nonneg (α := ℝ)]

theorem eq_pin (e : ∀ n, spinDim n H = if 4 ∣ n then 1 else 0) : ∃ g, H = conjBy g pin := by
  have k (n) := e n ▸ spinDim_eq n H
  obtain f | ⟨g, rfl⟩ | h | rfl := classification H
  · obtain ⟨n, l⟩ := unbounded (H := H) 1; grind
  · simpa [spinCoeff_conjBy, spinCoeff_circle] using k 2
  · exact h
  · simpa [spinCoeff_top] using k 4

theorem spinDim_of_density {Y : Shape D} (inj : Function.Injective (pos : D → ℝ)) (e : ∀ σ, 0 < pos σ → Y.density 1 1 σ = .ofReal (s.density (pos σ))) (n : ℕ) :
    spinDim n Y.H = if s.elim 4 0 ∣ n then 1 else 0 := by
  obtain ⟨β, a⟩ := exists_expands Y inj
  have one (K : Subgroup S3) [IsClosed (K : Set S3)] : Expands (fun σ : D => (newton K 1 (Real.exp (-pos σ / 2) • 1)).toReal) (spinDim · K) 0 :=
    ⟨spinDim_le, fun σ p => by simpa [← spinDim_eq] using hasSum_ofReal.2 (hasSum_newton K (Factors.radius_lt p) 1)⟩
  cases s
  · refine (a.unique (one pin) (fun σ p => by rw [e σ p, newton_pin_one (Factors.radius_lt p)]; rfl) n).1.trans (Nat.cast_injective (R := ℝ) ?_)
    by_cases h : 4 ∣ n <;> simp [spinDim_eq, spinCoeff_pin, h]
  · refine (a.unique (one ⊤) (fun σ p => by erw [e σ p, newton_top_one (Factors.radius_lt p).le 1, ENNReal.ofReal_one]) n).1.trans (Nat.cast_injective (R := ℝ) ?_)
    simp [spinDim_eq, spinCoeff_top]

variable {K : Type} [CField K] {α : Translations K GaussianFoundations.Flow.line} [α.Integral] {o : α.Place} (C : o.Completion)

theorem cones (h : o.IsOver s) {Y Y' : Shape o.D} (y : C.disc.Obeys Y') (same : Y'.density 1 1 = Y.density 1 1) :
    (∃ g, Y.H = conjBy g (s.elim pin ⊤)) ∧ ∀ σ, Y.rot σ ∈ Y.H := by
  obtain ⟨κ, A⟩ := α.arithmetic
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits h C
  have d := spinDim_of_density (Y := Y) o.pos_injective fun σ p => .trans (by
    rw [baseDensity, show inertia o.D = ⊥ from eq_bot_iff.2 fun σ m => o.pos_injective (m.trans pos_one.symm), Y'.image_bot, ← same, Y'.density_one_one])
    ((e ▸ C.local h y : Local s (μ s) _ _).base S A.full p)
  cases s
  · obtain ⟨g, e⟩ := eq_pin d
    exact ⟨⟨g, e⟩, fun σ => by simpa only [e, normalizer_conjBy, normalizer_pin] using Y.rot_mem_normalizer σ⟩
  · simp [eq_top_of_spinCoeff (H := Y.H) fun n => by rw [← spinDim_eq, d]; simp [spinCoeff_top]]

theorem image_inertia (h : o.IsOver s) (M : C.S.Covering) {Δ : Disc M.T.hat} {Y} (y : Δ.Obeys Y) : ∃ g, Y.image (inertia M.G) = conjBy g (s.elim pin ⊤) := by
  obtain ⟨Y', k, -⟩ := C.disc.exists_obeys
  rw [show inertia M.G = (M.π : M.G →* o.D).ker from Subgroup.ext fun σ => by simpa using o.pos_injective.eq_iff (a := M.π σ) (b := 1),
    ← Y.map_H (M.π : M.G →* o.D) M.π.isProperMap M.covers.surjective]
  exact (cones C h k (k.density_push y M.covers.nearQuot)).1

end QuaternionForms.Text.Spins
