import Gln.Reciprocity.FontaineMazur.Fibres.GridFibreTheorem
import Gln.Reciprocity.FontaineMazur.Fibres.GridApproximation
import Gln.Reciprocity.FontaineMazur.Fibres.Mismatch
import Gln.Reciprocity.FontaineMazur.Fibres.Parameters

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

namespace Parameters

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} [W.IsNeutral] {C : ℕ}
  {b M γ θ Γ r : ℝ} {z : Marking K W} (par : Parameters C M γ θ Γ r) (dimS : S.dim = 1) (dim : W.dim = 1)
  (τ : Tensor S W Q) (bad_le : ∀ p ∈ bad, (p : ℝ) ≤ M) (jets : HasJets V S C γ) (hb : 0 < b)
  (size : HasSize b M z)
include par dimS dim τ bad_le jets hb size

theorem far {x : ℝ} (hx : 1 ≤ θ ^ 80 * exp x) {p : ℕ} (hp : p.Prime) (good : p ∉ bad) {j : ℕ} (hj : 1 ≤ j)
    {δ : ℝ} (hδ : 0 ≤ δ) (le : δ * (6 * Γ) ≤ b * exp x) :
    𝔼 κ, mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤
      δ * log p / M := by
  have θ0 := par.pos
  have θ1 : θ ≤ 1 := by linarith [par.mesh_le]
  have θr : θ ≤ r := by linarith [par.le_radius]
  have r0 := par.radius_pos
  have hM := par.one_le
  have hΓ := par.two_le
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = 2 * M * Γ := ⟨⟨_, by positivity⟩, rfl⟩
  have d1 : (1 : ℝ) ≤ d := by rw [hd]; nlinarith only [hM, hΓ]
  obtain ⟨x₀, e₀⟩ : ∃ x₀, exp x₀ = exp x * θ ^ 20 := ⟨_, exp_log (by positivity)⟩
  have far₀ : 1 ≤ θ ^ 60 * exp x₀ := hx.trans_eq (by rw [e₀]; ring)
  have x₀x : x₀ ≤ x := exp_le_exp.1 (e₀ ▸ mul_le_of_le_one_right (exp_pos x).le (pow_le_one₀ θ0.le θ1))
  obtain ⟨J, cells, share⟩ := jets.far (b := b * d) (by positivity) θ0 par.const_le par.conductor x
  simp only [← e₀, exp_le_exp] at cells
  have hT : (exp x * θ ^ 30 + 1) / θ ^ 9 ≤ exp x₀ := by
    have : θ ^ 80 * exp x ≤ θ ^ 30 * exp x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one θ0.le θ1 (by norm_num)) (exp_pos x).le
    have := mul_le_of_le_one_right (a := exp x * θ ^ 29) (b := 2 * θ) (by positivity)
      (by linarith [par.mesh_le])
    rw [e₀, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨z', centres, a, H, norm, close, -⟩ := size.exists_setup V dimS dim hb hM hd J θ0 par.log_le
    par.small (by positivity) (par.spread far₀).1 (fun p h => par.log_lt far₀ (bad_le p h)) hT (y := x)
    (fun v hv => .inr (by linarith [cells v hv, (par.spread far₀).2, log_nonneg hM])) θr par.radius_le_one
  obtain ⟨x', mem, core⟩ := H.exists_far τ cells (filter_subset (fun u => |u - x| ≤ r) _) (ω := r / (C + 1))
    (by positivity) (by
      have : 0 ≤ ∑ u ∈ J.cells with |u - x| ≤ r, J.share u :=
        sum_nonneg fun u hu => J.share_nonneg u (mem_filter.1 hu).1
      rw [div_le_iff₀ (by positivity)]
      linarith [share r ⟨θr, par.radius_le_one⟩])
  obtain ⟨cell, near⟩ := mem_filter.1 mem
  have x₀x' := cells x' cell
  have step : 0 ≤ j * log p := by positivity
  have le' : δ ≤ b * exp x' / (2 * Γ) := by
    have : exp x ≤ 3 * exp x' := exp_le_three_mul_exp (by linarith [abs_le.1 near, par.radius_le_one])
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this hb.le]
  specialize core hp good hj (δ := d * (b * exp x' / (2 * Γ))) (by positivity) (le_of_eq (by field_simp))
  refine (expect_le_expect fun κ _ => mismatch_le_of_affine V p hδ (by positivity) le' (norm x' x₀x' κ)
    (fun g => norm (x' + j * log p) (by linarith) (g ^ j * κ)) (par.radius_le.trans d1)
    (close x x₀x x' x₀x' near κ)
    fun g => close (x + j * log p) (by linarith) _ (by linarith) (by simpa using near) _).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, div_eq_mul_one_div _ M]
  refine (add_le_add (mul_le_mul_of_nonneg_left core (by positivity)) le_rfl).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left par.error (by positivity)))
  rw [hd]
  field_simp
  ring

theorem near (means : ∀ u κ, (z u κ).mean = (z u 1).mean) (x : ℝ) :
    ∃ (κ : K) (h : RealFiltration W.Sub) (exceptions : Finset ℕ),
      HtLE h (b * (θ ^ (C + 62))⁻¹ * (1 + exp x)) ∧
      ∑ p ∈ exceptions, log p ≤ (θ ^ (C + 62))⁻¹ * (1 + exp (-x)) ∧
      ∀ {p : ℕ}, p.Prime → p ∉ bad → p ∉ exceptions → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {δ : ℝ}, 0 ≤ δ → δ * (6 * Γ) ≤ b * exp x →
        mismatch V p δ h (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤ δ * log p / M := by
  have θ0 := par.pos
  have θ1 : θ ≤ 1 := by linarith [par.mesh_le]
  have r0 := par.radius_pos
  have r1 := par.radius_le_one
  have hM := par.one_le
  have hΓ := par.two_le
  have ex := exp_pos x
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ) = 2 * M * Γ := ⟨⟨_, by positivity⟩, rfl⟩
  have d1 : (1 : ℝ) ≤ d := by rw [hd]; nlinarith only [hM, hΓ]
  obtain ⟨x₀, e₀⟩ : ∃ x₀, exp x₀ = (1 + exp x) / θ ^ (C + 60) := ⟨_, exp_log (by positivity)⟩
  have low {k : ℕ} (hk : k ≤ C + 60) : 1 + exp x ≤ θ ^ k * exp x₀ := by
    rw [← div_le_iff₀' (by positivity), e₀]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one θ0.le θ1 hk)
  have far₀ : 1 ≤ θ ^ 60 * exp x₀ := by linarith [low (k := 60) (by omega)]
  have xx₀ : x ≤ x₀ := exp_le_exp.1 (by linarith [low (k := 0) (by omega)])
  obtain ⟨J, cells⟩ := jets.near (b := b * d) (by positivity) θ0 par.const_le par.conductor x
  have hT : (exp x / θ ^ C + 1) / θ ^ 9 ≤ exp x₀ := by
    rw [div_add_one (by positivity), div_div, ← pow_add, div_le_iff₀' (by positivity)]
    linarith [low (k := C + 9) (by omega), pow_le_one₀ (n := C) θ0.le θ1]
  obtain ⟨z', centres, a, H, norm, close, mean_le⟩ := size.exists_setup V dimS dim hb hM hd J θ0 par.log_le
    par.small (by positivity) (par.spread far₀).1 (fun p h => par.log_lt far₀ (bad_le p h)) hT
    (fun v hv => .inl (cells v hv)) (by linarith [par.le_radius]) r1
  obtain ⟨x', cell, κ, h, bounded, ht, core⟩ := H.exists_near τ (mean_le means)
  have near := (cells x' cell).trans par.le_radius
  obtain ⟨near₁, near₂⟩ := abs_le.1 (near.trans r1)
  have up : exp x ≤ 3 * exp x' := exp_le_three_mul_exp (by linarith)
  have both : exp x' + exp x₀ ≤ 4 * exp x₀ := by linarith [exp_le_three_mul_exp (x := x') (y := x₀) (by linarith)]
  obtain ⟨E, few, core⟩ := core (δ := d * (b * exp x' / (2 * Γ))) (by positivity) (le_of_eq (by field_simp))
  refine ⟨κ, (d • h).translate a, E ∪ Primes.between 0 (exp (1 + (x₀ - x))),
    ((ht.smul d).translate a).mono ?_, ?_, fun {p} hp good not j hj δ hδ le => ?_⟩
  · calc _ ≤ d * (10 * (b * d) * (4 * exp x₀) / θ) := by gcongr
      _ = 40 * (2 * M * Γ) ^ 2 * θ * (b * (θ ^ (C + 62))⁻¹ * (1 + exp x)) := by
          rw [hd, e₀]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) par.sq_le
  · have h₁ : ∑ p ∈ E, log p ≤ 24 * Γ / θ * exp (x₀ - x) :=
      calc _ ≤ _ := (le_div_iff₀' (by positivity)).2 few
        _ ≤ b * d * (4 * exp x₀) / (θ * (d * (b * (exp x / 3) / (2 * Γ)))) := by gcongr; linarith
        _ = _ := by rw [exp_sub]; field_simp; ring
    have h₂ := Primes.sum_log_le (s := Primes.between 0 (exp (1 + (x₀ - x)))) (Y := 3 * exp (x₀ - x))
      (by positivity) fun p hp =>
        ⟨(Primes.mem_between.1 hp).1, (Primes.mem_between.1 hp).2.2.trans (exp_le_three_mul_exp le_rfl)⟩
    calc _ ≤ _ := Primes.sum_le_add_of_subset_union log_natCast_nonneg fun _ => mem_union.1
      _ ≤ _ := add_le_add h₁ h₂
      _ = (24 * (Γ * θ) + 21 / 5 * θ ^ 2) * ((θ ^ (C + 62))⁻¹ * (1 + exp (-x))) := by
          rw [exp_sub, exp_neg, e₀]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (by nlinarith only [par.small, par.mesh_le, θ0])
  rw [mem_union, not_or, Primes.mem_between] at not
  have large : 1 + (x₀ - x) ≤ log p := (le_log_iff_exp_le (mod_cast hp.pos)).2
    (le_of_not_ge fun h => not.2 ⟨hp, p.cast_nonneg, h⟩)
  have step : log p ≤ j * log p := le_mul_of_one_le_left (log_natCast_nonneg p) (mod_cast hj)
  have le' : δ ≤ b * exp x' / (2 * Γ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left up hb.le]
  have far₁ : x₀ ≤ x + j * log p := by linarith only [large, step]
  have far₂ : x₀ ≤ x' + j * log p := by linarith only [large, step, near₁]
  specialize core hp good not.1 (by linarith only [large, near₁]) hj
  refine (mismatch_le_of_affine V p hδ (by positivity) le' (norm_le_of_isBounded dim bounded zero_le_one)
    (fun g => norm _ far₂ (g ^ j * κ)) (par.radius_le.trans d1) (a := a) (by rw [dist_self]; positivity)
    fun g => close _ far₁ _ far₂ (by simpa using near) _).trans ?_
  have weaken : 1000 * (Γ * θ) ≤ 2000 * Γ ^ 2 * θ * (C + 1) / r :=
    calc _ = 1000 * Γ ^ 1 * θ * (0 + 1) / 1 := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith only [hΓ]
  rw [div_eq_mul_one_div _ M]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (core.trans (mul_le_mul_of_nonneg_right weaken (by positivity))) (by positivity)) le_rfl).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left par.error (by positivity)))
  rw [hd]
  field_simp

end Parameters

theorem hasFibres_of_hasJets (C : ℕ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K]
    {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ}
    [W.IsNeutral] {γ : ℝ}, S.dim = 1 → W.dim = 1 → Tensor S W Q → 2 ≤ γ → (∀ p ∈ bad, (p : ℝ) ≤ γ) →
    HasJets V S C γ → HasFibres V W C' γ := by
  obtain ⟨M₀, par⟩ := (eventually_parameters C).exists_forall_of_atTop
  obtain ⟨a, ha, large⟩ := ((Filter.eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop M₀)).exists
  refine ⟨1600 * (C + 1) * a, fun {Λ K _ _ P bad law V S W Q _ γ} dimS dim τ hγ bad_le jets => ?_⟩
  have grow {M : ℝ} (hM : γ ≤ M) : M ≤ M ^ a := le_self_pow₀ (by linarith) (by omega)
  replace par {M : ℝ} (hM : γ ≤ M) :=
    par (M ^ a) (large.trans (by gcongr; linarith)) γ hγ (hM.trans (grow hM))
  replace bad_le {M : ℝ} (hM : γ ≤ M) (p) (hp : p ∈ bad) := (bad_le p hp).trans (hM.trans (grow hM))
  have power {M : ℝ} (hM : γ ≤ M) {k : ℕ} (hk : k ≤ 80 * (C + 1)) :
      (((M ^ a) ^ 20)⁻¹ ^ k)⁻¹ ≤ M ^ (1600 * (C + 1) * a) := by
    rw [inv_pow, inv_inv, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by nlinarith)
  have depth {M δ : ℝ} (hM : γ ≤ M) (hδ : 0 ≤ δ) : δ * (6 * (20 * (C + 1) * (γ + log (M ^ a)))) ≤
      δ * ((1600 * (C + 1) * a : ℕ) * (γ + log M)) := by
    have := log_nonneg (x := M) (by linarith)
    calc _ = δ * (120 * (C + 1) * (1 * γ + a * log M)) := by rw [log_pow]; ring
      _ ≤ δ * (1600 * (C + 1) * (a * γ + a * log M)) := by gcongr; exacts [by norm_num, mod_cast ha]
      _ = _ := by push_cast; ring
  have error {M δ : ℝ} (hM : γ ≤ M) (hδ : 0 ≤ δ) (p : ℕ) : δ * log p / M ^ a ≤ δ * log p / M :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (grow hM)
  constructor
  · intro b M z hb hM size x hx p hp good j hj δ hδ le
    have pos : 0 < M := by linarith
    exact ((par hM).far dimS dim τ (bad_le hM) jets hb (size.mono hb.le pos (grow hM))
      ((inv_le_iff_one_le_mul₀' (by positivity)).1 ((power hM (by omega)).trans hx)) hp good hj hδ
      ((depth hM hδ).trans le)).trans (error hM hδ p)
  · intro b M z hb hM size means x
    obtain ⟨κ, h, E, ht, few, congr⟩ :=
      (par hM).near dimS dim τ (bad_le hM) jets hb (size.mono hb.le (by linarith) (grow hM)) means x
    have := power hM (k := C + 62) (by omega)
    exact ⟨κ, h, E, ht.mono (by gcongr), few.trans (by gcongr), fun hp good not _ hj _ hδ le =>
      (congr hp good not hj hδ ((depth hM hδ).trans le)).trans (error hM hδ _)⟩

end FontaineMazurTheory.Fibres
