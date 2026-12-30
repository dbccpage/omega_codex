import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Filter Topology Set MeasureTheory Zeros Zeta LFun ComplexConjugate
open Complex (I exp)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z Z' : Flow} (q : Onto Z Z') {χ : Z → ℂ} {χ' : Z' → ℂ} {ψ : Z' → ℝ} {τ : ℝ}

theorem exists_twist {ι : Type} [Fintype ι] [DecidableEq ι] (π : Z →* Matrix ι ι ℂ) (c : Continuous π) (u : ∀ z, π z⁻¹ = star (π z)) (i : ι)
    (irr : ∀ M, (∀ z, Commute M (π z)) → ∃ c : ℂ, M = c • 1) : ∃ χ ∈ Irr Z, ∃ τ : ℝ, ∀ z, (π z).trace = χ z * exp (τ * Z.pos z * I) := by
  have e t : π (Z.real t) = π (Z.real t) i i • 1 := by
    obtain ⟨c, e⟩ := irr _ fun z => Commute.map (Z.real_comm t z) π; rw [e]; simp
  have mul t z : π (Z.real t * z) = π (Z.real t) i i • π z := by rw [map_mul]; nth_rw 1 [e]; simp
  have one t : ‖π (Z.real t) i i‖ = 1 := by
    have := congr($(mul t (Z.real t)⁻¹) i i)
    simp only [mul_inv_cancel, map_one, u, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.star_apply, smul_eq_mul, Complex.star_def, Complex.mul_conj'] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast this.symm)
  obtain ⟨l, h⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := ℝ) ⟨fun t => ⟨_, mem_sphere_zero_iff_norm.2 (one t)⟩, Subtype.ext (by simp),
    fun s t => Subtype.ext (by simpa [Z.real_add] using! congr($(mul s (Z.real t)) i i))⟩ (((c.comp Z.continuous_real).matrix_elem i i).subtype_mk _)
  have split z : π z = exp (l 1 * Z.pos z * I) • π (Z.phase z) := by
    conv_lhs => rw [← Z.real_mul_phase z, mul]
    refine congrArg (· • _) ((congrArg Subtype.val (h _)).trans (congrArg (fun x => exp (x * I)) ?_))
    rw [mul_comm]; norm_cast; simpa using l.map_smul (Z.pos z) 1
  refine ⟨_, ⟨⟨ι, π.comp Z.phase, c.comp (by fun_prop), by simp [u], by simp [Z.phase_apply, -map_mul, ← Z.real_add]⟩, ⟨⟨i⟩, fun M k => irr M fun z => ?_⟩, rfl⟩, l 1, fun z => ?_⟩
  · rw [split]; exact (k z).smul_right _
  · rw [split, Matrix.trace_smul, mul_comm (URep.char ..)]; rfl

theorem exists_pull (h : χ' ∈ Irr Z') : ∃ χ ∈ Irr Z, ∃ τ : ℝ, ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I) := by
  obtain ⟨σ, ⟨⟨i⟩, h⟩, rfl⟩ := h
  exact exists_twist (σ.hom.comp q.hom.1) (σ.continuous.comp q.hom.2) (by simp [σ.unitary]) i fun M k => h M (q.surjective.forall.2 k)

theorem exists_push (h : χ ∈ Irr Z) (o : IsOpenProfile ψ) {t} (n : normSq χ t (ψ ∘ q) ≠ 0) :
    ∃ χ' ∈ Irr Z', ∃ τ : ℝ, ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I) := by
  obtain ⟨σ, (h : σ.Irreducible), rfl⟩ := h
  have b := (show IsOpenProfile (ψ ∘ q) from let ⟨a, b, c, d⟩ := q.isOpenProfile ⟨o.1, o.2, o.3, o.4⟩; ⟨a, b, c, d⟩).isBdd
  rw [σ.normSq_eq t b] at n
  have fix u (e : q u = 1) : σ.hom u * σ.hat (1 / 2 + t * I) (ψ ∘ q) = σ.hat (1 / 2 + t * I) (ψ ∘ q) := by
    simpa [← q.pos_hom u, e, show leftShift₂ u (ψ ∘ q) = ψ ∘ q by ext; simp [leftShift₂, e]] using (σ.hat_leftShift₂ (1 / 2 + t * I) b u).symm
  generalize σ.hat _ _ = H at n fix
  obtain ⟨π, e⟩ := q.exists_factor ⟨σ.hom.codRestrict _ σ.mem_unitary, σ.continuous.subtype_mk _⟩ fun u e => Subtype.ext <| by
    have : σ.hom u * σ.average σ (H * Hᴴ) = σ.average σ (H * Hᴴ) := by
      have := σ.continuous
      rw [URep.average, mul_matrixIntegral (integrable_entries (by fun_prop))]; congr 1; ext1 g
      conv_rhs => rw [← mul_assoc]; enter [1, 1, 2]; rw [← fix (g⁻¹ * u * g) (by simp [e])]
      simp [← mul_assoc]
    rw [h.average, Matrix.mul_smul, mul_one, Matrix.trace_mul_comm, trace_star_mul] at this
    exact smul_right_injective _ (div_ne_zero (mod_cast n) (mod_cast h.dim_pos.ne')) this
  replace e z : (π (q z)).1 = σ.hom z := congrArg Subtype.val (e z)
  obtain ⟨χ', m, τ, k⟩ := exists_twist ((Submonoid.subtype _).comp π.1) (continuous_subtype_val.comp π.2) (fun z => congrArg Subtype.val (map_inv π z))
    h.1.some fun M k => h.2 M fun z => e z ▸ k (q z)
  refine ⟨χ', m, -τ, fun z => ?_⟩
  rw [show σ.char z = _ from (congrArg Matrix.trace (e z).symm).trans (k (q z)), mul_assoc, ← Complex.exp_add]; simp

theorem normSq_pull (h : χ' ∈ Irr Z') (o : IsOpenProfile ψ) (e : ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I)) (t) :
    normSq χ (t + τ) (ψ ∘ q) = normSq χ' t ψ := by
  have m := o.isBdd.measurable; have := Irr.continuous h; have := (o.isBdd.transpose.conv o.isBdd).measurable
  have c z : conv (transpose (ψ ∘ q)) (ψ ∘ q) z = conv (transpose ψ) ψ (q z) := by
    simpa [conv, transpose, Rules.mass] using q.mass_comp ((o.isBdd.transpose.measurable.comp (measurable_inv.const_mul (q z))).mul m)
  rw [normSq, normSq, trace, trace, ← q.measurePreserving.map_eq, integral_map q.measurePreserving.aemeasurable (by fun_prop)]
  congr 2; ext z; rw [c, e, q.pos_hom, mul_comm (χ z), ← mul_assoc, mul_assoc _ (exp _) (exp _), ← Complex.exp_add]; push_cast; ring_nf

theorem zeros_shift {a a' : ℝ → ℂ} {d d'} {r r' : ℕ} {n n'} (h : Obeys a d r n) (k : Obeys a' d' r' n')
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, a' (Real.log (p ^ j : ℕ)) = a (Real.log (p ^ j : ℕ)) * exp (τ * Real.log (p ^ j : ℕ) * I)) (t) :
    n' t = n (t - τ) := by
  have x := completes_product h.formula; have y := completes_product k.formula
  obtain ⟨B, A, E⟩ := x.eq; obtain ⟨B', A', E'⟩ := y.eq
  let b (ξ : ℝ) := a ξ * exp (τ * ξ * I)
  have hb ξ : ‖b ξ‖ ≤ d := by simpa [b, Complex.norm_exp] using h.bound ξ
  have mb : Measurable b := by have := h.measurable; fun_prop
  have move s : LSeries (logCoeff b) s = LSeries (logCoeff a) (s - τ * I) := tsum_congr fun m => by
    unfold LSeries.term; split_ifs with z; · rfl
    simp only [logCoeff, b, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 z), ← Complex.natCast_log, mul_sub, Complex.exp_sub]; field_simp
  let G s := LSeries (logCoeff (a' - b)) s + arch k0 (a' - b) s + arch k0 b s - arch k0 a (s - τ * I) + B' * s + A' - B * (s - τ * I) - A
  have bd ξ : ‖(a' - b) ξ‖ ≤ d' + d := norm_sub_le_of_le (k.bound ξ) (hb ξ)
  have D : DifferentiableOn ℂ G {s | 0 < s.re} := fun s (p : 0 < s.re) => DifferentiableAt.differentiableWithinAt <| by
    have := (LSeries_hasDerivAt (abscissa_small bd (by simpa only [Pi.sub_apply, sub_eq_zero]) p)).differentiableAt
    have := (hasDerivAt_archimedean_k0 (k.measurable.sub mb) bd p).differentiableAt; have := (hasDerivAt_archimedean_k0 mb hb p).differentiableAt
    have := ((hasDerivAt_archimedean_k0 (s := s - τ * I) h.measurable h.bound (by simpa)).comp_sub_const s _).differentiableAt
    fun_prop
  have x₁ := x.entire.fun_comp (differentiable_id.sub_const (τ * I)); have y₁ := y.entire
  have eq : EqOn (fun s => product (n' ·) (up s) * ((s - τ * I) * (s - τ * I - 1)) ^ r)
      (fun s => product (n ·) (up (s - τ * I)) * ((s * (s - 1)) ^ r' * exp (G s))) {s | 0 < s.re} :=
    ((y₁.differentiableOn.mul (by fun_prop)).analyticOnNhd (isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
      ((x₁.differentiableOn.mul (by fun_prop)).analyticOnNhd (isOpen_re 0)) (convex_halfSpace_re_gt 0).isPreconnected (by simp)
      (((isOpen_re 1).eventually_mem (by simp)).mono fun s (l : 1 < s.re) => by
        have := logLocalFactorProduct_sub k.measurable mb k.bound hb l
        dsimp only [Pi.mul_apply, id]
        rw [E' s l, E _ (by simpa), show logLocalFactorProduct a' s + B' * s + A' = G s + (logLocalFactorProduct a (s - τ * I) + B * (s - τ * I) + A) by
          simp only [logLocalFactorProduct, move, G] at this ⊢; linear_combination -this, Complex.exp_add]; ring)
  have ne (t : ℝ) : (1 / 2 + t * I) * (1 / 2 + t * I - 1) ≠ 0 := by apply mul_ne_zero <;> norm_num [Complex.ext_iff]
  obtain ⟨g, an, nz, near⟩ := (h.sparse.analyticAt_product (n := (n ·)) (.inr (by simp))).analyticOrderAt_eq_natCast.1 (h.sparse.order_product (t - τ))
  push_cast at an nz near
  have := (D.analyticOnNhd (isOpen_re 0) (1 / 2 + t * I) (by simp)).fun_comp (f := fun u : ℂ => 1 / 2 + u * I) (x := t) (by fun_prop)
  have := an.fun_comp (f := fun u : ℂ => u - τ) (x := t) (by fun_prop)
  have ne' : ((1 / 2 + t * I - τ * I) * (1 / 2 + t * I - τ * I - 1)) ^ r ≠ 0 := pow_ne_zero _ (by convert ne (t - τ) using 1; push_cast; ring)
  clear_value G
  refine Nat.cast_injective ((k.sparse.order_product t).symm.trans ((k.sparse.analyticAt_product (n := (n' ·)) (.inr (by simp))).analyticOrderAt_eq_natCast.2
    ⟨fun u => let s := 1 / 2 + u * I; g (u - τ) * ((s * (s - 1)) ^ r' * exp (G s)) / ((s - τ * I) * (s - τ * I - 1)) ^ r,
      .fun_div (this.fun_mul (.fun_mul (by fun_prop) (.cexp ‹_›))) (by fun_prop) ne', div_ne_zero (mul_ne_zero nz (mul_ne_zero (pow_ne_zero _ (ne t)) (by simp))) ne', ?_⟩))
  filter_upwards [((continuous_sub_right (τ : ℂ)).tendsto t).eventually near,
    ContinuousAt.eventually_ne (g := fun u : ℂ => ((1 / 2 + u * I - τ * I) * (1 / 2 + u * I - τ * I - 1)) ^ r) (x := t) (by fun_prop) ne',
    ContinuousAt.eventually_lt (f := fun _ => 0) (g := fun u : ℂ => (1 / 2 + u * I).re) (x₀ := t) (by fun_prop) (by fun_prop) (by simp)] with u a b c
  rw [smul_eq_mul, ← mul_div_assoc, eq_div_iff b, ← mul_assoc, ← sub_sub_sub_cancel_right u t τ, ← smul_eq_mul _ (g _), ← a]
  convert eq c using 3 <;> unfold up <;> ring_nf <;> simp [sub_eq_add_neg]

variable [Riemann] {𝓔 : Energy Z} {𝓔' : Energy Z'} {κ κ'} {S : Spectrum Z} {S' : Spectrum Z'} (c : 𝓔.Crosses κ) (c' : 𝓔'.Crosses κ') (g : S.Gives 𝓔)
  (g' : S'.Gives 𝓔') (i : S.Integral) (i' : S'.Integral)
  (same : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∃ g, (∀ᵐ z ∂slice κ p j, IsConj g (q z)) ∧ ∀ᵐ z ∂slice κ' p j, IsConj g z)
include c c' g g' i i' same

theorem multiplicity_pull (h : χ ∈ Irr Z) (h' : χ' ∈ Irr Z') (e : ∀ z, χ' (q z) = χ z * exp (τ * Z.pos z * I)) (t) : S.m χ (t + τ) = S'.m χ' t := by
  obtain ⟨σ, -, rfl⟩ := id h; obtain ⟨σ', -, rfl⟩ := id h'
  obtain ⟨a, n, o, z, terms⟩ := exists_terms c g i σ (ι := Unit) (fun _ => h) (by simp)
  obtain ⟨a', n', o', z', terms'⟩ := exists_terms c' g' i' σ' (ι := Unit) (fun _ => h') (by simp)
  rw [URep.integral_char] at o o'
  suffices _ by simpa [z, z', add_comm] using congrArg (Nat.cast (R := ℝ)) (zeros_shift (τ := τ) o o' this (-t)).symm
  filter_upwards [same] with p same hp j pos
  obtain ⟨u, x, y⟩ := same hp j pos
  have cls {z} (k : IsConj u z) : σ'.char z = σ'.char u := by obtain ⟨v, rfl⟩ := isConj_iff.1 k; rw [σ'.char_comm, inv_mul_cancel_left]
  have l := integral_congr_ae (f := fun z => σ.char z * exp (τ * Real.log (p ^ j : ℕ) * I)) (g := fun _ => σ'.char u) <|
    (x.and (ae_restrict_mem (Z.measurable_pos (.singleton _)))).mono fun z k => by
      dsimp only; rw [← cls k.1, e, show Z.pos z = _ from k.2, Nat.cast_pow, Real.log_pow]
  have r := integral_congr_ae (y.mono fun _ => cls)
  rw [integral_mul_const, terms p hp j pos, integral_const, Measure.real, slice_univ (IsFull.out c g) hp pos, mul_assoc] at l
  rw [terms' p hp j pos, integral_const, Measure.real, slice_univ (IsFull.out c' g') hp pos, ← l, vonMangoldt_pow hp pos] at r
  exact mul_left_cancel₀ (mod_cast hp.log_pos.ne') r

theorem energy_pull (o : IsOpenProfile ψ) : (𝓔.Fin (ψ ∘ q) ↔ 𝓔'.Fin ψ) ∧ (𝓔'.Fin ψ → 𝓔.E (ψ ∘ q) = 𝓔'.E ψ) := by
  choose! f m τ e using fun χ' => exists_pull (χ' := χ') q
  have key {x} : HasSum (fun π : _ × ℝ => S.m π.1 π.2 * normSq π.1 π.2 (ψ ∘ q)) x ↔ HasSum (fun π : _ × ℝ => S'.m π.1 π.2 * normSq π.1 π.2 ψ) x := by
    have eq {χ'} (h : χ' ∈ Irr Z') t := congr($(multiplicity_pull q c c' g g' i i' same (m _ h) h (e _ h) t) * $(normSq_pull q h o (e _ h) t))
    refine hasSum_iff_hasSum_of_ne_zero_bij (fun π => (f π.1.1, π.1.2 + τ π.1.1)) ?_ ?_ fun π => eq (S'.irr (left_ne_zero_of_mul π.2)) _
    · rintro ⟨⟨χ₁, t₁⟩, h₁⟩ ⟨⟨χ₂, t₂⟩, h₂⟩ k
      replace h₁ := S'.irr (left_ne_zero_of_mul h₁); replace h₂ := S'.irr (left_ne_zero_of_mul h₂)
      obtain ⟨k, l⟩ := Prod.mk_inj.1 k
      dsimp only at h₁ h₂ k l
      obtain rfl : χ₁ = χ₂ := funext fun z => by
        obtain ⟨u, x⟩ := q.surjective (Z'.phase z)
        rw [← Z'.real_mul_phase z, Irr.real_mul h₁, Irr.real_mul h₂, ← x, e _ h₁, e _ h₂, ← q.pos_hom, x]; simpa using congrFun k u
      simpa using l
    rintro ⟨χ, t⟩ n
    have h : χ ∈ Irr Z := S.irr (left_ne_zero_of_mul n)
    obtain ⟨χ', h', s, k⟩ := exists_push q h o (right_ne_zero_of_mul n)
    replace k z := (k z).symm.trans (e _ h' z)
    obtain rfl : χ = f χ' := funext fun z => by
      rw [← Z.real_mul_phase z, Irr.real_mul h, Irr.real_mul (m _ h')]; simpa using k (Z.phase z)
    obtain rfl : s = τ χ' := by
      obtain ⟨σ, (irr : σ.Irreducible), x⟩ := m _ h'
      have d (s : ℝ) := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (s : ℂ)).mul_const I).cexp
      simpa using (d s).unique ((d (τ χ')).congr_of_eventuallyEq (.of_forall fun t => by simpa [← x, irr.dim_pos.ne'] using k (Z.real t)))
    exact ⟨⟨(χ', t - τ χ'), (eq h' _).symm.trans_ne (by rwa [sub_add_cancel])⟩, by simp⟩
  have fin (h : 𝓔'.Fin ψ) := g.fin (let ⟨a, b, c, d⟩ := q.isOpenProfile ⟨o.1, o.2, o.3, o.4⟩; ⟨a, b, c, d⟩) (key.2 (g'.hasSum h)).summable
  exact ⟨⟨fun h => g'.fin o (key.1 (g.hasSum h)).summable, fin⟩, fun h => by simpa using (key.1 (g.hasSum (fin h))).unique (g'.hasSum h)⟩

end GaussianFoundations.Motives.Conductors
