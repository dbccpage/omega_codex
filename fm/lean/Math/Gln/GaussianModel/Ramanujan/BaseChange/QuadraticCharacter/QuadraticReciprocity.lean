import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.GaussIntegral
import Gln.GaussianModel.Ramanujan.BaseChange.QuadraticCharacter.PoissonWeilFormula
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Quadratic
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology mixedEmbedding
open scoped Classical SchwartzMap
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {E : Type} [Field E] [NumberField E] {u v : Place E} {C t : Adele E}

theorem localAddChar_eq_one_of_norm_le_one (x : Loc v) (l : ‖x‖ ≤ 1) : localAdditiveCharacter₂ 1 v x = 1 := localAdditiveCharacter₂_eq_one.2 (by rw [map_one, one_mul]; exact psi_adeleAt l)

theorem chirp_step (z : ev v t = 0) (g s) : chirp C (basic₂ g) (adeleAt v s + t) = gauss (localAdditiveCharacter₂ 1 v) (ev v C) s * chirp C (basic₂ g) t := by
  let off (y : Fin 2 → Adele E) (i) := y i - adeleAt v (ev v (y i))
  obtain ⟨a, h⟩ := exists_factor (v := v) (G := fun y => basic₂ g (off y) * psi (t * form C (off y))) fun x y => by simp [off]
  suffices ∀ s, chirp C (basic₂ g) (adeleAt v s + t) = gauss (localAdditiveCharacter₂ 1 v) (ev v C) s * a by
    have zero := this 0
    rw [map_zero, zero_add, show gauss (localAdditiveCharacter₂ 1 v) (ev v C) 0 = 1 by simpa [gauss] using volume_square (v := v) one_ne_zero, one_mul] at zero
    rw [this, zero]
  intro s
  rw [gauss, ← integral_indicator Metric.isClosed_closedBall.measurableSet, ← h, chirp]
  congr 1 with y
  have e : (adeleAt v s + t) * form C y = adeleAt v (s * form (ev v C) fun i => ev v (y i)) + t * form C (off y) :=
    Adele.ext (by simp [map_form, off]) fun p => by rcases eq_or_ne p v with rfl | ne <;> simp [map_form, off, z, *]
  have i (i) : y i ∈ GaussianFoundations.Ideles.integral E ↔ ‖ev v (y i)‖ ≤ 1 ∧ off y i ∈ GaussianFoundations.Ideles.integral E :=
    ⟨fun m => ⟨m v, fun p => by rcases eq_or_ne p v with rfl | ne; exacts [by simp [off], by simpa [off, ne] using m p]⟩,
      fun m p => by rcases eq_or_ne p v with rfl | ne; exacts [m.1, by simpa [off, ne] using m.2 p]⟩
  have k (i) : arch (off y i) = arch (y i) := by simp [off]
  simp only [e, coe_psi_add, Set.indicator, basic₂, i, k, forall_and, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonempty, ite_and, waveAt_apply, adeleClassCharacter_apply, map_one, one_mul]
  split_ifs <;> ring

theorem chirp_prod (int : C ∈ GaussianFoundations.Ideles.integral E) {T : Finset (Place E)} (h : ∀ p ∉ T, ‖ev p t‖ ≤ 1) (g) :
    chirp C (basic₂ g) t = (∏ p ∈ T, gauss (localAdditiveCharacter₂ 1 p) (ev p C) (ev p t)) * chirp C (basic₂ g) (withArch (arch t) 0) := by
  induction T using Finset.induction_on generalizing t with
  | empty =>
    rw [Finset.prod_empty, one_mul, chirp, chirp]
    congr 1 with y
    rw [basic₂]; split_ifs with m
    · have : form C y ∈ GaussianFoundations.Ideles.integral E := sub_mem (add_mem (pow_mem (m 0) 2) (mul_mem (m 0) (m 1))) (mul_mem int (pow_mem (m 1) 2))
      rw [psi_integral (mul_mem (fun p => h p (by simp)) this), psi_integral (mul_mem (withArch_mem_integral.2 (zero_mem _)) this)]
      simp
    · simp
  | insert v T no ih =>
    rw [Finset.prod_insert no, mul_assoc]
    conv_lhs => rw [← add_sub_cancel (adeleAt v (ev v t)) t]
    rw [chirp_step (by simp), ih fun p m => by rcases eq_or_ne p v with rfl | ne; exacts [by simp, by simpa [ne] using h p (by simp [ne, m])]]
    congr 2
    · exact Finset.prod_congr rfl fun p m => by simp [ne_of_mem_of_not_mem m no]
    · simp

set_option synthInstance.maxSize 512 in
theorem exists_chirp (int : C ∈ GaussianFoundations.Ideles.integral E) : ∃ g : 𝓢(Fin 2 → mixedSpace E, ℂ), chirp C (basic₂ g) 1 ≠ 0 := by
  obtain ⟨f, sub, k, smooth, range, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) (x := (0 : Fin 2 → mixedSpace E))
    (s := {y | 0 < (Real.fourierChar (tr (form (arch C) y)) : ℂ).re}) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp [form]))
  let g := (k.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp smooth)
  have r : Rapid fun z => basic₂ g z * psi (1 * form C z) := (bruhat_basic₂ g).1.of_le ((bruhat_basic₂ g).1.1.mul (by fun_prop)) zero_le_one (by simp)
  have val (y) : g y = f y := rfl
  refine ⟨g, fun e => (integral_pos_of_integrable_nonneg_nonzero (x := 0) (Complex.continuous_re.comp r.1) r.integrable.re (fun z => ?_) ?_).ne'
    ((integral_re r.integrable).trans (congrArg Complex.re e))⟩
  · simp only [Function.comp, basic₂]; split_ifs with m
    · rw [one_mul, psi_integral (z := form C z) (sub_mem (add_mem (pow_mem (m 0) 2) (mul_mem (m 0) (m 1))) (mul_mem int (pow_mem (m 1) 2))), val,
        Complex.re_ofReal_mul, map_form]
      by_cases e : f (fun i => arch (z i)) = 0
      exacts [by simp [e], mul_nonneg (range ⟨_, rfl⟩).1 (sub (subset_tsupport _ e)).le]
    · simp
  · simp [basic₂, form, val, ← Pi.zero_def, one]

theorem gauss_flip {c s x : Loc v} (l : ‖c‖ ≤ 1) (u : ‖1 + 4 * c‖ = 1) (e : ‖s * ev v (different E).1 ^ 2‖ = 1) (ne : x ≠ 0) :
    gauss (localAdditiveCharacter₂ 1 v) c (x⁻¹ * s) = sign c x * ‖x‖ * gauss (localAdditiveCharacter₂ 1 v) c x * gauss (localAdditiveCharacter₂ 1 v) c s := by
  have nz := norm_pos_iff.1 (norm_ev_pos v (different E))
  have dual : SelfDual ((localAdditiveCharacter₂ 1 v).mulShift (ev v (different E).1)⁻¹) := fun y => by
    simp only [AddChar.mulShift_apply, localAdditiveCharacter₂_eq_one, map_one, one_mul, mul_left_comm _⁻¹]
    exact psi_local_iff.trans (by rw [mul_inv_cancel_left₀ nz])
  generalize ev v (different E).1 = δ at *
  have shift (y) : gauss ((localAdditiveCharacter₂ 1 v).mulShift δ⁻¹) c (δ * y) = gauss (localAdditiveCharacter₂ 1 v) c y := by simp [gauss, mul_assoc, nz]
  have key {x} (ne : x ≠ 0) := gauss_dual dual l u (y := δ * (x⁻¹ * s)) (t := δ * x) (by rw [← e]; congr 1; field_simp)
  simp only [shift] at key
  have one := key one_ne_zero
  rw [inv_one, one_mul, mul_one, gauss_small localAddChar_eq_one_of_norm_le_one l norm_one.le] at one
  rw [key ne, one, sign_mul nz ne, norm_mul]; push_cast; ring

theorem reciprocity {c : E} (ne : 1 + 4 * c ≠ 0) (int : ∀ p : Place E, ‖algebraMap E (Loc p) c‖ ≤ 1) (unit : ∀ p, p ≠ u → ‖1 + 4 * algebraMap E (Loc p) c‖ = 1)
    (real : ∃ r, r * r = mixedEmbedding E c + r) : ∀ᶠ z in 𝓝 (1 : Loc u), ∀ x : Eˣ, algebraMap E _ x = z →
      ∏ᶠ p : Place E, sign (algebraMap E (Loc p) c) (algebraMap E _ x) = 1 := by
  let d := Units.mk0 _ ne
  obtain ⟨s, hs⟩ : ∃ s : Adele E, s = (GaussianFoundations.Ideles.diag d)⁻¹.1 * (different E ^ 2)⁻¹.1 := ⟨_, rfl⟩
  filter_upwards [Metric.ball_mem_nhds 1 one_pos, ((continuousAt_inv₀ one_ne_zero).mul_const (ev u s)).eventually (Metric.closedBall_mem_nhds _ one_pos)]
  rintro _ near close x rfl
  rw [mem_ball_iff_norm] at near
  rw [inv_one, one_mul, dist_eq_norm] at close
  obtain ⟨g, nz⟩ := exists_chirp (C := algebraMap E _ c) int
  let ν := archIdele (x.map (mixedEmbedding E).toMonoidHom)
  obtain ⟨y, hy⟩ : ∃ y, form (algebraMap E _ c) y = ν.1 := by
    obtain ⟨r, e⟩ := real
    obtain ⟨b, k⟩ : ∃ b, (2 * r - 1) * b = mixedEmbedding E x - 1 := by
      have := congrArg (mixedEmbedding E) (mul_inv_cancel₀ ne)
      simp only [map_mul, map_add, map_one, map_ofNat] at this
      exact ⟨(2 * r - 1) * mixedEmbedding E (1 + 4 * c)⁻¹ * (mixedEmbedding E x - 1), by
        linear_combination (mixedEmbedding E x - 1) * (this + 4 * mixedEmbedding E (1 + 4 * c)⁻¹ * e)⟩
    refine ⟨![withArch (mixedEmbedding E x - r * b) 1, withArch b 0], Adele.ext ?_ (by simp [form, ν])⟩
    simp [form, ν]; linear_combination b ^ 2 * e - mixedEmbedding E x * k
  obtain ⟨t, eq, inf, fin⟩ : ∃ t : Idele E, t * ν = GaussianFoundations.Ideles.diag x ∧ arch t.1 = 1 ∧ ∀ p, ev p t.1 = algebraMap E _ x :=
    ⟨_ * ν⁻¹, inv_mul_cancel_right .., by simp [ν, ← map_inv, ← map_mul (mixedEmbedding E)], by simp [ν]⟩
  have a := chirp_symplectic (d := d) rfl x (bruhat_basic₂ g) hy eq
  have b := chirp_rational (d := d) rfl 1 (bruhat_basic₂ g)
  obtain ⟨g', e⟩ : ∃ g', symplectic (basic₂ g) = fun y => basic₂ g' ((different E).1 • y) := ⟨_, funext (symplectic_basic₂ g)⟩
  rw [e, chirp_smul] at a b
  rw [mul_inv, Units.val_mul, mul_assoc, ← hs] at a
  rw [one_mul, map_inv, ← hs, map_one, Units.val_one] at b
  obtain ⟨T, out⟩ : ∃ T : Finset (Place E), ∀ p ∉ T, ‖algebraMap E (Loc p) x‖ = 1 ∧ ‖ev p s‖ ≤ 1 :=
    ⟨(eventually_cofinite.1 ((eventually_norm_eq_one x.ne_zero).and (eventually_norm_le s))).toFinset, fun p m => not_not.1 fun h => m ((Set.Finite.mem_toFinset _).2 h)⟩
  have inf' : arch t⁻¹.1 = 1 := by simpa only [map_mul, inf, one_mul, map_one] using congrArg arch t.mul_inv
  have flip (p) : gauss (localAdditiveCharacter₂ 1 p) (algebraMap E _ c) ((algebraMap E (Loc p) x)⁻¹ * ev p s) = sign (algebraMap E (Loc p) c) (algebraMap E _ x) *
      ‖algebraMap E (Loc p) x‖ * gauss (localAdditiveCharacter₂ 1 p) (algebraMap E _ c) (algebraMap E _ x) * gauss (localAdditiveCharacter₂ 1 p) (algebraMap E _ c) (ev p s) := by
    rcases eq_or_ne p u with rfl | h
    · have one : ‖algebraMap E (Loc p) x‖ = 1 := (norm_eq_of_near (near.trans_eq norm_one.symm)).trans norm_one
      rw [gauss_congr localAddChar_eq_one_of_norm_le_one (int p) close, sign_unit one, one, gauss_small localAddChar_eq_one_of_norm_le_one (int p) one.le]; simp
    refine gauss_flip (int p) (unit p h) ?_ (by simp)
    rw [← map_pow, ← map_mul, hs, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_right, ev_inv, norm_inv, inv_eq_one, ← unit p h]
    simp [d, map_ofNat]
  have modulus : inorm t = ∏ p ∈ T, ‖algebraMap E (Loc p) x‖ := by
    simp only [inorm_eq, inf, fin, map_one, one_mul]
    exact finprod_eq_prod_of_mulSupport_subset _ fun p h => by_contra fun m => h (out p m).1
  rw [chirp_prod (C := algebraMap E _ c) int (T := T) fun p m => by rw [map_mul, ev_inv, fin, norm_mul, norm_inv, (out p m).1]; simpa using (out p m).2,
    chirp_prod (C := algebraMap E _ c) (t := t.1) int (T := T) fun p m => fin p ▸ (out p m).1.le] at a
  rw [chirp_prod (C := algebraMap E _ c) (t := 1) int (T := ∅) (by simp), Finset.prod_empty, one_mul, map_one] at b nz
  rw [chirp_prod (C := algebraMap E _ c) int (T := T) fun p m => (out p m).2] at b
  simp only [map_mul (ev _), map_mul arch, ev_inv, fin, inf, inf', one_mul, ev_algebraMap, flip, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← modulus] at a b
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun p h => by_contra fun m => h (sign_unit (out p m).1)]
  have nz' : ∏ p ∈ T, gauss (localAdditiveCharacter₂ 1 p) (algebraMap E _ c) (algebraMap E _ x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => by
    rcases eq_or_ne p u with rfl | h
    · simp [gauss_small localAddChar_eq_one_of_norm_le_one (int p) ((norm_eq_of_near (near.trans_eq norm_one.symm)).trans norm_one).le]
    obtain ⟨a, ne, dual⟩ := exists_selfDual p
    convert gauss_ne_zero dual (int p) (unit p h) (t := (algebraMap E _ a)⁻¹ * algebraMap E _ x) using 1
    simp only [gauss, waveAt_apply, adeleClassCharacter_apply]
    congr! 4 with z
    exact Adele.ext (by simp) fun q => by rcases eq_or_ne q p with rfl | k <;> simp [*, mul_assoc]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (inorm_pos t).ne') nz') nz) ?_
  linear_combination a - (∏ p ∈ T, sign (algebraMap E (Loc p) c) (algebraMap E _ x)) * inorm t * (∏ p ∈ T, gauss (localAdditiveCharacter₂ 1 p) (algebraMap E _ c) (algebraMap E _ x)) * b

end RamanujanBound.Change.Quadratic
