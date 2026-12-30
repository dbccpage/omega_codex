import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.TwistFamilies
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Galois.Twists.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms

open NumberField MeasureTheory Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

section

variable {F : Type} [Field F] [NumberField F] {Y : System F} {R p : ℕ} {s : ℂ}

private noncomputable def inverseFactor (Y : System F) (s : ℂ) (v : Place F) : ℂ := ((Y v).map fun z => 1 - z * (RamanujanSelberg.q v : ℂ) ^ (-s)).prod

private theorem one_lt_norm (v : Place F) : 1 < RamanujanSelberg.q v := Nat.one_lt_cast.2
  (pow_residueDegree v ▸ Nat.one_lt_pow (residueDegree_pos v).ne' v.residueChar_prime.one_lt)

private theorem differentiable_inverseFactor (Y : System F) (v : Place F) : Differentiable ℂ (inverseFactor Y · v) := by
  have d : Differentiable ℂ fun s : ℂ => (RamanujanSelberg.q v : ℂ) ^ (-s) :=
    differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.2 (one_pos.trans (one_lt_norm v)).ne'))
  unfold inverseFactor
  induction Y v using Multiset.induction with
  | empty => simp
  | cons z Z ih => simpa using ((d.const_mul z).const_sub 1).fun_mul ih

private theorem norm_root_le (h : IsBounded R Y) {v : Place F} {z : ℂ} (hz : z ∈ Y v) : ‖z * (RamanujanSelberg.q v : ℂ) ^ (-s)‖ ≤ RamanujanSelberg.q v ^ (-s.re) := by
  grw [norm_mul, h.2 v z hz, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (one_pos.trans (one_lt_norm v)), Complex.neg_re]

private theorem norm_inverseFactor_le (h : IsBounded R Y) (v : Place F) {A : ℝ} (hs : -s.re ≤ A) : ‖inverseFactor Y s v‖ ≤ (1 + RamanujanSelberg.q v ^ A) ^ R := by
  have q := (one_lt_norm v).le
  refine (map_multiset_prod (normHom (α := ℂ)) _).trans_le (le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (h.1 v)))
  rw [Multiset.map_map, ← Multiset.prod_replicate, ← Multiset.map_const']
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by simp) fun z hz =>
    norm_sub_le_of_le norm_one.le ((norm_root_le h hz).trans (Real.rpow_le_rpow_of_exponent_le q hs))

private theorem hasProd_without (h : IsBounded R Y) (hs : 1 < s.re) (p : ℕ) :
    HasProd (fun v => if v.residueChar = p then 1 else (inverseFactor Y s v)⁻¹)
      (eulerProduct (fieldSums Y) s * ∏ v ∈ primesAbove F {p}, inverseFactor Y s v) := by
  refine ((hasProd_fieldSums h.1 h.2 hs).mul (hasProd_subtype_iff_mulIndicator.1 ((primesAbove F {p}).hasProd (inverseFactor Y s)))).congr_fun fun v => ?_
  have ne : inverseFactor Y s v ≠ 0 := Multiset.prod_ne_zero fun mem => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 mem
    have := (norm_root_le (s := s) h hz).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_norm v) (by linarith))
    simp [← sub_eq_zero.1 e] at this
  rw [Multiset.prod_map_inv]
  change _ = (inverseFactor Y s v)⁻¹ * _
  by_cases e : v.residueChar = p <;> simp [e, ne, mem_primesAbove_singleton]

end

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
  [Algebra E Ω] {σ : PadicAlgCl ℓ ≃+* ℂ} {w n M p r : ℕ} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {α : ℕ → Multiset ℂ} {a : Place E → Fin n → ℂ}

theorem IsRational.twistBound [Borrowed] (h : IsRational σ.toRingHom w τ α) (card : ∀ p, (α p).card = n) (unit : IsUnitary a)
    (base : baseChange E α = ofFn a) (irr : IsIrreducibleTrace (inclusion Ω E).range (res (inclusion Ω E).range τ)) (bad : AreBadPrimes E M p)
    (regular : ∀ q, q.Prime → ¬q ∣ M → IsRegular (sums α) q) (hr : n < r) : TwistBound a M p r (4 * n * Module.finrank ℚ E) := by
  intro τ₀ c₀ t₀ h₀
  have r0 : 0 < r := by omega
  obtain ⟨θ, C, standard⟩ := exists_standard_phase bad r0 h₀
  obtain ⟨θ₁, pairs⟩ := exists_pair_phase bad r0 h₀
  have dvd (v : Place E) : v.residueChar ∣ p ↔ v.residueChar = p := Nat.prime_dvd_prime_iff_eq v.residueChar_prime bad.prime
  have facts {c τ t} (ht : IsTwist M p c τ₀ τ t) : ∃ (Z : System E) (κ : ℝ), IsBounded (2 * r + 1) Z ∧ away p Z = away (M * p) (ofFn t) ∧
      (∀ v, v.residueChar ∣ M → Z v = 0) ∧ κ ≤ Module.finrank ℚ E * c * Real.log p + C ∧ EulerPhase (fieldSums Z) (fun y => θ y - κ / 2) ∧
      IsGaloisSystem Ω σ.toRingHom Z ∧ (∀ᶠ v in cofinite, (Z v).card ≠ n) ∧ HasOrder (product Z (conjugate Z)) 1 := by
    have galois := isGaloisSystem_of_isTwist (Ω := Ω) σ bad r0 ht
    obtain ⟨Z, κ, bounded, eq, le, phase⟩ := standard c τ t ht galois.obeysRiemann
    obtain ⟨w, T, hT⟩ := galois
    have ae : ofFn t =ᶠ[cofinite] Z := (away_eventuallyEq bad.pos.ne' _).symm.trans
      ((tendsto_residueChar.eventually (eventually_cofinite_ne p)).mono fun v e => (eq v e).symm)
    have one : ∀ᶠ v in cofinite, ∀ i, ‖t v i‖ = 1 := hT.eventually_unitary.mono fun v k i => k.2 _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    refine ⟨Z, κ, bounded, funext fun v => ?_, fun v e => (eq v fun k => bad.not_dvd (k ▸ e)).trans (if_pos e), le, phase, ⟨w, T, hT.congr ae⟩,
      ae.mono fun v e => by simp [← e, ofFn]; omega, ?_⟩
    · simp only [away, v.residueChar_prime.dvd_mul, dvd]
      by_cases e : v.residueChar = p <;> simp [e, eq, away]
    refine ((hasDirichletMean_iff_hasOrder (C := (∑ _ : Fin (2 * r + 1), 1) ^ 2) (one.mono fun v k => ?_) (sum_product_conjugate (ofFn t))).1
      ((isCuspidal_of_isTwist bad ht).hasDirichletMean (by simp) one)).congr (ae.mono fun v e => by simp only [product, conjugate, e])
    rw [abs_sq]; gcongr; exact norm_sum_le_of_le _ fun i _ => (k i).le
  have ha : IsBounded n (baseChange E α) := base ▸ isBounded_ofFn fun v i => (unit v i).le
  have sumsLE {Z : System E} (k : IsBounded (2 * r + 1) Z) := fieldSums_product_baseChange α Z ▸ (ha.product k).sumsLE
  obtain ⟨Z₀, κ₀, bounded₀, eq₀, zero₀, -, phase₀, galois₀, rank₀, order₀⟩ := facts h₀
  have complete := (h.isCompletion_mul irr card galois₀ bounded₀ rank₀ order₀).1
  obtain ⟨Γ, diff, two, all⟩ := exists_bound complete.measurable (complete.bounded (sumsLE bounded₀)).choose_spec
    (Module.finrank ℚ E * (n * (2 * r + 1) : ℕ))
  obtain ⟨K, hK⟩ := exists_euler_bound (Module.finrank ℚ E * (2 * r + 1 : ℕ))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * n * (conductor (fieldSums Z₀) + 4 * K - κ₀ + C) +
    Module.finrank ℚ E * (2 * r + 1 : ℕ) * |2 * conductor (sums α) - 3 * n * conductor 1| := ⟨_, rfl⟩
  refine ⟨Γ, diff, by simp [two], fun A hA => ?_⟩
  obtain ⟨B, growth, entire⟩ := all A (by norm_cast; omega)
  have B0 : 0 ≤ B := zero_le_one.trans (by simpa [two] using growth 2 le_rfl (by simpa))
  refine ⟨max B (B * Real.exp (2 * A * L) * ∏ v ∈ primesAbove E {p}, (1 + RamanujanSelberg.q v ^ (A : ℝ)) ^ (n * (2 * r + 1))),
    fun s h1 h2 => by grw [growth s h1 h2, ← le_max_left], fun c τ t ht => ?_⟩
  obtain ⟨Z, κ, bounded, eq, zero, le, phase, galois, rank, order⟩ := facts ht
  obtain ⟨-, completion, cond⟩ := h.isCompletion_mul irr card galois bounded rank order
  obtain ⟨same, cond'⟩ := galois.hasCompletion.excess_eq galois₀.hasCompletion phase phase₀
  have member : ∀ Y, Y = Z ∨ Y = Z₀ → ∃ c τ t, IsTwist M p c τ₀ τ t ∧ IsBounded (2 * r + 1) (away (M * p) (ofFn t)) ∧ away p Y = away (M * p) (ofFn t) := by
    rintro _ (rfl | rfl)
    exacts [⟨_, _, _, ht, eq ▸ bounded.away p, eq⟩, ⟨_, _, _, h₀, eq₀ ▸ bounded₀.away p, eq₀⟩]
  obtain ⟨G, hG, val, bound⟩ := entire _ _ _ completion (sumsLE bounded) <| h.excess_mul_eq (θ := θ₁) regular bad.not_dvd bad.prime.ne_zero
    galois galois₀ (fun v e => ⟨zero v e, zero₀ v e⟩) same fun Y hY Y' hY' => by
      obtain ⟨_, _, _, k, b, e⟩ := member Y hY
      obtain ⟨_, _, _, k', b', e'⟩ := member Y' hY'
      rw [e, e']
      exact pairs _ _ _ _ _ _ k k' b b'
  refine ⟨fun s => G s * ∏ v ∈ primesAbove E {p}, inverseFactor (product (baseChange E α) Z) s v,
    hG.fun_mul (.fun_finsetProd fun v _ => differentiable_inverseFactor _ v), fun s hs => ?_, fun s hs => ?_⟩
  · dsimp only
    rw [val s (by linarith), mul_assoc, ← fieldSums_product_baseChange, ← (hasProd_without (ha.product bounded) (by linarith) p).tprod_eq]
    congr 2; ext v
    have e := congrFun eq v
    simp only [tensor, off, show Divides v (M * p) ↔ _ from natCast_mem_iff v _, away, v.residueChar_prime.dvd_mul, dvd] at e ⊢
    by_cases e₁ : v.residueChar = p
    · simp [e₁]
    by_cases e₂ : v.residueChar ∣ M
    · simp [e₂, inverseFactor, product, zero v e₂]
    simp only [e₁, e₂, or_self, if_false] at e ⊢
    simp only [inverseFactor, product, e, base, ofFn, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Fintype.prod_prod_type]
    rfl
  have small : conductor (sums α * fieldSums Z) ≤ L + 2 * n * (Module.finrank ℚ E * c * Real.log p) := by
    have d := abs_le.1 ((Complex.abs_re_le_norm _).trans (hK _ bounded.sumsLE).1)
    have d₀ := abs_le.1 ((Complex.abs_re_le_norm _).trans (hK _ bounded₀.sumsLE).1)
    grw [cond, show conductor (fieldSums Z) ≤ conductor (fieldSums Z₀) + 4 * K - κ₀ + C + Module.finrank ℚ E * c * Real.log p by linarith [d.1, d₀.2]]
    linarith
  have power : Real.exp (2 * A * conductor (sums α * fieldSums Z)) ≤ Real.exp (2 * A * L) * p ^ (4 * n * Module.finrank ℚ E * c * A) := by
    grw [small, ← Real.rpow_natCast, Real.rpow_def_of_pos (mod_cast bad.prime.pos), ← Real.exp_add]
    push_cast; exact le_of_eq (by ring_nf)
  have first := bound s hs
  grw [power] at first
  grw [norm_mul_le_of_le first ((norm_prod ..).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ =>
    norm_inverseFactor_le (ha.product bounded) v ((neg_le_abs _).trans hs))), ← le_max_right]
  linarith

end FontaineMazurTheory.Automorphy.Completion
