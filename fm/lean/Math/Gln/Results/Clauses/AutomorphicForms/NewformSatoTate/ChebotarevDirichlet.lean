import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.EquidistributedClasses

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter FontaineMazurTheory.SatoTate
open GeneralLinearForms.MainStatements₂ (Equidistributed Qbar AllFieldsComplements)
open GeneralLinearForms.MainStatements₂.Classical2 (nm)

namespace MainClauses.ArithmeticGeometry.Law.Forms

theorem exists_prime {E F : Type} [Field E] [NormedField F] [IsUltrametricDist F] (t : E →+* F) :
    (∀ a : 𝓞 E, ‖t a‖ ≤ 1) ∧ ∃ P : Ideal (𝓞 E), P.IsPrime ∧ ∀ a, a ∈ P ↔ ‖t a‖ < 1 := by
  have le (a : 𝓞 E) : ‖t a‖ ≤ 1 :=
    (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral (map_isIntegral_int t a.isIntegral_coe).tower_top
  refine ⟨le, ⟨⟨⟨{a | ‖t a‖ < 1}, fun {a b} (x : ‖t a‖ < 1) (y : ‖t b‖ < 1) => ?_⟩, by simp⟩, fun c a (x : ‖t a‖ < 1) => ?_⟩, ⟨?_, fun {a b} h => ?_⟩, fun _ => .rfl⟩
  · show ‖t (a + b)‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x y)
  · show ‖t (c * a)‖ < 1
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (le c)).trans_lt x
  · refine (Ideal.ne_top_iff_one _).2 fun (h : ‖t 1‖ < 1) => ?_
    simp at h
  · replace h : ‖t (a * b)‖ < 1 := h
    rw [map_mul, norm_mul] at h
    by_contra! no
    exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.1 no.1) (not_lt.1 no.2))

theorem chebotarev (M : AllFieldsComplements) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] : ∃ σ : RamanujanSelberg.Pl ℚ → Gal(E/ℚ), Equidistributed σ ∧
    ∀ v, ∃ P : Ideal (𝓞 E), P.IsPrime ∧ ((nm v : ℕ) : 𝓞 E) ∈ P ∧ ∀ x, σ v • x - x ^ nm v ∈ P := by
  obtain ⟨L, shape, laws⟩ := M.group
  let ε : E →+* Qbar := (IsAlgClosed.lift (R := ℚ) (S := E) (M := Qbar)).toRingHom
  obtain ⟨⟨φ, hφ⟩, h⟩ := (laws ℚ).2.1.group.joint E ε 0 Fin.elim0
  obtain ⟨compact, equi⟩ := (h φ hφ).2 fun i => i.elim0
  choose z hz using shape.group.frobenius ℚ (ε.comp (algebraMap ℚ E))
  have onto (σ : Gal(E/ℚ)) : ∃ y, (φ y).2 = σ := by
    let := ε.toAlgebra
    have : IsScalarTower ℚ E Qbar := .of_algebraMap_eq' (Subsingleton.elim _ _)
    obtain ⟨y, hy⟩ := L.onto (σ.liftNormal Qbar)
    refine ⟨⟨y, Subgroup.mem_iInf.2 fun a => ?_⟩, AlgEquiv.ext fun a => ε.injective (((hφ _).2 a).trans ?_)⟩
    · show L.gal y _ = _
      rw [eq_ratCast, map_ratCast]
    · show L.gal y _ = _
      rw [hy]
      exact σ.liftNormal_commutes Qbar a
  refine ⟨fun v => (φ (z v)).2, Indep.equidistributed_map (equi (fun v => ⟨φ (z v), z v, rfl⟩) (.of_forall fun v => ⟨_, hz v, rfl⟩))
    ⟨(MonoidHom.snd _ _).comp (Subgroup.subtype _), continuous_snd.comp continuous_subtype_val⟩ fun σ => ?_, fun v => ?_⟩
  · obtain ⟨y, rfl⟩ := onto σ
    exact ⟨⟨_, y, rfl⟩, rfl⟩
  obtain ⟨p, hp, x, g, place, deg, e⟩ := hz v
  let t : E →+* PadicAlgCl p := (L.padic p).comp ((L.gal x : Qbar →+* Qbar).comp ε)
  have act (a : E) : t ((φ (z v)).2 a) = g.1.val.1 (t a) := by
    show L.padic p (L.gal x (ε _)) = g.1.val.1 (L.padic p (L.gal x (ε a)))
    rw [(hφ _).2, ← L.gal_fin, ← e, map_mul, map_mul, map_inv]
    simp
  obtain ⟨le, P, prime, mem⟩ := exists_prime t
  obtain ⟨a, b, k, w⟩ := g.1.2
  have d : p ^ a = nm v * p ^ b := by
    have d : (p : ℝ) ^ g.1.val.2.toAdd = (nm v : ℝ) ^ 1 := deg
    have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    rw [k, zpow_sub₀ p0, div_eq_iff (zpow_ne_zero _ p0), pow_one] at d
    exact_mod_cast d
  obtain rfl : nm v = p := (Nat.prime_dvd_prime_iff_eq (prime_placeNorm₂ v) hp.out).1 ((prime_placeNorm₂ v).dvd_of_dvd_pow ⟨_, d⟩)
  have m : ((nm v : ℕ) : 𝓞 E) ∈ P := (mem _).2 (by simpa using (place _).1 (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).2)
  refine ⟨P, prime, m, fun y => prime.mem_of_pow_mem (nm v ^ b) ?_⟩
  have : CharP (𝓞 E ⧸ P) (nm v) := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, sub_pow_char_pow, ← map_pow (Ideal.Quotient.mk P), ← map_pow (Ideal.Quotient.mk P) (_ ^ _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem, ← pow_mul, ← d]
  have := w (t y) (le y)
  rw [← act, ← map_pow t, ← map_pow t, ← map_sub] at this
  exact this

theorem mean_finite {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype G] [DiscreteTopology G] {σ : RamanujanSelberg.Pl ℚ → G} (h : Equidistributed σ)
    (F : G → ℂ) (cl : ∀ x y, F (x * y * x⁻¹) = F y) : HasNaturalMean (fun v => F (σ v)) ((∑ y, F y) / Fintype.card G) := by
  borelize G
  obtain ⟨ν, _, _⟩ := Indep.exists_haar G
  rw [← integral_finite ν]
  exact hasMean_iff.1 (h.1 ν F continuous_of_discreteTopology cl)

open IsCyclotomicExtension IsCyclotomicExtension.Rat in
theorem dirichlet (M : AllFieldsComplements) {m : ℕ} (pos : 0 < m) (H : ZMod m → ℂ) : HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => H (nm v)) ((∑ᶠ u : (ZMod m)ˣ, H u) / m.totient) := by
  classical
  have : NeZero m := ⟨pos.ne'⟩
  obtain ⟨E, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsCyclotomicExtension {m} ℚ E :=
    ⟨CyclotomicField m ℚ, _, inferInstance, by convert CyclotomicField.isCyclotomicExtension m ℚ; exact Subsingleton.elim _ _⟩
  have := IsCyclotomicExtension.isGalois {m} ℚ E
  obtain ⟨σ, equi, frob⟩ := chebotarev M E
  have := mean_finite equi (fun x => H (galEquivZMod m E x)) fun x y => by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  rw [show ∑ x, H (galEquivZMod m E x) = ∑ u : (ZMod m)ˣ, H u from (galEquivZMod m E).toEquiv.sum_comp fun u => H u,
    Fintype.card_congr (galEquivZMod m E).toEquiv, ZMod.card_units_eq_totient, ← finsum_eq_sum_of_fintype] at this
  refine this.congr ((eventually_not_dvd pos).mono fun v no => congrArg H ?_)
  obtain ⟨P, prime, mem, act⟩ := frob v
  have := Fact.mk (prime_placeNorm₂ v)
  have under : Ideal.span {((nm v : ℕ) : ℤ)} = P.under ℤ := Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance)
    ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.under_def] using mem))
  have fr : IsArithFrobAt ℤ (σ v) P := fun x => by
    rw [← under, Int.card_ideal_quot]
    exact act x
  have ζ := (zeta_spec m ℚ E).toInteger_isPrimitiveRoot
  have e := fr.apply_of_pow_eq_one ζ.pow_eq_one fun h => no (by
    rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, under]
    simpa [Ideal.under_def] using h)
  rw [← under, Int.card_ideal_quot] at e
  have e' := (galEquivZMod_smul_of_pow_eq m E (σ v) ζ.pow_eq_one).symm.trans e
  rwa [(ζ.isOfFinOrder pos.ne').pow_inj_mod, ← ζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val] at e'

end MainClauses.ArithmeticGeometry.Law.Forms
