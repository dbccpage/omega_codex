import Mathlib

noncomputable section
open NumberField IsDedekindDomain Polynomial Filter Topology
open scoped Pointwise
namespace ReciprocityAllWeights.RankinSelbergTransfers

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_padicInt_hom {C : Type} [CommRing C] [IsDomain C] [CharZero C] {A : C → Prop} (whole : ∀ m : ℤ, A m)
    (add : ∀ x y, A x → A y → A (x + y)) (mul : ∀ x y, A x → A y → A (x * y)) (nonunit : ∀ y, A y → ℓ * y ≠ 1)
    (dense : ∀ x (m : ℕ), A x → ∃ (a : ℤ) (y : C), A y ∧ x = a + (ℓ : C) ^ m * y)
    (separated : ∀ x, (∀ m : ℕ, ∃ y, A y ∧ x = (ℓ : C) ^ m * y) → x = 0)
    (complete : ∀ a : ℕ → ℤ, (∀ m, ∃ b : ℤ, (a (m + 1) : C) = a m + (ℓ : C) ^ m * b) → ∃ x, ∀ m, ∃ y, A y ∧ x = a m + (ℓ : C) ^ m * y) :
    ∃ f : ℤ_[ℓ] →+* C, ∀ c, A c ↔ ∃ a, c = f a := by
  have hp : ℓ.Prime := Fact.out
  let R (c : C) (x : ℤ_[ℓ]) : Prop := ∀ m : ℕ, ∃ (a : ℤ) (y : C), A y ∧ c = a + (ℓ : C) ^ m * y ∧ (ℓ : ℤ_[ℓ]) ^ m ∣ x - a
  have unique {c c' x} (h : R c x) (h' : R c' x) : c = c' := sub_eq_zero.1 <| separated _ fun m => by
    obtain ⟨a, y, hy, rfl, d⟩ := h m
    obtain ⟨a', y', hy', rfl, d'⟩ := h' m
    have : (ℓ : ℤ_[ℓ]) ^ m ∣ ((a - a' : ℤ) : ℤ_[ℓ]) := by
      have := dvd_sub d' d
      rwa [sub_sub_sub_cancel_left, ← Int.cast_sub] at this
    obtain ⟨b, e⟩ := (PadicInt.pow_p_dvd_int_iff m _).1 this
    refine ⟨_, add _ _ (add _ _ (whole b) hy) (mul _ _ (whole (-1)) hy'), ?_⟩
    have e := congrArg (Int.cast : ℤ → C) e
    push_cast at e ⊢
    linear_combination e
  have ex (x : ℤ_[ℓ]) : ∃ c, R c x := by
    obtain ⟨c, hc⟩ := complete (fun m => x.appr m) fun m => by
      have a := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x)
      have b := (pow_dvd_pow _ m.le_succ).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (m + 1) x))
      have : (ℓ : ℤ_[ℓ]) ^ m ∣ (((x.appr (m + 1) : ℤ) - x.appr m : ℤ) : ℤ_[ℓ]) := by
        have := dvd_sub a b
        rw [sub_sub_sub_cancel_left] at this
        exact_mod_cast this
      obtain ⟨b, e⟩ := (PadicInt.pow_p_dvd_int_iff m _).1 this
      refine ⟨b, ?_⟩
      have e := congrArg (Int.cast : ℤ → C) e
      push_cast at e ⊢
      linear_combination e
    refine ⟨c, fun m => ?_⟩
    obtain ⟨y, hy, e⟩ := hc m
    exact ⟨x.appr m, y, hy, e, by exact_mod_cast Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x)⟩
  choose f hf using ex
  have zero : A 0 := by simpa using whole 0
  have int (a : ℤ) : f a = a := unique (hf a) fun m => ⟨a, 0, zero, by simp, by simp⟩
  have divide (m : ℕ) : ∀ (k : ℤ) y, A y → (k : C) = (ℓ : C) ^ m * y → (ℓ : ℤ) ^ m ∣ k := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro k y hy e
      obtain ⟨k, rfl⟩ := ih k (ℓ * y) (by simpa using mul _ _ (whole ℓ) hy) (by rw [e]; ring)
      have e : (k : C) = ℓ * y := mul_left_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.2 hp.ne_zero)) (by push_cast at e; rw [e]; ring)
      rw [pow_succ]
      refine mul_dvd_mul_left _ (by_contra fun no => ?_)
      obtain ⟨u, v, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 no
      refine nonunit _ (add _ _ (whole u) (mul _ _ (whole v) hy)) ?_
      have b := congrArg (Int.cast : ℤ → C) b
      push_cast at b
      linear_combination b - v * e
  refine ⟨⟨⟨⟨f, by simpa using int 1⟩, fun x x' => unique (hf _) fun m => ?_⟩, by simpa using int 0, fun x x' => unique (hf _) fun m => ?_⟩,
    fun c => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨a, y, hy, e, d⟩ := hf x m
    obtain ⟨a', y', hy', e', d'⟩ := hf x' m
    refine ⟨a * a', _, add _ _ (add _ _ (mul _ _ (whole a) hy') (mul _ _ (whole a') hy)) (mul _ _ (whole (ℓ ^ m)) (mul _ _ hy hy')), ?_, ?_⟩
    · show f x * f x' = _
      rw [e, e']; push_cast; ring
    · rw [show x * x' - ((a * a' : ℤ) : ℤ_[ℓ]) = (x - a) * x' + a * (x' - a') by push_cast; ring]
      exact (d.mul_right _).add (d'.mul_left _)
  · obtain ⟨a, y, hy, e, d⟩ := hf x m
    obtain ⟨a', y', hy', e', d'⟩ := hf x' m
    refine ⟨a + a', _, add _ _ hy hy', ?_, ?_⟩
    · show f x + f x' = _
      rw [e, e']; push_cast; ring
    · rw [show x + x' - ((a + a' : ℤ) : ℤ_[ℓ]) = (x - a) + (x' - a') by push_cast; ring]
      exact d.add d'
  · choose a y hy e using fun m => dense c m h
    have hi (m) : (ℓ : ℤ) ^ m ∣ a (m + 1) - a m := divide m _ _ (add _ _ (hy m) (mul _ _ (whole (-ℓ)) (hy (m + 1)))) (by
      push_cast; linear_combination e m - e (m + 1))
    refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub a ℓ hi), unique (fun m => ⟨a m, y m, hy m, e m, ?_⟩) (hf _)⟩
    have k := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub a ℓ hi m
    rwa [← map_intCast (PadicInt.toZModPow m), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at k
  · rintro ⟨x, rfl⟩
    obtain ⟨a, y, hy, e, -⟩ := hf x 0
    show A (f x)
    rw [e, pow_zero, one_mul]
    exact add _ _ (whole a) hy

theorem exists_padic_hom (f : ℤ_[ℓ] →+* ℂ) : ∃ g : ℚ_[ℓ] →+* ℂ, ∀ a : ℤ_[ℓ], g a = f a := by
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x e => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((PadicInt.unitCoeff ne).isUnit.map f).ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)) e
  exact ⟨IsFractionRing.lift inj, fun a => IsFractionRing.lift_algebraMap inj a⟩

theorem exists_closure_equiv {K L : Type} [Field K] [Field L] [IsAlgClosed L] (g : K →+* L) (h : ∀ x, g.IsIntegralElem x) :
    ∃ σ : AlgebraicClosure K ≃+* L, ∀ a, σ (algebraMap K _ a) = g a := by
  let := g.toAlgebra
  have : Algebra.IsIntegral K L := ⟨h⟩
  have : IsAlgClosure K L := ⟨inferInstance, inferInstance⟩
  exact ⟨(IsAlgClosure.equiv K (AlgebraicClosure K) L).toRingEquiv, (IsAlgClosure.equiv K (AlgebraicClosure K) L).commutes⟩

theorem isIntegral_of_coeff {R K L : Type} [CommRing R] [CommRing K] [Nontrivial K] [CommRing L] [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    {p : K[X]} (m : p.Monic) (h : ∀ k, ∃ a, algebraMap R K a = p.coeff k) {y : L} (root : aeval y p = 0) : IsIntegral R y := by
  obtain ⟨q, rfl, -, mq⟩ := lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts p).2 h) m
  exact ⟨q, mq, by rwa [aeval_map_algebraMap] at root⟩

theorem isIntegral_of_norm_le_one {y : PadicAlgCl ℓ} (h : ‖y‖ ≤ 1) : IsIntegral ℤ_[ℓ] y := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) y)
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralValue_le_one_iff m] at h
  exact isIntegral_of_coeff m (fun k => ⟨⟨_, h k⟩, rfl⟩) (minpoly.aeval _ y)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem exists_fixing {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)} (cont : Continuous ρ) (m : ℕ) :
    ∃ l : List (AlgebraicClosure F), ∀ g : Gal(AlgebraicClosure F/F), (∀ x ∈ l, g x = x) → ∀ a b, ∃ y, IsIntegral ℤ_[ℓ] y ∧
      (ρ g).val a b = (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) a b + (ℓ : PadicAlgCl ℓ) ^ m * y := by
  have ne : (ℓ : PadicAlgCl ℓ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  have near : ∀ᶠ g in 𝓝 (1 : Gal(AlgebraicClosure F/F)), ∀ a b, dist ((ρ g).val a b) ((ρ 1).val a b) < ‖(ℓ : PadicAlgCl ℓ) ^ m‖ :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      Metric.tendsto_nhds.1 (((Units.continuous_val.comp cont).matrix_elem a b).tendsto 1) _ (norm_pos_iff.2 ne)
  obtain ⟨L, _, sub⟩ := (krullTopology_mem_nhds_one_iff F _ _).1 near
  let B := Module.finBasis F L
  refine ⟨List.ofFn fun i => (B i).val, fun g hg a b => ?_⟩
  have mem : g ∈ L.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff L g).2 fun x hx =>
    LinearMap.congr_fun (B.ext (f₁ := g.toLinearMap ∘ₗ L.val.toLinearMap) (f₂ := L.val.toLinearMap)
      fun i => hg _ (List.mem_ofFn.2 ⟨i, rfl⟩)) ⟨x, hx⟩
  have lt := sub mem a b
  rw [map_one, Units.val_one, dist_eq_norm] at lt
  refine ⟨_ / (ℓ : PadicAlgCl ℓ) ^ m, isIntegral_of_norm_le_one ?_, by rw [mul_div_cancel₀ _ ne]; exact (add_sub_cancel _ _).symm⟩
  rw [norm_div]
  exact div_le_one_of_le₀ lt.le (norm_nonneg _)

variable (F) in
theorem exists_span : ∃ (d : ℕ) (b : Fin d → F), (∀ i, IsIntegral ℤ (b i)) ∧
    ∀ x : F, ∃ (M : ℕ) (k : Fin d → ℤ), ((M + 1 : ℕ) : F) * x = ∑ i, (k i : F) * b i := by
  let B := Module.finBasis ℤ (𝓞 F)
  refine ⟨_, fun i => (B i : F), fun i => (B i).2, fun x => ?_⟩
  obtain ⟨y, ne, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have int2 : IsIntegral ℤ ((y * y) • x) := by rw [mul_smul]; exact int.smul y
  refine ⟨y.natAbs * y.natAbs - 1, B.repr ⟨_, int2⟩, ?_⟩
  have e := congrArg (algebraMap (𝓞 F) F) (B.sum_repr ⟨_, int2⟩)
  rw [map_sum] at e
  have pos : 1 ≤ y.natAbs * y.natAbs := Nat.mul_pos (Int.natAbs_pos.2 ne) (Int.natAbs_pos.2 ne)
  rw [Nat.sub_add_cancel pos, ← Int.cast_natCast, Int.natAbs_mul_self, ← zsmul_eq_mul]
  exact e.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul])

theorem exists_weil {P : F[X]} (m : P.Monic) (int : ∀ k, IsIntegral ℤ (P.coeff k)) {r : ℝ} (pure : ∀ e : F →+* ℂ, ∀ α ∈ (P.map e).roots, ‖α‖ = r)
    (τ : F →+* ℂ) {γ : ℂ} (h : γ ∈ (P.map τ).roots) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.eval₂ (algebraMap ℤ ℂ) γ = 0 ∧ ∀ δ : ℂ, Q.eval₂ (algebraMap ℤ ℂ) δ = 0 → ‖δ‖ = r := by
  obtain ⟨t, rfl⟩ : ∃ t : AlgebraicClosure F →+* ℂ, τ = t.comp (algebraMap F _) := by
    let := τ.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom, RingHom.ext fun x => ((IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x).symm⟩
  have roots (t : AlgebraicClosure F →+* ℂ) : (P.map (t.comp (algebraMap F _))).roots = (P.map (algebraMap F (AlgebraicClosure F))).roots.map t := by
    rw [← Polynomial.map_map, (IsAlgClosed.splits _).roots_map]
  rw [roots] at h
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
  have i : IsIntegral ℤ y := isIntegral_trans (A := 𝓞 F) y (isIntegral_of_coeff m (fun k => ⟨⟨_, int k⟩, rfl⟩)
    (by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hy))
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := .trans ℚ F _
  refine ⟨minpoly ℤ y, minpoly.monic i, ?_, fun δ k => ?_⟩
  · rw [Subsingleton.elim (algebraMap ℤ ℂ) (t.comp (algebraMap ℤ _)), ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  · have mem : δ ∈ (minpoly ℚ y).rootSet ℂ := by
      rw [mem_rootSet_of_ne (minpoly.ne_zero i.tower_top), minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, aeval_map_algebraMap]
      exact k
    obtain ⟨φ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ y).ge mem
    exact pure (φ.toRingHom.comp (algebraMap F _)) _ ((roots φ.toRingHom).symm ▸ Multiset.mem_map_of_mem _ hy)

theorem exists_frobenius (v : HeightOneSpectrum (𝓞 F)) : ∃ (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F)),
    𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓 := by
  obtain ⟨𝔓, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure F)) v.asIdeal
  let _ : TopologicalSpace (𝓞 (AlgebraicClosure F)) := ⊥
  have := discreteTopology_bot (𝓞 (AlgebraicClosure F))
  have : ContinuousSMul Gal(AlgebraicClosure F/F) (𝓞 (AlgebraicClosure F)) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro y
    have : FiniteDimensional F (IntermediateField.adjoin F {y.val}) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    exact Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin F {y.val}).fixingSubgroup)
      (fun s hs => Subtype.ext (hs ⟨_, IntermediateField.mem_adjoin_simple_self F y.val⟩)) (IntermediateField.fixingSubgroup_isOpen _)
  have : Algebra.IsInvariant (𝓞 F) (𝓞 (AlgebraicClosure F)) Gal(AlgebraicClosure F/F) := by
    refine ⟨fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F) y.val).2 fun s => Subtype.ext_iff.1 (hy s))
    have : IsIntegral ℤ (algebraMap F (AlgebraicClosure F) a) := ha ▸ y.2
    exact ⟨⟨a, this.tower_bot (RingHom.injective _)⟩, Subtype.ext ha⟩
  have : SMulCommClass Gal(AlgebraicClosure F/F) (𝓞 F) (𝓞 (AlgebraicClosure F)) := ⟨fun g a x => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (RingOfIntegers.ext (g.commutes a))⟩
  let := Ideal.Quotient.field v.asIdeal
  let := Ideal.Quotient.field 𝔓
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(AlgebraicClosure F/F)) v.asIdeal 𝔓
    (FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 (AlgebraicClosure F) ⧸ 𝔓))
  refine ⟨𝔓, g, max, lies, fun x => Ideal.Quotient.eq.1 ?_⟩
  have e := AlgEquiv.congr_fun hg (Ideal.Quotient.mk 𝔓 x)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card] at e
  exact e

end ReciprocityAllWeights.RankinSelbergTransfers
