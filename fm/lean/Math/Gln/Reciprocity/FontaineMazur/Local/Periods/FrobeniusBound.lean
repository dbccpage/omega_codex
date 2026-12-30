import Gln.Reciprocity.FontaineMazur.Local.Periods.Crystalline

noncomputable section

open PeriodRingTheory Module Filter Topology Matrix FontaineMazurTheory.Character FontaineMazurTheory.Character.Linear Science.ChevalleyTensorSemisimple

namespace FontaineMazurTheory.Local.Periods

open Range (chi chi_ne_zero)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {w N f : ℕ}
  (e : Ω →+* PadicAlgCl ℓ) {α : PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ

def IsBounded (a : ℝ) (α : 𝕜) : Prop := (∃ k : ℕ, IsIntegral ℤ ((ℓ : 𝕜) ^ k * α)) ∧ ∀ σ : 𝕜 →+* ℂ, ‖σ α‖ ^ 2 ≤ a

theorem IsBounded.pow {a} (h : IsBounded a α) (f : ℕ) : IsBounded (a ^ f) (α ^ f) := by
  obtain ⟨⟨k, hk⟩, le⟩ := h
  exact ⟨⟨k * f, by simpa only [mul_pow, pow_mul] using hk.pow f⟩, fun σ => by grw [map_pow, norm_pow, pow_right_comm, le]⟩

theorem isArithmetic_twist {τ : Gal(Ω/ℚ) → 𝕜} (ar : IsArithmetic bad ⊤ w τ) (k : ℕ) :
    IsArithmetic bad ⊤ (w + 2 * k) fun g => inverseCyclotomic Ω ℓ g ^ k * τ g := by
  induction k with
  | zero => simpa using ar
  | succ k ih =>
    convert! ih.mul ((isTate_inverseCyclotomic Ω ℓ).isArithmetic.mono (by simpa using ar.ell_mem)) using 1
    ext; simp only [Pi.mul_apply]; ring

variable {W : Type} [AddCommGroup W] [Module (PadicAlgCl ℓ) W] [Module ℚ_[ℓ] W] [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) W]
  [FiniteDimensional (PadicAlgCl ℓ) W] {ρ : Representation (PadicAlgCl ℓ) Gal(Ω/ℚ) W}

structure IsFrobeniusEigenperiod (ρ : Representation 𝕜 Gal(Ω/ℚ) W) (M f : ℕ) (α : 𝕜) (D : W →ₗ[ℚ_[ℓ]] Bmax ℓ) : Prop where
  ne : ∃ x, D x ≠ 0
  galois : ∀ (g : GalK ℚ_[ℓ]) x, g • D x = chi g ^ M • D (ρ (restrict e g) x)
  eigen : ∀ x, fr^[f] (D x) = D (α • x)

variable {e} {D : W →ₗ[ℚ_[ℓ]] Bmax ℓ}

set_option maxHeartbeats 800000 in
theorem IsFrobeniusEigenperiod.of_isSimple (h : IsFrobeniusEigenperiod e ρ (N + w) 1 α D) (simple : IsSimple ρ) (ar : IsArithmetic bad ⊤ w ρ.character)
    (dR : ∀ (φ : Module.Dual 𝕜 W) x, (fun g => φ (ρ g x)) ∈ deRhamAlgClosure ℓ Ω) : IsBounded (ℓ ^ (w + 2 * N)) α := by
  obtain ⟨x, ne⟩ := h.ne
  have := nontrivial_of_ne _ _ (ne_zero_of_map ne)
  have lt : ‖(ℓ : 𝕜)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨k, pos, le⟩ := ((eventually_ne_atTop 0).and
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const α).norm.eventually_le_const (u := 1) (by simp))).exists
  let b := finBasis 𝕜 W
  let R := Monodromy.dual ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ) (inverseCyclotomic Ω ℓ ^ (k + N + w))
  have hR g : R g = inverseCyclotomic Ω ℓ g ^ (k + N + w) • (LinearMap.toMatrix b b (ρ g⁻¹))ᵀ := rfl
  have span : Submodule.span 𝕜 (Set.range R) = ⊤ := by
    let t := (LinearMap.toMatrix b b).trans (transposeLinearEquiv _ _ 𝕜 𝕜)
    rw [eq_top_iff, ← t.range, ← Submodule.map_top, ← simple.span_eq_top, Submodule.map_span_le]
    rintro _ ⟨g, rfl⟩
    exact (Submodule.smul_mem_iff _ (((Group.isUnit g⁻¹).map (inverseCyclotomic Ω ℓ)).pow (k + N + w)).ne_zero).1
      (Submodule.subset_span ⟨g⁻¹, by rw [hR, inv_inv]; rfl⟩)
  have ar' : IsArithmetic bad ⊤ (w + 2 * (k + N)) fun g => (R g).trace := by
    simpa only [hR, trace_smul, trace_transpose, ← LinearMap.trace_eq_matrix_trace, smul_eq_mul, Representation.character,
      pow_add, mul_assoc] using isArithmetic_twist (ar.dual (isTate_inverseCyclotomic Ω ℓ)) (k + N)
  obtain ⟨D', hD⟩ : ∃ D' : (Fin (finrank 𝕜 W) → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ x, D' (b.equivFun x) = twoPiI ℓ ^ k * D x :=
    ⟨.mulLeft _ (twoPiI ℓ ^ k) ∘ₗ D ∘ₗ b.equivFun.symm.toLinearMap.restrictScalars ℚ_[ℓ], fun x =>
      congrArg (twoPiI ℓ ^ k * D ·) (b.equivFun.symm_apply_apply x)⟩
  have small := isSmall_of_matrix e R span ar' (fun i j => ?_) D' (fun g => b.equivFun.surjective.forall.2 fun x => ?_)
    (b.equivFun.surjective.forall.2 fun x => hD x ▸ (dvd_pow_self _ pos).mul_right _) (x := b.equivFun x)
    (hD x ▸ mul_ne_zero (pow_ne_zero _ (twoPiI_ne_zero (ℓ := ℓ))) ne) le (b.equivFun.surjective.forall.2 fun x => ?_)
  · refine ⟨⟨k, small.1⟩, fun σ => le_of_mul_le_mul_left (a := ((ℓ : ℝ) ^ k) ^ 2) ?_ (by have := NeZero.pos ℓ; positivity)⟩
    exact le_of_eq_of_le (by simp [mul_pow]) ((small.2 σ).trans_eq (by ring))
  · convert mul_mem_deRhamAlgClosure (pow_mem tate_mem_deRham (k + N + w)) (F := fun g => b.coord j (ρ g⁻¹ (b i)))
      fun l => inv_mem_deRham (dR (b.coord j) (b i) l) with g
    simp [hR, LinearMap.toMatrix_apply, ← algebraMap_tate]
  · have : b.equivFun x ᵥ* R (restrict e g) = (chi g)⁻¹ ^ (k + N + w) • b.equivFun (ρ (restrict e g)⁻¹ x) := by
      rw [hR, Range.inverseCyclotomic_restrict, ← map_pow, algebraMap_smul, vecMul_smul, vecMul_transpose]
      exact congrArg _ (LinearMap.toMatrix_mulVec_repr ..)
    rw [this, LinearMap.map_smul, smul_comm g, hD, hD, smul_mul' g, smul_twoPiI_pow, h.galois, ρ.self_inv_apply, smul_mul_smul_comm,
      ← pow_add, add_assoc, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (chi_ne_zero g))]
  · rw [← map_smul b.equivFun, hD, hD, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, ← h.eigen, map_mul, map_pow,
      fr_twoPiI, nsmul_eq_mul, Nat.cast_pow, Function.iterate_one]
    ring

theorem IsFrobeniusEigenperiod.of_one (h : IsFrobeniusEigenperiod e ρ (N + w) 1 α D) (ar : IsArithmetic bad ⊤ w ρ.character)
    (dR : ∀ (φ : Module.Dual 𝕜 W) x, (fun g => φ (ρ g x)) ∈ deRhamAlgClosure ℓ Ω) : IsBounded (ℓ ^ (w + 2 * N)) α := by
  induction hd : finrank 𝕜 W using Nat.strong_induction_on generalizing W with | _ d ih
  subst hd
  by_cases simple : IsSimple ρ
  · exact h.of_isSimple simple ar dR
  simp only [IsSimple, not_forall, not_or] at simple
  obtain ⟨U, stable, bot, top⟩ := simple
  by_cases! zero : ∀ x : U, D x = 0
  · have add : ρ.character = (ρ.subrepresentation U stable).character + (ρ.quotient U stable).character :=
      funext (character_eq_add ρ U stable)
    obtain ⟨x, ne⟩ := h.ne
    let D' : W ⧸ U →ₗ[ℚ_[ℓ]] Bmax ℓ := (U.restrictScalars ℚ_[ℓ]).liftQ D fun x hx => zero ⟨x, hx⟩
    refine ih _ ?_ (W := W ⧸ U) (ρ := ρ.quotient U stable) (D := D')
      ⟨⟨U.mkQ x, ne⟩, fun g => Quot.ind (h.galois g), Quot.ind h.eigen⟩
      (ar.of_isSummand ⟨Range.isTrace_character _, by simpa [add] using Range.isTrace_character _⟩)
      (fun φ => Quot.ind (dR (φ ∘ₗ U.mkQ))) rfl
    have := U.finrank_quotient_add_finrank
    have := mt Submodule.finrank_eq_zero.1 bot
    omega
  · refine ih _ (Submodule.finrank_lt top) (ρ := ρ.subrepresentation U stable) (D := D ∘ₗ U.subtype.restrictScalars ℚ_[ℓ])
      ⟨zero, fun g x => h.galois g x, fun x => h.eigen x⟩ (ar.of_isSummand (Range.isSummand_character _)) (fun φ x => ?_) rfl
    obtain ⟨φ, rfl⟩ := φ.exists_extend
    exact dR φ x

theorem fr_iterate_smul_const (c : ℚ_[ℓ]) (x : Bmax ℓ) : fr^[f] (c • x) = c • fr^[f] x :=
  Function.Commute.iterate_left (g := fun x : Bmax ℓ => c • x) (map_smul (frobAlg ℓ) c) f x

theorem IsFrobeniusEigenperiod.exists_root {M} (h : IsFrobeniusEigenperiod e ρ M f α D) (pos : 0 < f) :
    ∃ β D', β ^ f = α ∧ IsFrobeniusEigenperiod e ρ M 1 β D' := by
  obtain ⟨x, ne⟩ := h.ne
  have hα : α ≠ 0 := by
    rintro rfl
    exact ne (Function.Injective.iterate (f := (fr : Bmax ℓ →+* _)) fr_injective f (by rw [h.eigen, zero_smul, map_zero, iterate_map_zero]))
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α⁻¹ pos
  have := NeZero.of_pos pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕜 f
  obtain ⟨F, hF⟩ : ∃ F : 𝕜 → W →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ γ x, F γ x = ∑ i ∈ .range f, (frobAlg ℓ ^ i) (D (γ ^ i • x)) :=
    ⟨fun γ => ∑ i ∈ .range f, (frobAlg ℓ ^ i).toLinearMap ∘ₗ D ∘ₗ (γ ^ i • LinearMap.id), fun _ _ => LinearMap.sum_apply ..⟩
  have total : ∑ j ∈ .range f, F (ζ ^ j * β) x = f • D x := by
    simp only [hF]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 pos) fun i hi ne => ?_]
    · simp
    simp only [← map_sum, ← Finset.sum_smul, mul_pow, ← Finset.sum_mul, pow_right_comm ζ _ i]
    rw [geom_sum_eq (hζ.pow_ne_one_of_pos_of_lt ne (Finset.mem_range.1 hi)), pow_right_comm, hζ.pow_eq_one]; simp
  obtain ⟨j, -, ne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne (smul_ne_zero pos.ne' ne))
  have root : (ζ ^ j * β) ^ f = α⁻¹ := by rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul, hβ]
  generalize ζ ^ j * β = γ at ne' root
  have hγ : γ ≠ 0 := ne_zero_pow pos.ne' (root ▸ inv_ne_zero hα)
  simp only [AlgHom.coe_pow, coe_frobAlg] at hF
  refine ⟨γ⁻¹, F γ, by rw [inv_pow, root, inv_inv], ⟨x, ne'⟩, fun g x => ?_, fun x => ?_⟩
  · simp only [hF, Finset.smul_sum, ← fr_iterate_smul g, h.galois, fr_iterate_smul_const, map_smul (ρ _)]
  · have := (Finset.sum_range_succ' (fun i => fr^[i] (D (γ ^ i • γ⁻¹ • x))) f).symm.trans (Finset.sum_range_succ ..)
    rw [h.eigen, root, smul_inv_smul₀ hα, pow_zero, one_smul, Function.iterate_zero_apply, add_left_inj] at this
    rw [hF, hF, ← this, Function.iterate_one, map_sum]
    simp only [Function.iterate_succ_apply', pow_succ, mul_smul, smul_inv_smul₀ hγ]

theorem IsFrobeniusEigenperiod.isBounded (h : IsFrobeniusEigenperiod e ρ (N + w) f α D) (pos : 0 < f) (ar : IsArithmetic bad ⊤ w ρ.character)
    (dR : ∀ (φ : Module.Dual 𝕜 W) x, (fun g => φ (ρ g x)) ∈ deRhamAlgClosure ℓ Ω) : IsBounded ((ℓ ^ (w + 2 * N)) ^ f) α := by
  obtain ⟨β, D', rfl, one⟩ := h.exists_root pos
  exact (one.of_one ar dR).pow f

variable (e)

set_option maxHeartbeats 800000 in
theorem exists_isFrobeniusEigenperiod {M : ℕ} (U : Subgroup (GalK ℚ_[ℓ])) [U.FiniteIndex] (D : W →ₗ[ℚ_[ℓ]] Bmax ℓ)
    (galois : ∀ g ∈ U, ∀ x, g • D x = chi g ^ M • D (ρ (restrict e g) x)) (eigen : ∀ x, fr^[f] (D x) = D (α • x)) {x : W}
    (ne : D x ≠ 0) (zero : ∀ g ∉ U, D (ρ (restrict e g) x) = 0) : ∃ D', IsFrobeniusEigenperiod e ρ M f α D' := by
  have := Fintype.ofFinite (GalK ℚ_[ℓ] ⧸ U)
  obtain ⟨star, hstar⟩ : ∃ star : GalK ℚ_[ℓ] → W →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ g x, star g x = (chi g ^ M)⁻¹ • g • D (ρ (restrict e g)⁻¹ x) :=
    ⟨fun g => (chi g ^ M)⁻¹ • (MulSemiringAction.toAlgHom ℚ_[ℓ] (Bmax ℓ) g).toLinearMap ∘ₗ D ∘ₗ
      (ρ (restrict e g)⁻¹).restrictScalars ℚ_[ℓ], fun _ _ => rfl⟩
  have unit (g : GalK ℚ_[ℓ]) := pow_ne_zero M (chi_ne_zero g)
  have mul (g h x) : star (g * h) x = (chi g ^ M)⁻¹ • g • star h (ρ (restrict e g)⁻¹ x) := by
    rw [hstar, hstar, smul_comm g, smul_smul (chi g ^ M)⁻¹, mul_smul g, map_mul chi, mul_pow, mul_inv, map_mul, _root_.mul_inv_rev, map_mul]; rfl
  have fixed {g} (h : g ∈ U) (x) : star g x = D x := by rw [hstar, galois g h, ρ.self_inv_apply, inv_smul_smul₀ (unit g)]
  have out (g x) : star (QuotientGroup.mk g : _ ⧸ U).out x = star g x := by
    obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul U g
    rw [eq, mul, fixed h.2, hstar]
  refine ⟨∑ q : _ ⧸ U, star q.out, ⟨x, ?_⟩, fun g x => ?_, fun x => ?_⟩ <;> simp only [LinearMap.sum_apply]
  · rwa [Fintype.sum_eq_single (QuotientGroup.mk 1), out, fixed U.one_mem]
    refine QuotientGroup.forall_mk.2 fun g h => ?_
    rw [out, hstar, ← map_inv, zero _ (by simpa [QuotientGroup.eq] using h), smul_zero, smul_zero]
  · rw [Finset.smul_sum, Finset.smul_sum]
    refine Fintype.sum_bijective _ (MulAction.bijective g) _ _ (QuotientGroup.forall_mk.2 fun h => ?_)
    rw [MulAction.Quotient.smul_mk, out, out, smul_eq_mul, mul, smul_inv_smul₀ (unit g), ρ.inv_self_apply]
  · refine (map_sum ((fr : Bmax ℓ →+* _) ^ f) ..).trans ?_
    simp only [RingHom.coe_pow, hstar, fr_iterate_smul_const, fr_iterate_smul, eigen, map_smul (ρ _)]

theorem IsGeometric.isBounded {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup Gal(Ω/ℚ)} {ρ : Gal(Ω/ℚ) → Matrix n n ℚ_[ℓ]}
    (h : IsGeometric H w ρ) (D : (n → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ) (pos : 0 < f) {x} (ne : D x ≠ 0)
    (galois : ∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, ∀ x, g • D x = chi g ^ (N + w) • D ((ρ (restrict e g)).map (algebraMap _ 𝕜) *ᵥ x))
    (eigen : ∀ x, fr^[f] (D x) = D (α • x)) : IsBounded ((ℓ ^ (w + 2 * N)) ^ f) α := by
  rw [(Range.isInducing_restrict e).nhds_eq_comap, map_one, eventually_comap, eventually_nhds_iff] at galois
  obtain ⟨s, hs, isOpen, one⟩ := galois
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen.inter h.isOpen) ⟨one, H.one_mem⟩
  have k := h.indicator U fun _ hg => (hU hg).2
  have := k.finiteIndex
  obtain ⟨m, R, π, σ, corner, comm, entry, trace⟩ := k.exists_induced
  obtain ⟨bad, ar⟩ := k.isArithmetic
  let R' := (algebraMap ℚ_[ℓ] 𝕜).mapMatrix.toMonoidHom.comp R
  have hR (g) : R' g = (R g).map (algebraMap _ 𝕜) := rfl
  have : (U.toSubgroup.comap (restrict e)).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨D₁, hD⟩ : ∃ D₁ : (Fin m → 𝕜) →ₗ[ℚ_[ℓ]] Bmax ℓ, ∀ x, D₁ x = D (π.map (algebraMap _ 𝕜) *ᵥ x) :=
    ⟨D ∘ₗ (π.map (algebraMap _ 𝕜)).mulVecLin.restrictScalars ℚ_[ℓ], fun _ => rfl⟩
  obtain ⟨D', h'⟩ := exists_isFrobeniusEigenperiod e (ρ := ofMatrix R') (M := N + w) (f := f) (α := α) (U.toSubgroup.comap (restrict e)) D₁
    (fun g hg x => by
      simp only [hD, hs _ (hU hg).1 g rfl, Range.ofMatrix_apply_eq, hR, mulVec_mulVec, ← Matrix.map_mul, comm _ hg,
        Set.indicator_of_mem (show restrict e g ∈ (U.toSubgroup : Set _) from hg)])
    (fun x => by rw [hD, hD, eigen, mulVec_smul]) (x := σ.map (algebraMap _ 𝕜) *ᵥ x)
    (by
      have := corner 1
      rw [k.one, map_one, Matrix.mul_one] at this
      rwa [hD, mulVec_mulVec, ← Matrix.map_mul, this, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
    fun g hg => by
      simp only [hD, Range.ofMatrix_apply_eq, hR, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, corner, k.zero hg]; simp
  refine h'.isBounded pos (bad := bad) ?_ fun φ x => form_mem_deRhamAlgClosure (ρ := R') (fun p q => ?_) (φ ∘ₗ (mulVecBilin 𝕜 𝕜).flip x)
  · convert ar.induce
    ext g
    simp only [Range.character_ofMatrix, hR, ← AddMonoidHom.map_trace, trace, ind]
    exact map_finsum _ (Set.toFinite _)
  · obtain ⟨a, b, i, j, eq⟩ := entry p q
    simpa only [hR, map_apply, eq, mul_one] using mul_mem_deRhamAlgClosure (k.mem a b i j) (const_mem_deRhamAlgClosure 1)

end FontaineMazurTheory.Local.Periods
