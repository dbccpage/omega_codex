import Mathlib

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Galois
open Module

section Level
variable {R O Γ : Type*} [CommRing R] [Ring O] [Algebra R O] [Group Γ]

def level (ρ : Γ →* O) (n : ℕ) : Subgroup Γ where
  carrier := {g | ∃ y, ρ g = 1 + n • y}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro g h ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + ρ g * z, by rw [map_mul, hz, mul_add, mul_one, mul_smul_comm, smul_add, ← add_assoc, ← hy]⟩
  inv_mem' := by
    rintro g ⟨y, hy⟩
    have : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hy, mul_add, mul_one, mul_smul_comm] at this
    exact ⟨-(ρ g⁻¹ * y), by rw [← this, smul_neg, add_neg_cancel_right]⟩

theorem mem_level {ρ : Γ →* O} {n : ℕ} {g : Γ} : g ∈ level ρ n ↔ ∃ y, ρ g = 1 + n • y := Iff.rfl

instance (ρ : Γ →* O) (n : ℕ) : (level ρ n).Normal := by
  refine ⟨?_⟩
  rintro h ⟨y, hy⟩ g
  refine ⟨ρ g * y * ρ g⁻¹, ?_⟩
  rw [map_mul, map_mul, hy, mul_add, mul_one, add_mul, ← map_mul, mul_inv_cancel, map_one,
    mul_smul_comm, smul_mul_assoc]

theorem inv_mul_mem_level {ρ : Γ →* O} {n : ℕ} {g h : Γ} : g⁻¹ * h ∈ level ρ n ↔ ∃ y, ρ h = ρ g + n • y :=
  ⟨fun ⟨y, e⟩ => ⟨ρ g * y, by rw [← mul_inv_cancel_left g h, map_mul, e, mul_add, mul_one, mul_smul_comm]⟩,
    fun ⟨y, e⟩ => ⟨ρ g⁻¹ * y, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩⟩

theorem mem_level_of_dvd {ι : Type*} {ρ : Γ →* O} {n : ℕ} (b : O ≃ₗ[R] ι → R) {g h : Γ}
    (e : ∀ i, b (ρ h) i - b (ρ g) i ∈ Ideal.span {(n : R)}) : g⁻¹ * h ∈ level ρ n := by
  choose c hc using fun i => Ideal.mem_span_singleton.1 (e i)
  refine inv_mul_mem_level.2 ⟨b.symm c, b.injective (funext fun i => ?_)⟩
  rw [map_add, map_nsmul]
  simpa [sub_eq_iff_eq_add'] using hc i

end Level

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ : Type*} [Group Γ]

section Free
variable {O : Type*} [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (ρ : Γ →* O) (n : ℕ)

theorem index_level_le : (level ρ (ℓ ^ n)).index ≤ (ℓ ^ n) ^ finrank ℤ_[ℓ] O := by
  let b := (finBasis ℤ_[ℓ] O).equivFun
  have : Function.Injective fun (x : Γ ⧸ level ρ (ℓ ^ n)) i => PadicInt.toZModPow n (b (ρ x.out) i) := by
    intro x y e
    rw [← x.out_eq', ← y.out_eq']
    refine QuotientGroup.eq.2 (mem_level_of_dvd b fun i => ?_)
    rw [Nat.cast_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (congrFun e i).symm
  refine (Nat.card_le_card_of_injective _ this).trans_eq ?_
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem isOpen_level [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (h : ∀ l : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ], Continuous fun g => l (ρ g)) : IsOpen (level ρ (ℓ ^ n) : Set Γ) := by
  let b := (finBasis ℤ_[ℓ] O).equivFun
  have hb : Continuous fun g => b (ρ g) := continuous_pi fun i => h (.proj i ∘ₗ b.toLinearMap)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [Metric.tendsto_nhds.1 (hb.tendsto 1) ((ℓ : ℝ) ^ (-(n : ℤ))) (by have := NeZero.pos ℓ; positivity)]
    with g hg
  have := mem_level_of_dvd (ρ := ρ) (n := ℓ ^ n) b (g := 1) (h := g) fun i => by
    rw [Nat.cast_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact (dist_le_pi_dist _ _ i).trans hg.le
  rwa [inv_one, one_mul] at this

omit [Module.Free ℤ_[ℓ] O] in
theorem span_eq_top_of_level (span : Submodule.span ℤ_[ℓ] (Set.range ρ) = ⊤) {s : Set Γ}
    (h : ∀ g, ∃ k ∈ s, k⁻¹ * g ∈ level ρ ℓ) : Submodule.span ℤ_[ℓ] (ρ '' s) = ⊤ := by
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal ℤ_[ℓ])
    Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson _) (span.ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨g, rfl⟩
  obtain ⟨k, hk, e⟩ := h g
  obtain ⟨y, e⟩ := inv_mul_mem_level.1 e
  rw [e, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.smul_mem_smul PadicInt.p_nonunit trivial)

end Free

variable [TopologicalSpace Γ] {A : Type} [Ring A] [Algebra ℚ_[ℓ] A]

variable (ℓ) in
structure Order (ρ : Γ →* A) where
  O : Type
  [ring : Ring O]
  [algebra : Algebra ℤ_[ℓ] O]
  [free : Module.Free ℤ_[ℓ] O]
  [finite : Module.Finite ℤ_[ℓ] O]
  ι : O →+* A
  injective : Function.Injective ι
  ι_smul (c : ℤ_[ℓ]) (x : O) : ι (c • x) = (c : ℚ_[ℓ]) • ι x
  rep : Γ →* O
  ι_rep (g) : ι (rep g) = ρ g
  span : Submodule.span ℤ_[ℓ] (Set.range rep) = ⊤
  continuous (l : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : Continuous fun g => l (rep g)
  finrank_le : finrank ℤ_[ℓ] O ≤ finrank ℚ_[ℓ] A

attribute [instance] Order.ring Order.algebra Order.free Order.finite

theorem exists_integral_form {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] {s : Set M}
    (span : Submodule.span ℤ_[ℓ] s = ⊤) (l : M →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) (h : ∀ x ∈ s, ‖l x‖ ≤ 1) :
    ∃ f : M →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ x, f x = l x := by
  have (x : M) : ∃ c : ℤ_[ℓ], c = l x :=
    (span.ge.trans (Submodule.span_le (p := (LinearMap.range (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ])).comap l).2
      fun x hx => ⟨⟨l x, h x hx⟩, rfl⟩)) (Submodule.mem_top (x := x))
  choose f hf using this
  exact ⟨⟨⟨f, fun x y => PadicInt.ext (by simp [hf])⟩, fun c x => PadicInt.ext (by simp [hf, Algebra.smul_def])⟩, hf⟩

theorem exists_order [CompactSpace Γ] [FiniteDimensional ℚ_[ℓ] A] (ρ : Γ →* A)
    (cont : ∀ l : A →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous fun g => l (ρ g)) : Nonempty (Order ℓ ρ) := by
  let : Algebra ℤ_[ℓ] A := Algebra.compHom A (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] A := .of_algebraMap_eq fun _ => rfl
  obtain ⟨O, _, _, ι, r, inj, e, span⟩ : ∃ (O : Type) (_ : Ring O) (_ : Algebra ℤ_[ℓ] O) (ι : O →ₐ[ℤ_[ℓ]] A) (r : Γ →* O),
      Function.Injective ι ∧ (∀ g, ι (r g) = ρ g) ∧ Submodule.span ℤ_[ℓ] (Set.range r) = ⊤ := by
    let O := Algebra.adjoin ℤ_[ℓ] (Set.range ρ)
    refine ⟨O, inferInstance, inferInstance, O.val, ρ.codRestrict O fun g => Algebra.subset_adjoin ⟨g, rfl⟩,
      Subtype.val_injective, fun _ => rfl, eq_top_iff.2 fun x _ => ?_⟩
    rw [← Submodule.apply_mem_span_image_iff_mem_span (f := O.val.toLinearMap) Subtype.val_injective, ← Set.range_comp]
    have := (Algebra.adjoin_eq_span ℤ_[ℓ] (Set.range ρ)).le x.2
    rwa [show Submonoid.closure (Set.range ρ) = _ from (MonoidHom.mrange ρ).closure_eq] at this
  have one (l : A →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : ∃ c : ℚ_[ℓ], c ≠ 0 ∧ ∃ f : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ x, f x = c * l (ι x) := by
    obtain ⟨M, M0, hM⟩ := (isCompact_range (cont l)).isBounded.exists_pos_norm_le
    obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (inv_pos.2 M0)
    refine ⟨c, norm_pos_iff.1 c0, exists_integral_form span ((c • l).restrictScalars ℤ_[ℓ] ∘ₗ ι.toLinearMap) ?_⟩
    rintro _ ⟨g, rfl⟩
    change ‖c * l (ι (r g))‖ ≤ 1
    rw [e, norm_mul, ← inv_mul_cancel₀ M0.ne']
    gcongr
    exact hM _ ⟨g, rfl⟩
  let B := finBasis ℚ_[ℓ] A
  choose c c0 f hf using fun i => one (B.coord i)
  have j : Function.Injective (LinearMap.pi f) := fun x y h => inj <| B.ext_elem fun i =>
    mul_left_cancel₀ (c0 i) ((hf i x).symm.trans ((congrArg _ (congrFun h i)).trans (hf i y)))
  have : Module.Finite ℤ_[ℓ] O := .of_injective _ j
  have : Module.IsTorsionFree ℤ_[ℓ] O := j.moduleIsTorsionFree _ (map_smul _)
  let b := (finBasis ℤ_[ℓ] O).equivFun
  have hb : Continuous fun g => b (r g) := by
    refine ((LinearMap.pi f ∘ₗ b.symm.toLinearMap).continuous_on_pi.isClosedEmbedding
      (j.comp b.symm.injective)).continuous_iff.2 (continuous_pi fun i => continuous_induced_rng.2 ?_)
    refine ((cont (B.coord i)).const_mul (c i)).congr fun g => ?_
    rw [← e, ← hf]
    simp
  refine ⟨{ O, ι, injective := inj, ι_smul := map_smul ι, rep := r, ι_rep := e, span, continuous := fun l => ?_
            finrank_le := by simpa using LinearMap.finrank_le_finrank_of_injective j }⟩
  exact ((l ∘ₗ b.symm.toLinearMap).continuous_on_pi.comp hb).congr fun g => congrArg l (b.symm_apply_apply _)

theorem Order.exists_form {ρ : Γ →* A} (D : Order ℓ ρ) (l : A →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (h : ∀ g, ‖l (ρ g)‖ ≤ 1) :
    ∃ f : D.O →ₗ[ℤ_[ℓ]] ℤ_[ℓ], ∀ x, f x = l (D.ι x) :=
  exists_integral_form D.span ⟨⟨fun x => l (D.ι x), by simp⟩, fun c x => by simp only [D.ι_smul, map_smul]; rfl⟩
    (by rintro _ ⟨g, rfl⟩; simpa [D.ι_rep] using h g)

theorem Order.ι_mem_span {ρ : Γ →* A} (D : Order ℓ ρ) {s : Set Γ} {x : D.O}
    (h : x ∈ Submodule.span ℤ_[ℓ] (D.rep '' s)) : D.ι x ∈ Submodule.span ℚ_[ℓ] (ρ '' s) := by
  induction h using Submodule.span_induction with
  | mem x h => obtain ⟨g, hg, rfl⟩ := h; exact Submodule.subset_span ⟨g, hg, (D.ι_rep g).symm⟩
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [D.ι_smul]; exact Submodule.smul_mem _ _ a

theorem Order.ι_mem {ρ : Γ →* A} (D : Order ℓ ρ) (x : D.O) : D.ι x ∈ Submodule.span ℚ_[ℓ] (Set.range ρ) := by
  simpa using D.ι_mem_span (s := .univ) (x := x) (by simp [D.span])

section Trace
variable {V : Type} [AddCommGroup V]

omit [TopologicalSpace Γ] in
theorem eq_zero_of_trace {k : Type} [Field k] [CharZero k] [Module k V] [FiniteDimensional k V]
    {ρ : Representation k Γ V} (ss : ρ.IsSemisimpleRepresentation) {x : End k V}
    (hx : x ∈ Submodule.span k (Set.range ρ)) (h : ∀ g, LinearMap.trace k V (ρ g * x) = 0) : x = 0 := by
  let E := Algebra.adjoin k (Set.range ρ)
  have mem (y) : y ∈ E ↔ y ∈ Submodule.span k (Set.range ρ) := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
      show Submonoid.closure (Set.range ρ) = _ from (MonoidHom.mrange ρ).closure_eq]; rfl
  have : IsSemisimpleModule E V := (isSemisimpleModule_iff _ _).2 ⟨fun P => by
    obtain ⟨Q, hQ⟩ := ss.exists_isCompl
      ⟨P.restrictScalars k, fun g v hv => P.smul_mem ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ hv⟩
    refine ⟨⟨Q.toSubmodule.toAddSubmonoid, fun y v hv => ?_⟩, (Submodule.isCompl_restrictScalars_iff k).1
      (.of_eq (congrArg (·.toSubmodule) hQ.inf_eq_bot) (congrArg (·.toSubmodule) hQ.sup_eq_top))⟩
    exact Submodule.span_le (p := Q.toSubmodule.comap (LinearMap.applyₗ v)).2
      (by rintro _ ⟨g, rfl⟩; exact Q.2 g hv) ((mem _).1 y.2)⟩
  let b := finBasis k V
  have : IsSemisimpleRing E := IsSemisimpleModule.of_injective (LinearMap.pi fun i => LinearMap.toSpanSingleton E V (b i))
    fun y z e => Subtype.ext (b.ext (congrFun e))
  obtain ⟨e, idem, he⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨x, (mem x).2 hx⟩ : E)})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (he.ge (Ideal.mem_span_singleton_self e))
  obtain rfl : e = 0 := by
    refine Subtype.ext (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (idem.map E.val) ?_)
    rw [← hy]
    exact Submodule.span_le (p := LinearMap.ker (LinearMap.trace k V ∘ₗ LinearMap.mulRight k x)).2
      (by rintro _ ⟨g, rfl⟩; exact h g) ((mem _).1 y.2)
  exact congrArg Subtype.val (show (⟨x, (mem x).2 hx⟩ : E) = 0 by simpa using he)

variable [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] Γ V}

theorem continuous_form (h : ∀ (v : V) (l : V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]), Continuous fun g => l (ρ g v))
    (l : End ℚ_[ℓ] V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : Continuous fun g => l (ρ g) := by
  let b := finBasis ℚ_[ℓ] V
  have : Continuous fun g => LinearMap.toMatrix b b (ρ g) :=
    continuous_matrix fun i j => by simpa [LinearMap.toMatrix_apply] using h (b j) (b.coord i)
  exact ((l ∘ₗ (LinearMap.toMatrix b b).symm.toLinearMap).continuous_of_finiteDimensional.comp this).congr (by simp)

theorem Order.norm_trace_le (D : Order ℓ ρ) (x : D.O) : ‖LinearMap.trace ℚ_[ℓ] V (D.ι x)‖ ≤ 1 := by
  let b := finBasis ℚ_[ℓ] V
  let f := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).mapMatrix.comp ((LinearMap.toMatrixAlgEquiv b).toRingHom.comp D.ι)
  let F : D.O →ₐ[ℤ_[ℓ]] _ := .mk' f fun c x => by
    ext i j
    simp only [f, RingHom.comp_apply, D.ι_smul]
    simp [Algebra.smul_def c, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  have : IsIntegral ℤ_[ℓ] (F x).trace := by
    obtain ⟨P, monic, hP⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) x).map F
    rw [Matrix.trace_eq_sum_roots_charpoly]
    refine IsIntegral.multiset_sum fun z hz => ⟨P, monic, not_not.1 fun ne => ?_⟩
    have := spectrum.subset_polynomial_aeval (F x) (P.map (algebraMap _ (PadicAlgCl ℓ)))
      ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hz), rfl⟩
    simp only [Polynomial.aeval_map_algebraMap, Polynomial.eval_map] at this
    rw [Polynomial.aeval_def, hP, spectrum.mem_iff, sub_zero] at this
    exact this ((IsUnit.mk0 _ ne).map _)
  rw [show (F x).trace = algebraMap ℚ_[ℓ] _ (LinearMap.trace ℚ_[ℓ] V (D.ι x)) by
    rw [LinearMap.trace_eq_matrix_trace _ b, AddMonoidHom.map_trace]; rfl] at this
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (this.tower_bot (RingHom.injective _))
  rw [← e]
  exact c.2

def Order.tr (D : Order ℓ ρ) : D.O →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  (D.exists_form (LinearMap.trace ℚ_[ℓ] V) fun g => D.ι_rep g ▸ D.norm_trace_le _).choose

theorem Order.coe_tr (D : Order ℓ ρ) (x : D.O) : D.tr x = LinearMap.trace ℚ_[ℓ] V (D.ι x) :=
  (D.exists_form (LinearMap.trace ℚ_[ℓ] V) fun g => D.ι_rep g ▸ D.norm_trace_le _).choose_spec x

theorem Order.tr_comm (D : Order ℓ ρ) (x y : D.O) : D.tr (x * y) = D.tr (y * x) :=
  PadicInt.ext (by rw [D.coe_tr, D.coe_tr, D.ι.map_mul, D.ι.map_mul, LinearMap.trace_mul_comm])

theorem Order.tr_nondeg (D : Order ℓ ρ) (ss : ρ.IsSemisimpleRepresentation) {x : D.O} (h : ∀ y, D.tr (x * y) = 0) :
    x = 0 :=
  (map_eq_zero_iff _ D.injective).1 <| eq_zero_of_trace ss (D.ι_mem x) fun g => by
    rw [← D.ι_rep, ← map_mul, ← D.coe_tr, D.tr_comm, h, PadicInt.coe_zero]

end Trace
end ShtukaTheory.Galois
