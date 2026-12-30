import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Operators
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition

noncomputable section

open PeriodRingTheory Polynomial Filter Topology FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Periods.Range

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j f : ℕ} [hℓ : Fact ℓ.Prime] {g : GalK ℚ_[ℓ]}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ
local notation "ι" => ιb ℓ (PadicAlgClosureIntegers₄ ℓ) (PadicComplexCompletion ℓ)

variable (ℓ) in
def teich : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ →* Bmax ℓ := (ι).toMonoidHom.comp (WittVector.teichmuller ℓ)

theorem teich_injective : Function.Injective (teich ℓ) := fun _ _ h =>
  congrArg (·.coeff 0) (ιb_injective (p := ℓ) (O := ℤ_[ℓ]) (K := ℚ_[ℓ]) h)

theorem smul_teich (g : GalK ℚ_[ℓ]) (a) : g • teich ℓ a = teich ℓ (g • a) := smul_ι_teich g a

theorem fr_witt : Function.Semiconj ι WittVector.frobenius (fr : Bmax ℓ → Bmax ℓ) := fun w => ((plus ℓ ℤ_[ℓ] ℚ_[ℓ]).φ_ι w).symm

theorem exists_order (pos : 0 < f) : ∃ n, 0 < n ∧ ℓ ^ f = n + 1 :=
  have := Nat.one_lt_pow pos.ne' hℓ.out.one_lt
  ⟨ℓ ^ f - 1, by omega⟩

theorem exists_root {n : ℕ} (pos : 0 < f) (n0 : 0 < n) (eq : ℓ ^ f = n + 1) : ∃ c : Bmax ℓ, IsPrimitiveRoot c n ∧
    (∀ᶠ g : GalK ℚ_[ℓ] in 𝓝 1, g • c = c) ∧ ∀ j (g : GalK ℚ_[ℓ]), IsWeil j g → g⁻¹ • c = c ^ ℓ ^ j := by
  have := NeZero.of_pos n0
  obtain ⟨z, hz⟩ : ∃ z : PadicAlgClosureIntegers₄ ℓ, IsPrimitiveRoot z n := by
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕜 n
    exact ⟨⟨ζ, (h.isIntegral n0).tower_top⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  have root : z ^ ℓ ^ f = z := by rw [eq, pow_succ, hz.pow_eq_one, one_mul]
  let mk := Ideal.Quotient.mk (Ideal.span {(ℓ : PadicAlgClosureIntegers₄ ℓ)})
  let co (i : ℕ) : PreTilt (PadicAlgClosureIntegers₄ ℓ) ℓ →+* ModP (PadicAlgClosureIntegers₄ ℓ) ℓ := Perfection.coeff _ ℓ i
  have ext {a b} (h : ∀ i, co i a = co i b) : a = b := Perfection.ext h
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, co i a = mk (z ^ ℓ ^ ((f - 1) * i)) :=
    ⟨⟨fun i => mk (z ^ ℓ ^ ((f - 1) * i)), fun i => by
      change mk _ ^ ℓ = mk _
      rw [← map_pow, ← pow_mul, ← pow_succ, show (f - 1) * (i + 1) + 1 = f + (f - 1) * i by rw [mul_add]; omega, pow_add, pow_mul z, root]⟩,
      fun _ => rfl⟩
  have moves (g : GalK ℚ_[ℓ]) (m : ℕ) (h : g • z = z ^ m) : g • teich ℓ a = teich ℓ a ^ m := by
    rw [smul_teich, ← map_pow]
    refine congrArg _ (ext fun i => ?_)
    have : co i (g • a) = mk (g • z ^ ℓ ^ ((f - 1) * i)) := (Perfection.coeff_map ..).trans (congrArg _ (ha i))
    rw [this, map_pow (co i), ha, ← map_pow, smul_pow', h, pow_right_comm]
  refine ⟨teich ℓ a, .map_of_injective ⟨ext fun i => ?_, fun m h => hz.dvd_of_pow_eq_one m ?_⟩ teich_injective, ?_,
    fun j g h => moves _ _ (Subtype.ext (h f pos z (congrArg Subtype.val root)))⟩
  · rw [map_pow, ha, ← map_pow, pow_right_comm, hz.pow_eq_one, one_pow, map_one, map_one]
  · obtain ⟨I, _, mem⟩ := exists_max_ideal_of_mem_nonunits (Fact.out : ¬IsUnit (ℓ : PadicAlgClosureIntegers₄ ℓ))
    refine Groups.artinSchreier_eq mem pos (by rw [pow_right_comm, root]; simp) ((Ideal.span_singleton_le_iff_mem _).2 mem (Ideal.Quotient.eq.1 ?_))
    simpa [ha] using congrArg (co 0) h
  · filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (z : 𝕜)).eventually_mem (Subgroup.one_mem _)] with g h
    exact (moves g 1 (by rw [pow_one]; exact Subtype.ext h)).trans (pow_one _)

theorem IsWeil.smul_eq (h : IsWeil j g) (pos : 0 < f) {c : Bmax ℓ} (fixed : fr^[f] c = c) : g • fr^[j] c = c := by
  obtain ⟨k, w, e⟩ := exists_pow_mul_eq_of_frobenius_fixed pos fixed
  have iter (i : ℕ) : (ℓ : Bmax ℓ) ^ k * fr^[i] c = ι (WittVector.frobenius^[i] w) := by
    rw [fr_witt.iterate_right, ← e, ← RingHom.coe_pow, map_mul, map_pow, map_natCast]
  have period : WittVector.frobenius^[f] w = w := ιb_injective (p := ℓ) (O := ℤ_[ℓ]) (K := ℚ_[ℓ]) (by rw [← iter, fixed, e])
  obtain ⟨n, n0, eq⟩ := exists_order (ℓ := ℓ) pos
  obtain ⟨z, hz, -, moves⟩ := exists_root pos n0 eq
  have := NeZero.of_pos n0
  have key (x : Bmax ℓ) (root : x ^ ℓ ^ f = x) : g • x ^ ℓ ^ j = x := by
    rw [eq, pow_succ] at root
    rcases mul_left_eq_self₀.1 root with one | rfl
    · obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one one
      rw [pow_right_comm, ← moves j g h, smul_pow', smul_inv_smul]
    · rw [zero_pow (NeZero.ne _), smul_zero]
  refine ((isUnit_ell (ℓ := ℓ)).pow k).mul_left_cancel ?_
  have nat : g • (ℓ : Bmax ℓ) ^ k = ℓ ^ k := by rw [smul_pow']; exact congrArg (· ^ k) (map_natCast (MulSemiringAction.toRingHom _ (Bmax ℓ) g) ℓ)
  rw [e, ← nat, ← smul_mul', iter, smul_ιb]
  refine congrArg _ (WittVector.ext fun i => teich_injective ?_)
  rw [WittVector.map_coeff, WittVector.iterate_frobenius_coeff, MulSemiringAction.toRingHom_apply, ← smul_teich, map_pow]
  exact key _ (by rw [← map_pow, ← WittVector.iterate_frobenius_coeff, period])

instance : Algebra ℚ_[ℓ] 𝔹 := Algebra.compHom 𝔹 (algebraMap ℚ_[ℓ] 𝕜)

instance : IsScalarTower ℚ_[ℓ] 𝕜 𝔹 := .of_algebraMap_eq' rfl

variable (ℓ) in
def ofMaxAlg : Bmax ℓ →ₐ[ℚ_[ℓ]] 𝔹 := .mk' (ofMax ℓ) ofMax_smul

def fixed (s : Set (GalK ℚ_[ℓ])) : Subalgebra 𝕜 𝔹 where
  carrier := {c | ∀ g ∈ s, act g c = c}
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  algebraMap_mem' _ _ _ := AlgHom.commutes ..

variable (ℓ) in
def constants : Subalgebra 𝕜 𝔹 where
  carrier := {c | ∀ᶠ g in 𝓝 1, act g c = c}
  add_mem' a b := (Eventually.and a b).mono fun g h => by rw [map_add, h.1, h.2]
  mul_mem' a b := (Eventually.and a b).mono fun g h => by rw [map_mul, h.1, h.2]
  algebraMap_mem' _ := Eventually.of_forall fun _ => AlgHom.commutes ..

variable {s : Set (GalK ℚ_[ℓ])} {c d : PeriodRing ℓ}

theorem mem_constants : c ∈ constants ℓ ↔ ∀ᶠ g in 𝓝 1, act g c = c := .rfl

theorem fixed_le (hs : s ∈ 𝓝 1) : fixed s ≤ constants ℓ := fun _ => eventually_of_mem hs

theorem tendsto_conj (g : GalK ℚ_[ℓ]) : Tendsto (g⁻¹ * · * g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem act_mem (h : c ∈ constants ℓ) (g) : act g c ∈ constants ℓ := ((tendsto_conj g).eventually h).mono fun k e => by
  conv_rhs => rw [← e]
  simp only [← AlgHom.mul_apply, ← act_mul, mul_assoc, mul_inv_cancel_left]

theorem exists_span (hs : s ∈ 𝓝 1) : ∃ k : Periods.Constants ℓ, ∀ c ∈ fixed s,
    c ∈ Submodule.span 𝕜 ((ofMaxAlg ℓ).comp k.j '' {x | (ofMaxAlg ℓ).comp k.j x ∈ fixed s}) := by
  obtain ⟨k, hk⟩ := exists_constants hs
  refine ⟨k, fun c h => Submodule.span_mono (Set.range_subset_iff.2 fun l => ?_) (mem_span_coord c)⟩
  have inv g (m : g ∈ s) : actSt ℓ g (coord l c) = coord l c := by rw [← coord_act, h g m]
  obtain ⟨m, p, e⟩ := exists_denominator (coord l c)
  obtain ⟨x, rfl⟩ := @hk m p fun g mem => incl_injective <| by
    have := polynomialGaloisAction_twoPiI_pow_mul (ℓ := ℓ) g 1 m
    rw [map_one, mul_one] at this
    rw [← actSt_incl, map_smul, ← e, map_mul, inv g mem, actSt_incl, this, map_smul, smul_mul_assoc]
  rw [C_mul, map_mul] at e
  have eq : (ofMaxAlg ℓ).comp k.j x = ofSt (coord l c) := congrArg ofSt ((isUnit_incl_pow m).mul_left_cancel e).symm
  exact ⟨x, fun g mem => by rw [eq, act_ofSt, inv g mem], eq⟩

theorem mem_of_constants (h : c ∈ constants ℓ) (S : Submodule 𝕜 𝔹) (mem : ∀ (k : Periods.Constants ℓ) x, ofMax ℓ (k.j x) ∈ S) : c ∈ S :=
  have ⟨k, span⟩ := exists_span (s := {g | act g c = c}) h
  Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => mem k x) (span c fun _ => id)

theorem der_constant (h : c ∈ constants ℓ) : der ℓ c = 0 := mem_of_constants h (LinearMap.ker (der ℓ)) fun _ _ => der_ofMax _

theorem IsWeil.constant (w : IsWeil j g) (h : c ∈ constants ℓ) : weil j g c = c :=
  mem_of_constants h (LinearMap.eqLocus (weil j g).toLinearMap .id) fun k x =>
    (weil_ofMax ..).trans (congrArg _ (w.smul_eq k.pos (k.fr_eq x)))

variable (ℓ) in
theorem exists_value : ∃ (v : 𝔹 →ₗ[𝕜] 𝕜) (ψ : constants ℓ →ₐ[𝕜] 𝕜), ∀ c : constants ℓ, v c = ψ c := by
  have : Algebra.IsIntegral 𝕜 (constants ℓ) := le_integralClosure_iff_isIntegral.1 fun c h =>
    mem_of_constants h (integralClosure 𝕜 𝔹).toSubmodule fun k x => ((IsIntegral.of_finite ℚ_[ℓ] x).map ((ofMaxAlg ℓ).comp k.j)).tower_top
  have ex (A : Type) [CommRing A] [Nontrivial A] [Algebra 𝕜 A] [Algebra.IsIntegral 𝕜 A] : Nonempty (A →ₐ[𝕜] 𝕜) := by
    obtain ⟨I, _⟩ := Ideal.exists_maximal A
    exact ⟨(IsAlgClosed.lift (R := 𝕜) (S := A ⧸ I) (M := 𝕜)).comp (Ideal.Quotient.mkₐ 𝕜 I)⟩
  obtain ⟨ψ⟩ := ex (constants ℓ)
  obtain ⟨v, e⟩ := LinearMap.exists_extend (p := (constants ℓ).toSubmodule) (V' := 𝕜) ψ.toLinearMap
  exact ⟨v, ψ, LinearMap.congr_fun e⟩

variable (ℓ) in
def value : 𝔹 →ₗ[𝕜] 𝕜 := (exists_value ℓ).choose

theorem value_mul (a : c ∈ constants ℓ) (b : d ∈ constants ℓ) : value ℓ (c * d) = value ℓ c * value ℓ d :=
  by
  obtain ⟨ψ, e⟩ := (exists_value ℓ).choose_spec
  have := map_mul ψ ⟨c, a⟩ ⟨d, b⟩
  rwa [← e, ← e, ← e] at this

theorem value_aeval (a : c ∈ constants ℓ) (q : 𝕜[X]) : value ℓ (aeval c q) = q.eval (value ℓ c) := by
  obtain ⟨ψ, e⟩ := (exists_value ℓ).choose_spec
  have := e (aeval (⟨c, a⟩ : constants ℓ) q)
  rwa [aeval_subalgebra_coe, ← aeval_algHom_apply ψ, ← e] at this

@[simp] theorem value_algebraMap (a : 𝕜) : value ℓ (algebraMap _ _ a) = a := by simpa using value_aeval (zero_mem _) (C a)

@[simp] theorem value_one : value ℓ 1 = 1 := by simpa using value_algebraMap (1 : 𝕜)

theorem exists_idempotent (hs : s ∈ 𝓝 1) : ∃ ε ∈ fixed s, value ℓ ε = 1 ∧ ∀ c ∈ fixed s, c * ε = value ℓ c • ε := by
  obtain ⟨k, span⟩ := exists_span hs
  generalize (ofMaxAlg ℓ).comp k.j = J at span
  have one x (m : J x ∈ fixed s) : ∃ ε ∈ fixed s, value ℓ ε = 1 ∧ J x * ε = value ℓ (J x) • ε := by
    obtain ⟨p, sep, zero⟩ : ∃ p : 𝕜[X], p.Separable ∧ aeval (J x) p = 0 :=
      ⟨(minpoly ℚ_[ℓ] x).map (algebraMap _ 𝕜), Separable.map (Algebra.IsSeparable.isSeparable ℚ_[ℓ] x), by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]⟩
    obtain ⟨q, rfl⟩ : X - C (value ℓ (J x)) ∣ p := dvd_iff_isRoot.2 (by rw [IsRoot, ← value_aeval (fixed_le hs m), zero, map_zero])
    obtain ⟨u, v, e⟩ := sep.isCoprime
    refine ⟨aeval (J x) (v * q), fun g mem => by rw [← aeval_algHom_apply, m g mem], ?_, ?_⟩
    · rw [value_aeval (fixed_le hs m)]; simpa using congrArg (eval (value ℓ (J x))) e
    · simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.smul_def] at zero ⊢
      linear_combination aeval (J x) v * zero
  choose! ε mem val eigen using one
  obtain ⟨t, sub, -, eq, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ_[ℓ] {x | J x ∈ fixed s}
  obtain ⟨m, v⟩ := Finset.prod_induction (s := t) ε (fun e => e ∈ fixed s ∧ value ℓ e = 1)
    (fun _ _ a b => ⟨mul_mem a.1 b.1, by rw [value_mul (fixed_le hs a.1) (fixed_le hs b.1), a.2, b.2, one_mul]⟩)
    ⟨one_mem _, value_one⟩ fun x h => ⟨mem x (sub h), val x (sub h)⟩
  let S := LinearMap.eqLocus (LinearMap.mulRight 𝕜 (∏ x ∈ t, ε x)) ((value ℓ).smulRight (∏ x ∈ t, ε x))
  refine ⟨_, m, v, fun c h => (Submodule.span_le (p := S)).2 (Set.image_subset_iff.2 ?_) (span c h)⟩
  refine (Submodule.span_le (p := (S.restrictScalars ℚ_[ℓ]).comap J.toLinearMap)).1 (eq.ge.trans (Submodule.span_le.2 fun x h => ?_))
  obtain ⟨y, e⟩ := Finset.dvd_prod_of_mem ε h
  change J x * ∏ x ∈ t, ε x = value ℓ (J x) • ∏ x ∈ t, ε x
  rw [e, ← mul_assoc, eigen x (sub h), smul_mul_assoc]

theorem exists_splitting (pos : 0 < f) : ∃ η ∈ constants ℓ, value ℓ η = 1 ∧ ∀ j g, IsWeil j g →
    (f ∣ j → act g η = η) ∧ (¬f ∣ j → value ℓ (act g η) = 0) := by
  obtain ⟨n, n0, eq⟩ := exists_order (ℓ := ℓ) pos
  obtain ⟨z, hz, near, moves⟩ := exists_root pos n0 eq
  obtain ⟨η, mem, val, eigen⟩ := exists_idempotent (s := {g | g • z = z}) near
  have mz : ofMax ℓ z ∈ fixed {g | g • z = z} := fun g (e : _ = _) => by rw [act_ofMax, e]
  have cz := fixed_le near mz
  have iff {A : Type} [CommRing A] [IsDomain A] {a : A} (h : IsPrimitiveRoot a n) j : a ^ ℓ ^ j = a ↔ f ∣ j := by
    rw [← pow_sub_one_mul (NeZero.ne _), mul_eq_right₀ (h.ne_zero n0.ne'), h.pow_eq_one_iff_dvd, show n = ℓ ^ f - 1 by omega,
      Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le, ← not_lt, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => by_contra fun k => h (Nat.one_lt_pow k hℓ.out.one_lt), fun h => by simp [h]⟩
  have prim : IsPrimitiveRoot (value ℓ (ofMax ℓ z)) n := by
    have := (hz.isRoot_cyclotomic n0).map (f := ofMax ℓ)
    rw [map_cyclotomic] at this
    rw [← isRoot_cyclotomic_iff_charZero n0, IsRoot, ← value_aeval cz, ← eval_map_algebraMap, map_cyclotomic, this, map_zero]
  refine ⟨η, fixed_le near mem, val, fun j g w => ⟨fun dvd => mem g (inv_smul_eq_iff.1 ((moves j g w).trans ((iff hz j).2 dvd))).symm,
    fun out => by_contra fun ne => out ((iff prim j).1 (mul_right_cancel₀ ne ?_))⟩⟩
  have pow : value ℓ (ofMax ℓ z ^ ℓ ^ j) = value ℓ (ofMax ℓ z) ^ ℓ ^ j := by simpa using value_aeval cz (X ^ (ℓ ^ j : ℕ))
  have back : act g (ofMax ℓ z ^ ℓ ^ j) = ofMax ℓ z := by rw [← map_pow, act_ofMax, ← moves j g w, smul_inv_smul]
  have := congrArg (fun x => value ℓ (act g x)) (eigen _ (pow_mem mz (ℓ ^ j)))
  simpa only [map_mul, back, value_mul cz (act_mem (fixed_le near mem) g), map_smul, pow, smul_eq_mul] using this.symm

end FontaineMazurTheory.Local.Parameters.AtEll
