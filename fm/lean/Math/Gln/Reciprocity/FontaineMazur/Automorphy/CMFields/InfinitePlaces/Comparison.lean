import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.PeriodRings

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Serre.Tate

namespace Comparison

open PeriodRingTheory TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt ℓ) (Padic ℓ)
local notation "𝕜" => PadicAlgCl ℓ

variable (ℓ) in
theorem exists_isDense : ∃ i : 𝒪 →+* PadicHodge.PadicComplexIntegers₃ ℓ, IsDense ℓ i ∧ ∀ (g : PadicHodge.Γ ℓ) x, i (g • x) = PadicHodge.σO g (i x) := by
  have norm (x : 𝕜) : ‖algebraMap 𝕜 ℂ_[ℓ] x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
  obtain ⟨i, eq⟩ : ∃ i : 𝒪 →+* PadicHodge.PadicComplexIntegers₃ ℓ, ∀ x, (i x).val = algebraMap 𝕜 ℂ_[ℓ] x.val :=
    ⟨((algebraMap 𝕜 ℂ_[ℓ]).comp (algebraMap 𝒪 𝕜)).codRestrict _ fun x => (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 ((norm _).trans_le (Witt.isIntegral_iff_norm_le.1 x.2)), fun _ => rfl⟩
  have dvd (n : ℕ) (y : PadicHodge.PadicComplexIntegers₃ ℓ) : (ℓ : PadicHodge.PadicComplexIntegers₃ ℓ) ^ n ∣ y ↔ ‖y.val‖ ≤ ‖(ℓ : ℂ_[ℓ])‖ ^ n := by
    rw [← PadicHodge.mem_span_p_pow_iff_norm_le, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨i, ⟨fun n x h => ?_, fun y => ?_⟩, fun g x => Subtype.ext ((eq _).trans ((PadicHodge.σC_coe g x.val).symm.trans (congrArg (PadicHodge.σC g) (eq x).symm)))⟩
  · rw [dvd, eq, ← map_natCast (algebraMap 𝕜 ℂ_[ℓ]), norm, norm, ← norm_pow] at h
    have ne : (ℓ : 𝕜) ^ n ≠ 0 := pow_ne_zero n (mod_cast (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨⟨x.val / (ℓ : 𝕜) ^ n, Witt.isIntegral_iff_norm_le.2 ((norm_div ..).trans_le (div_le_one_of_le₀ h (norm_nonneg _)))⟩,
      Subtype.ext (mul_div_cancel₀ x.val ne).symm⟩
  · obtain ⟨x, near⟩ := (UniformSpace.Completion.denseRange_coe (α := 𝕜)).exists_dist_lt y.val (norm_pos_iff.2 (PadicHodge.p_ne_zero (p := ℓ)))
    rw [dist_eq_norm'] at near
    have le : ‖x‖ ≤ 1 := (norm x).ge.trans <| (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ (x : ℂ_[ℓ])).1 (sub_add_cancel (x : ℂ_[ℓ]) y.val ▸ add_mem ((PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 (near.trans PadicHodge.norm_p_lt).le) y.2)
    refine ⟨⟨x, Witt.isIntegral_iff_norm_le.2 le⟩, pow_one (ℓ : PadicHodge.PadicComplexIntegers₃ ℓ) ▸ (dvd 1 _).2 ?_⟩
    rw [pow_one, AddSubgroupClass.coe_sub, eq]
    exact near.le

variable (ℓ) in
theorem exists_ofComplex : ∃ f : ℂ_[ℓ] →+* 𝐂, (∀ x, f (algebraMap 𝕜 ℂ_[ℓ] x) = toC ℤ_[ℓ] ℚ_[ℓ] x) ∧ ∀ (g : GalK ℚ_[ℓ]) c, f (PadicHodge.σC g c) = g • f c := by
  have cont : Continuous fun x : 𝕜 => (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm x := by
    have small : av ℤ_[ℓ] ℚ_[ℓ] ℓ < 1 := by rw [← norm_toC, map_natCast]; exact IsC.norm_p 𝒪
    let : NontriviallyNormedField (WithAbs (av ℤ_[ℓ] ℚ_[ℓ])) := .ofNormNeOne
      ⟨(WithAbs.equiv _).symm ℓ, (map_ne_zero _).2 (mod_cast (Fact.out : ℓ.Prime).ne_zero), small.ne⟩
    exact continuous_of_unitBall (K := 𝕜) (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm fun _ le => (absValue_le_one_iff_isIntegral ℤ_[ℓ] ℚ_[ℓ]).2 (Witt.isIntegral_iff_norm_le.2 le)
  obtain ⟨f, cont, eq⟩ : ∃ f : ℂ_[ℓ] →+* 𝐂, Continuous f ∧ ∀ x : 𝕜, f x = toC ℤ_[ℓ] ℚ_[ℓ] x :=
    ⟨UniformSpace.Completion.mapRingHom (α := 𝕜) (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm.toRingHom cont, UniformSpace.Completion.continuous_map,
      UniformSpace.Completion.mapRingHom_coe (α := 𝕜) (f := (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).symm.toRingHom) cont⟩
  refine ⟨f, eq, fun g c => UniformSpace.Completion.induction_on c (isClosed_eq (cont.comp UniformSpace.Completion.continuous_map)
    ((AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ 𝐂 g) (norm_gal g)).continuous.comp cont)) fun x => ?_⟩
  rw [PadicHodge.σC_coe, eq, eq, smul_toCompletion]

open DeRham.Kummer in
theorem exists_admissible {A B : Type} [CommRing A] [Algebra ℤ_[ℓ] A] [Field B] [Algebra ℚ_[ℓ] B] {s : PadicHodge.Γ ℓ → A →ₐ[ℤ_[ℓ]] A}
    (α : PadicHodge.Γ ℓ →* B ≃ₐ[ℚ_[ℓ]] B) (f : A →+* B) (linear : ∀ c : ℤ_[ℓ], f (algebraMap _ _ c) = algebraMap ℚ_[ℓ] B c) (moves : ∀ g x, f (s g x) = α g (f x))
    {H : Subgroup (PadicHodge.Γ ℓ)} {ρ : PadicHodge.LRep ℓ 1} (rep : PadicHodge.IsRepL H ρ) (h : PadicHodge.Adm s H ρ) (φ : Module.Dual ℚ_[ℓ] (Fin 1 → 𝕜)) (v : Fin 1 → 𝕜) :
    ∃ F ∈ admissible α ⊤, ∀ g ∈ H, algebraMap ℚ_[ℓ] B (φ ((ρ g).val 0 0 • v)) = F g := by
  obtain ⟨W, fixed⟩ := h
  obtain ⟨Λ, eq⟩ : ∃ Λ : 𝕜 ⊗[ℤ_[ℓ]] A →+ B, ∀ x a, Λ (x ⊗ₜ a) = algebraMap ℚ_[ℓ] B (φ (x • v)) * f a := by
    refine ⟨liftAddHom (.mk' (fun x => .mk' (fun a => algebraMap ℚ_[ℓ] B (φ (x • v)) * f a) fun _ _ => by rw [map_add, mul_add])
      fun _ _ => by ext; simp [add_smul, add_mul]) fun c x a => ?_, fun _ _ => rfl⟩
    change algebraMap ℚ_[ℓ] B (φ ((c • x) • v)) * f a = algebraMap ℚ_[ℓ] B (φ (x • v)) * f (c • a)
    rw [Algebra.smul_def c a, map_mul, linear, ← algebraMap_smul ℚ_[ℓ] c x, smul_assoc, map_smul, smul_eq_mul, map_mul, mul_left_comm, mul_assoc]
    rfl
  have mem (x y : 𝕜 ⊗[ℤ_[ℓ]] A) : (fun g : PadicHodge.Γ ℓ => Λ (PadicHodge.algClosureTensorMap (s g⁻¹) x * y)) ∈ admissible α ⊤ := by
    induction x with
    | zero => simp only [map_zero, zero_mul]; exact zero_mem _
    | add _ _ h k => simp only [map_add, add_mul]; exact add_mem h k
    | tmul x a =>
      induction y with
      | zero => simp only [map_zero, mul_zero]; exact zero_mem _
      | add _ _ h k => simp only [map_add, mul_add]; exact add_mem h k
      | tmul y b => exact mem_admissible.2 ⟨1, fun _ => f a, fun _ => Λ ((x * y) ⊗ₜ b), fun _ => trivial, fun g => by simp [PadicHodge.algClosureTensorMap, eq, moves]; ring⟩
  refine ⟨_, mem (W.val 0 0) (W⁻¹.val 0 0), fun g hg => ?_⟩
  have entry {R : Type} [CommRing R] (U : GL (Fin 1) R) : U.val 0 0 * U⁻¹.val 0 0 = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using congrFun₂ U.mul_inv 0 0
  have moved := congrFun₂ (fixed _ (inv_mem hg)) 0 0
  simp only [PadicHodge.act, rep.inv hg, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply] at moved
  have value : PadicHodge.algClosureTensorMap (s g⁻¹) (W.val 0 0) = algebraMap 𝕜 _ ((ρ g).val 0 0) * W.val 0 0 :=
    .trans (by rw [← mul_assoc, ← map_mul, entry, map_one, one_mul]) (congrArg _ moved)
  simp only [value, mul_assoc, entry]
  simp [eq]

open scoped Pointwise in
theorem exists_local {F : CharactersWithLocalConditions.Fld} [NumberField F] {σ : 𝕜 ≃+* ℂ} {χ : AutomorphicRepresentationsGL.Hecke F} {a ν} (h : LocalCoefficients.IsRChar σ χ a ν) (e : CharactersWithLocalConditions.Qb →+* 𝕜) :
    ∃ (H : Subgroup (PadicHodge.Γ ℓ)) (ρ : PadicHodge.LRep ℓ 1), PadicHodge.DeR H ρ ∧ PadicHodge.HasHT H ρ 1 {a (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))} ∧
      ∀ (g : PadicHodge.Γ ℓ) (s : Gal(CharactersWithLocalConditions.Qb/F)), (∀ x, e (s x) = g (e x)) → g ∈ H ∧ (ν (inclusion CharactersWithLocalConditions.Qb F s)).val.val = (ρ g).val 0 0 := by
  obtain ⟨P, ind⟩ := PadicHodge.exists_P e
  have small : ‖(ℓ : 𝕜)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[ℓ] 𝕜), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨deRham, weight⟩ := (LocalCoefficients.rChar_at_l h P ind.max ((ind _).2 (by simpa using small))).1.2 e ind
  refine ⟨_, _, deRham, weight, fun g s comm => ?_⟩
  have eq : inclusion CharactersWithLocalConditions.Qb F s = PadicHodge.res e g := AlgEquiv.ext fun x => e.injective ((comm x).trans (PadicHodge.res_spec e g x).symm)
  refine ⟨⟨MulAction.mem_stabilizer_iff.2 (Ideal.ext fun x => ?_), eq ▸ s.commutes⟩, by rw [eq]; rfl⟩
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ind, ind, ← map_inv, ← PadicHodge.norm_gal g⁻¹ (e x), ← PadicHodge.res_spec]
  rfl

end Comparison

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {χ : AutomorphicRepresentationsGL.Hecke F} {a : (F →+* ℂ) → ℤ}
  {ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol ℓ)ˣ} {ψ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin 1) (PadicAlgCl ℓ)}

theorem coefficientsIn_of_isRChar (h : LocalCoefficients.IsRChar σ χ a ν) (eq : ∀ g, (ψ g).val 0 0 = (ν (inclusion CharactersWithLocalConditions.Qb F g)).val.val) :
    HasDeRhamCoefficients ψ := by
  intro e φ v
  obtain ⟨H, ρ, deRham, -, same⟩ := Comparison.exists_local h e
  obtain ⟨i, dense, comm⟩ := Comparison.exists_isDense ℓ
  obtain ⟨f, linear, moves⟩ := dense.exists_ringHom (PeriodRingTheory.CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) comm
  obtain ⟨G, mem, value⟩ := Comparison.exists_admissible (DeRham.Kummer.action ℓ) f linear moves deRham.1 deRham.2 φ v
  refine ⟨G, mem, fun g s comm => .trans (congrArg _ (congrArg φ ?_)) (value g (same g s comm).1)⟩
  rw [← (same g s comm).2, ← eq]
  simp [funext_iff, Matrix.mulVec, dotProduct]

theorem hasWeightsAt_of_isRChar (h : LocalCoefficients.IsRChar σ χ a ν) (eq : ∀ g, (ψ g).val 0 0 = (ν (inclusion CharactersWithLocalConditions.Qb F g)).val.val)
    (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : HasWeightsAt (extendedTrace ψ) e {a (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))} := by
  obtain ⟨H, ρ, deRham, weight, same⟩ := Comparison.exists_local h e
  obtain ⟨n, mem, t, ne, near⟩ := ClassFieldsTheory.LA.per_ht deRham.1.1 weight rfl
  obtain ⟨f, value, moves⟩ := Comparison.exists_ofComplex ℓ
  have ne : f t ≠ 0 := (map_ne_zero f).2 ne
  rw [← Multiset.mem_singleton.1 mem]
  refine ⟨Unit, inferInstance, fun _ => n, fun _ => (f t)⁻¹, fun _ => f t, ?_, fun _ => by simp [ne]⟩
  filter_upwards [near, eventually_fixes ℚ_[ℓ] (e.comp (algebraMap F CharactersWithLocalConditions.Qb))] with g near fixes
  obtain ⟨s, restricts⟩ : DeRham.Kummer.decomposition e g ∈ (inclusion CharactersWithLocalConditions.Qb F).range :=
    mem_range_inclusion fun x => e.injective ((DeRham.Kummer.decomposition_apply e g _).trans (fixes x))
  have inverse : tateCharacter ℓ g * PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ] (PadicHodge.epsL g).val = 1 := by
    rw [tateCharacter_apply, ← map_mul, ← map_one (PeriodRingTheory.toC ℤ_[ℓ] ℚ_[ℓ])]
    exact congrArg _ (PadicHodge.epsL g).inv_mul
  rw [← restricts, extendedTrace_inclusion, Matrix.trace_fin_one, eq,
    (same g s fun x => (congrArg e (DFunLike.congr_fun restricts x)).trans (DeRham.Kummer.decomposition_apply e g x)).2,
    Fintype.sum_unique, ← moves, near, map_mul, value, map_mul, map_zpow₀, inv_one, AlgEquiv.one_apply, inv_mul_eq_iff_eq_mul₀ ne,
    ← mul_assoc, mul_left_comm, ← mul_zpow, inverse, one_zpow, mul_one, mul_comm]

end FontaineMazurTheory.Automorphy.CMFields
