import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MvPolynomial Kronecker

namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.SymmetricExteriorSquares
open FunctorialOperations

section
variable {n m m' : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {r' : GL (Fin n) ℂ →* GL (Fin m') ℂ} {c : ℂ}

def IsModel (c : ℂ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) : Prop := ∃ e : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, Function.Injective e ∧
  (∀ K, (∃ x, e x = K) ↔ Kᵀ = c • K) ∧ ∀ g x, e ((r g).val *ᵥ x) = g.val * e x * g.valᵀ

theorem model {A : Type} [Ring A] [Algebra ℂ A] (v : Fin n → A) (cc : c * c = 1) (comm : ∀ a b, c • (v b * v a) = v a * v b)
    (μ : A →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hμ : ∀ a b, μ (v a * v b) = single a b 1 + c • single b a 1) (F : GL (Fin n) ℂ → A →ₐ[ℂ] A)
    (hv : ∀ g j, F g (v j) = ∑ i, g.val i j • v i) {W : Submodule ℂ A} (hW : W = Submodule.span ℂ (Set.range v) ^ 2) (e : (Fin m → ℂ) ≃ₗ[ℂ] W)
    (he : ∀ g x, (e ((r g).val *ᵥ x)).val = F g (e x).val) : IsModel c r := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A, ∀ a b, φ (single a b 1) = v a * v b :=
    ⟨(stdBasis ℂ (Fin n) (Fin n)).constr ℂ fun p => v p.1 * v p.2, fun a b => by rw [← stdBasis_eq_single, Module.Basis.constr_basis]⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ K, θ K = c • Kᵀ := ⟨c • (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap, fun _ => rfl⟩
  have sum (K : Matrix (Fin n) (Fin n) ℂ) : φ K = ∑ a, ∑ b, K a b • (v a * v b) := by
    conv_lhs => rw [matrix_eq_sum_single K]
    simp only [map_sum, ← hφ, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have ext {B : Type} [AddCommGroup B] [Module ℂ B] {f f' : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] B} (h : ∀ a b, f (single a b 1) = f' (single a b 1)) (K) : f K = f' K :=
    LinearMap.congr_fun ((stdBasis ℂ (Fin n) (Fin n)).ext fun ⟨a, b⟩ => by rw [stdBasis_eq_single]; exact h a b) K
  have l1 (K) : μ (φ K) = K + c • Kᵀ := hθ K ▸ ext (f := μ ∘ₗ φ) (f' := .id + θ) (fun a b => by
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hθ, hφ, hμ, transpose_single]) K
  have l2 (K) : φ (c • Kᵀ) = φ K := hθ K ▸ ext (f := φ ∘ₗ θ) (fun a b => by
    rw [LinearMap.comp_apply, hθ, transpose_single, map_smul, hφ, hφ, comm]) K
  have l3 (g K) : F g (φ K) = φ (g.val * K * g.valᵀ) := ext (f := (F g).toLinearMap ∘ₗ φ) (f' := φ ∘ₗ LinearMap.mulLeftRight ℂ (g.val, g.valᵀ)) (fun a b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeftRight_apply, AlgHom.toLinearMap_apply, hφ, map_mul, hv, hv, sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
    congr 1
    simp [Matrix.mul_apply, single_apply, ite_and]) K
  have range (w) : w ∈ W ↔ ∃ K, φ K = w := by
    rw [hW, pow_two, Submodule.span_mul_span]
    refine ⟨fun h => (Submodule.span_le (p := LinearMap.range φ)).2 ?_ h, ?_⟩
    · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, hφ a b⟩
    · rintro ⟨K, rfl⟩
      rw [sum]
      exact sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩)
  refine ⟨μ ∘ₗ W.subtype ∘ₗ e.toLinearMap, (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun K => ⟨?_, fun h => ?_⟩, fun g x => ?_⟩
  · obtain ⟨K, k⟩ := (range _).1 (e x).2
    have z : μ (e x).val = 0 := hx
    have := congrArg φ z
    rw [← k, l1, map_add, l2, map_zero, ← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero, k] at this
    exact e.map_eq_zero_iff.1 (Subtype.ext this)
  · rintro ⟨x, rfl⟩
    obtain ⟨K, k⟩ := (range _).1 (e x).2
    show (μ (e x).val)ᵀ = c • μ (e x).val
    rw [← k, l1, transpose_add, transpose_smul, transpose_transpose, smul_add, smul_smul, cc, one_smul, add_comm]
  · refine ⟨e.symm ⟨φ ((2 : ℂ)⁻¹ • K), (range _).2 ⟨_, rfl⟩⟩, ?_⟩
    show μ (e (e.symm _)).val = K
    rw [e.apply_symm_apply, l1, transpose_smul, h, smul_comm c, smul_smul c, cc, one_smul, ← two_smul ℂ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  · obtain ⟨K, k⟩ := (range _).1 (e x).2
    show μ (e _).val = g.val * μ (e x).val * g.valᵀ
    rw [he, ← k, l3, l1, l1, transpose_mul, transpose_mul, transpose_transpose, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc g.val Kᵀ]

theorem symmetric (h : IsSymmetricPower 2 r) : IsModel 1 r := by
  obtain ⟨e, h⟩ := h
  refine model (A := MvPolynomial (Fin n) ℂ) X (one_mul _) (fun a b => by rw [one_smul, mul_comm])
    (LinearMap.pi fun a => LinearMap.pi fun b => (aeval fun _ => (0 : ℂ)).toLinearMap ∘ₗ (pderiv b).toLinearMap ∘ₗ (pderiv a).toLinearMap) (fun a b => ?_)
    (fun g => aeval fun j => ∑ i, g.val i j • X i) (fun g j => aeval_X _ _) (by rw [← homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_pow]) e h
  ext p q
  show aeval (fun _ => (0 : ℂ)) (pderiv q (pderiv p (X a * X b : MvPolynomial (Fin n) ℂ))) = _
  by_cases h1 : a = p <;> by_cases h2 : b = p <;> by_cases h3 : a = q <;> by_cases h4 : b = q <;> simp_all [pderiv_X]

theorem exterior (h : IsExteriorPower 2 r) : IsModel (-1) r := by
  obtain ⟨e, h⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Module.End ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)), ∀ p x, d p (ExteriorAlgebra.ι ℂ x) = algebraMap _ _ (x p) ∧
      ∀ y, d p (ExteriorAlgebra.ι ℂ x * y) = x p • y - ExteriorAlgebra.ι ℂ x * d p y :=
    ⟨fun p => CliffordAlgebra.contractLeft (Q := 0) (LinearMap.proj p), fun p x => ⟨CliffordAlgebra.contractLeft_ι _ _ x, CliffordAlgebra.contractLeft_ι_mul _ x⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ExteriorAlgebra ℂ (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ x p q, μ x p q = ExteriorAlgebra.algebraMapInv (d q (d p x)) :=
    ⟨LinearMap.pi fun p => LinearMap.pi fun q => ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ d q ∘ₗ d p, fun _ _ _ => rfl⟩
  refine model (A := ExteriorAlgebra ℂ (Fin n → ℂ)) (fun j => ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (Fin n) j)) (by simp)
    (fun a b => by rw [neg_smul, one_smul]; exact neg_eq_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap _ _)) μ (fun a b => ?_)
    (fun g => ExteriorAlgebra.map g.val.mulVecLin) (fun g j => ?_) ?_ e fun g x => (congrArg Subtype.val (h g x)).trans (exteriorPower.coe_map ..)
  · ext p q
    rw [hμ, (hd _ _).2, (hd _ _).1, ← Algebra.commutes, ← Algebra.smul_def, map_sub, map_smul, map_smul, (hd _ _).1, (hd _ _).1, map_sub, map_smul, map_smul,
      AlgHom.commutes, AlgHom.commutes]
    by_cases h1 : a = p <;> by_cases h2 : b = p <;> by_cases h3 : a = q <;> by_cases h4 : b = q <;> simp_all
  · simp only [ExteriorAlgebra.map_apply_ι, ← map_smul, ← map_sum]
    congr 1
    ext i
    simp [Pi.single_apply]
  · show LinearMap.range _ ^ 2 = _
    rw [LinearMap.range_eq_map, ← (Pi.basisFun ℂ (Fin n)).span_eq, Submodule.map_span, ← Set.range_comp]
    rfl

theorem charpoly_square (h : IsModel 1 r) (h' : IsModel (-1) r') (g) : (g.val ⊗ₖ g.val).charpoly = (r g).val.charpoly * (r' g).val.charpoly := by
  obtain ⟨e, i, s, h⟩ := h
  obtain ⟨e', i', s', h'⟩ := h'
  simp only [one_smul, neg_smul] at s s'
  have bij : Function.Bijective (e.coprod e') := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun K => ?_⟩
    · have z : e x.1 + e' x.2 = 0 := hx
      have t := congrArg transpose z
      rw [transpose_add, (s _).1 ⟨_, rfl⟩, (s' _).1 ⟨_, rfl⟩, transpose_zero, add_neg_eq_zero] at t
      rw [t, ← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at z
      exact Prod.ext (i ((t.trans z).trans (map_zero e).symm)) (i' (z.trans (map_zero e').symm))
    · obtain ⟨x, a⟩ := (s (K + Kᵀ)).2 (by rw [transpose_add, transpose_transpose, add_comm])
      obtain ⟨y, b⟩ := (s' (K - Kᵀ)).2 (by rw [transpose_sub, transpose_transpose, neg_sub])
      refine ⟨(2 : ℂ)⁻¹ • (x, y), ?_⟩
      rw [map_smul, LinearMap.coprod_apply, a, b, add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  let E : ((Fin m → ℂ) × (Fin m' → ℂ)) ≃ₗ[ℂ] (Fin n × Fin n → ℂ) := (LinearEquiv.ofBijective _ bij).trans (LinearEquiv.curry ℂ ℂ (Fin n) (Fin n)).symm
  rw [← charpoly_mulVecLin, ← charpoly_mulVecLin (r g).val, ← charpoly_mulVecLin (r' g).val, ← LinearMap.charpoly_prodMap, ← E.charpoly_conj]
  refine congrArg _ (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := E.surjective y
  rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply]
  funext p
  show ∑ q : Fin n × Fin n, g.val p.1 q.1 * g.val p.2 q.2 * (e x.1 + e' x.2) q.1 q.2 = (e ((r g).val *ᵥ x.1) + e' ((r' g).val *ᵥ x.2)) p.1 p.2
  rw [h, h', ← add_mul, ← mul_add, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, mul_right_comm]

theorem IsModel.eigen (h : IsModel c r) {G : Type} (ρ : G → GL (Fin n) ℂ) (ν : G → ℂ) : (∃ x ≠ 0, ∀ g, (r (ρ g)).val *ᵥ x = ν g • x) ↔
    ∃ K ≠ 0, Kᵀ = c • K ∧ ∀ g, (ρ g).val * K * (ρ g).valᵀ = ν g • K := by
  obtain ⟨e, i, s, h⟩ := h
  constructor
  · rintro ⟨x, ne, a⟩
    exact ⟨e x, (map_ne_zero_iff e i).2 ne, (s _).1 ⟨x, rfl⟩, fun g => by rw [← h, a, map_smul]⟩
  · rintro ⟨K, ne, t, a⟩
    obtain ⟨x, rfl⟩ := (s K).2 t
    exact ⟨x, (map_ne_zero_iff e i).1 ne, fun g => i (by rw [h, a, map_smul])⟩
end

variable {G E E' : Type} [Field E] [Field E'] {n : ℕ}

theorem flip {K a b : Matrix (Fin n) (Fin n) E} (u : IsUnit K) (ub : IsUnit b) {ν : E} (h : a * K * b = ν • K) : b * K⁻¹ * a = ν • K⁻¹ := by
  have d := (isUnit_iff_isUnit_det K).1 u
  refine (u.mul ub).mul_right_cancel ?_
  rw [mul_assoc (b * K⁻¹), ← mul_assoc a, h, Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul_cancel_right _ _ d, nonsing_inv_mul_cancel_left _ _ d]

theorem inv_sign {K : Matrix (Fin n) (Fin n) E} {ε : ℤˣ} (u : IsUnit K) (h : Kᵀ = (ε : ℤ) • K) : K⁻¹ᵀ = (ε : ℤ) • K⁻¹ := by
  rw [transpose_nonsing_inv, h]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, Int.units_coe_mul_self, one_smul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det K).1 u)]

theorem form_iff (ρ : G → GL (Fin n) E) (pos : 0 < n) (irr : ∀ W : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) (ν : G → E) (ε : ℤˣ) :
    (∃ K ≠ 0, Kᵀ = (ε : ℤ) • K ∧ ∀ g, (ρ g).val * K * (ρ g).valᵀ = ν g • K) ↔ ∃ J, IsUnit J ∧ Jᵀ = (ε : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = ν g • J := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  constructor
  · rintro ⟨K, ne, t, a⟩
    have u : IsUnit K := by
      refine mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top (f := K.mulVecLin).1 ((irr _ ?_).resolve_left fun z => ne ?_))
      · rintro g _ ⟨y, rfl⟩
        refine ⟨ν g • (ρ g)⁻¹.valᵀ *ᵥ y, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, ← smul_mulVec, ← a, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, mul_one]
      · exact ext_iff_mulVec.2 fun y => (LinearMap.congr_fun (LinearMap.range_eq_bot.1 z) y).trans (zero_mulVec y).symm
    exact ⟨K⁻¹, isUnit_nonsing_inv_iff.2 u, inv_sign u t, fun g => flip u ((isUnit_transpose _).2 (ρ g).isUnit) (a g)⟩
  · rintro ⟨J, u, t, a⟩
    exact ⟨J⁻¹, (isUnit_nonsing_inv_iff.2 u).ne_zero, inv_sign u t, fun g => flip u (ρ g).isUnit (a g)⟩

theorem even_of_alternating [CharZero E] {J : Matrix (Fin n) (Fin n) E} (u : IsUnit J) (h : Jᵀ = -J) : Even n := by
  have d := congrArg det h
  rw [det_transpose, det_neg, Fintype.card_fin] at d
  refine (neg_one_pow_eq_one_iff_even (R := E) (by norm_num)).1 (mul_right_cancel₀ ((isUnit_iff_isUnit_det J).1 u).ne_zero ?_)
  rw [← d, one_mul]

theorem map_vector (s : E ≃+* E') (τ : G → Matrix (Fin n) (Fin n) E) (ν : G → E) :
    (∃ x ≠ 0, ∀ g, τ g *ᵥ x = ν g • x) ↔ ∃ x ≠ 0, ∀ g, (τ g).map s *ᵥ x = s (ν g) • x := by
  refine (Equiv.piCongrRight fun _ => s.toEquiv).exists_congr fun x => and_congr (not_congr ?_) (forall_congr' fun g => ?_)
  · simp [funext_iff]
  · simp only [funext_iff]
    refine forall_congr' fun i => s.injective.eq_iff.symm.trans ?_
    exact iff_of_eq (congrArg₂ Eq (RingHom.map_mulVec (s : E →+* E') _ _ i) (map_mul s _ _))

theorem map_tensor (s : E ≃+* E') (ρ : G → Matrix (Fin n) (Fin n) E) (ν : G → E) (ε : ℤ) :
    (∃ K ≠ 0, Kᵀ = ε • K ∧ ∀ g, ρ g * K * (ρ g)ᵀ = ν g • K) ↔ ∃ K ≠ 0, Kᵀ = ε • K ∧ ∀ g, (ρ g).map s * K * ((ρ g).map s)ᵀ = s (ν g) • K := by
  let S : Matrix (Fin n) (Fin n) E ≃+* Matrix (Fin n) (Fin n) E' := s.mapMatrix
  refine S.toEquiv.exists_congr fun K => and_congr (map_ne_zero_iff S S.injective).symm (and_congr ?_ (forall_congr' fun g => ?_))
  · exact S.injective.eq_iff.symm.trans (iff_of_eq (congrArg₂ Eq rfl (map_zsmul S ε K)))
  · refine S.injective.eq_iff.symm.trans (iff_of_eq (congrArg₂ Eq ?_ (Matrix.ext fun i j => map_mul s _ _)))
    rw [map_mul, map_mul]
    rfl

theorem series_iff (τ : G → Matrix (Fin n) (Fin n) E) (χ : G → E)
    (ss : ∀ W : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W, τ g *ᵥ v ∈ W) → ∃ W' : Submodule E (Fin n → E), (∀ g, ∀ v ∈ W', τ g *ᵥ v ∈ W') ∧ IsCompl W W')
    {l : ℕ} {W : ℕ → Submodule E (Fin n → E)} (bot : W 0 = ⊥) (top : W l = ⊤) (min : ∀ i < l, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, τ g *ᵥ v ∈ U) (W (i + 1))) :
    (∃ i < l, ∀ g, ∀ v ∈ W (i + 1), τ g *ᵥ v - χ g • v ∈ W i) ↔ ∃ x ≠ 0, ∀ g, τ g *ᵥ x = χ g • x := by
  have st (i) (lt : i < l) : ∀ g, ∀ v ∈ W i, τ g *ᵥ v ∈ W i := by
    cases i with
    | zero =>
      intro g v m
      rw [bot] at m
      rw [(Submodule.mem_bot E).1 m, mulVec_zero]
      exact zero_mem _
    | succ i => exact (min i (by omega)).1.2
  constructor
  · rintro ⟨i, lt, a⟩
    obtain ⟨C, st', c⟩ := ss _ (st i lt)
    obtain ⟨v, m, no⟩ := SetLike.exists_of_lt (min i lt).1.1
    obtain ⟨w, mw, x, mx, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := v)))
    refine ⟨x, fun z => no (by rwa [z, add_zero]), fun g => sub_eq_zero.1 (Submodule.disjoint_def.1 c.disjoint _ (a g x ?_) (sub_mem (st' g x mx) (C.smul_mem _ mx)))⟩
    exact (add_mem_cancel_left ((min i lt).1.1.le mw)).1 m
  · rintro ⟨x, ne, a⟩
    obtain ⟨i, lt, no, m⟩ : ∃ i < l, x ∉ W i ∧ x ∈ W (i + 1) := by
      by_contra! h
      have all (i) : i ≤ l → x ∉ W i := by
        induction i with
        | zero => exact fun _ => by rwa [bot, Submodule.mem_bot]
        | succ i ih => exact fun le => h i le (ih (by omega))
      exact all l le_rfl (top ▸ Submodule.mem_top)
    have key (g v) (mv : v ∈ W i ⊔ Submodule.span E {x}) : τ g *ᵥ v - χ g • v ∈ W i := by
      obtain ⟨w, mw, _, mx, rfl⟩ := Submodule.mem_sup.1 mv
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 mx
      rw [mulVec_add, mulVec_smul, a, smul_add, smul_comm t, add_sub_add_right_eq_sub]
      exact sub_mem (st i lt g w mw) (Submodule.smul_mem _ _ mw)
    refine ⟨i, lt, fun g v mv => key g v ((min i lt).2 ⟨left_lt_sup.2 (mt (Submodule.span_singleton_le_iff_mem ..).1 no), fun g v mv => ?_⟩
      (sup_le (min i lt).1.1.le ((Submodule.span_singleton_le_iff_mem ..).2 m)) mv)⟩
    rw [← sub_add_cancel (τ g *ᵥ v) (χ g • v)]
    exact add_mem (Submodule.mem_sup_left (key g v mv)) (Submodule.smul_mem _ _ mv)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.SymmetricExteriorSquares
