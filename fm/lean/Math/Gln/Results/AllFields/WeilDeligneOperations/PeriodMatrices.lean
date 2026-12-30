import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodBasis
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.PeriodMatrixBasisChange

set_option autoImplicit false

noncomputable section

open PeriodRingTheory Matrix Kronecker Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.PeriodMatrices

variable {ℓ : ℕ} [Fact ℓ.Prime] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

def Acts (f : 𝔹 →ₐ[𝕜] 𝔹) (a : Matrix n n 𝕜) (Z : Matrix n n 𝔹) (b : Matrix n n 𝕜) : Prop := up a * Z.map f = Z * up b

section

variable {f : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ} {a b a' b' : Matrix n n (PadicAlgCl ℓ)} {Z Z' A : Matrix n n (PeriodRing ℓ)}
  {c d : Matrix m m (PadicAlgCl ℓ)} {Y : Matrix m m (PeriodRing ℓ)}

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem map_blocks {R S : Type} [Zero R] [Zero S] {g : R → S} (zero : g 0 = 0) (X : Matrix n n R) (W : Matrix m m R) :
    (fromBlocks X 0 0 W).map g = fromBlocks (X.map g) 0 0 (W.map g) := by
  rw [fromBlocks_map, Matrix.map_zero _ zero, Matrix.map_zero _ zero]

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem up_blocks : up (fromBlocks a 0 0 c) = fromBlocks (up a) 0 0 (up c) := map_blocks (algebraMap 𝕜 𝔹).map_zero a c

omit [DecidableEq n] [DecidableEq m] in
theorem blocks_mul {R : Type} [Semiring R] (X X' : Matrix n n R) (W W' : Matrix m m R) :
    fromBlocks X 0 0 W * fromBlocks X' 0 0 W' = fromBlocks (X * X') 0 0 (W * W') := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

omit [DecidableEq n] [DecidableEq m] in
theorem Acts.sum (h : Acts f a Z b) (k : Acts f c Y d) : Acts f (fromBlocks a 0 0 c) (fromBlocks Z 0 0 Y) (fromBlocks b 0 0 d) := by
  rw [Acts, map_blocks (map_zero f), up_blocks, up_blocks, blocks_mul, blocks_mul, h, k]

omit [DecidableEq n] [DecidableEq m] in
theorem Acts.tensor (h : Acts f a Z b) (k : Acts f c Y d) : Acts f (a ⊗ₖ c) (Z ⊗ₖ Y) (b ⊗ₖ d) := by
  rw [Acts, map_kronecker, up_kronecker, up_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h, k]

theorem Acts.dual (h : Acts f a Z b) (inv : Z * Z' = 1) (ha : a' * a = 1) (hb : b * b' = 1) : Acts f a'ᵀ Z'ᵀ b'ᵀ := by
  have left : Z'.map f * up a' * (Z * up b) = 1 := by
    rw [← h, mul_assoc, ← mul_assoc (up a'), ← up_mul, ha, up_one, one_mul, ← map_mul_alg, mul_eq_one_comm.1 inv,
      Matrix.map_one _ (map_zero f) (map_one f)]
  have right : Z * up b * (up b' * Z') = 1 := by rw [mul_assoc, ← mul_assoc (up b), ← up_mul, hb, up_one, one_mul, inv]
  rw [Acts, up_transpose, up_transpose, transpose_map, ← transpose_mul, ← transpose_mul, left_inv_eq_right_inv left right]

omit [DecidableEq n] [DecidableEq m] in
theorem Acts.reindex (h : Acts f a Z b) (ε : n ≃ m) : Acts f (reindex ε ε a) (reindex ε ε Z) (reindex ε ε b) :=
  (submatrix_mul_equiv (up a) (Z.map f) ε.symm ε.symm ε.symm).trans
    ((congrArg (·.submatrix ε.symm ε.symm) h).trans (submatrix_mul_equiv Z (up b) ε.symm ε.symm ε.symm).symm)

omit [DecidableEq n] in
theorem Acts.move {j} {γ g : GalK ℚ_[ℓ]} {T : Matrix n n 𝕜} (h : Acts (weil j (γ⁻¹ * g * γ)) a Z b) (comm : a' * T = T * a) :
    Acts (weil j g) a' (up T * Z.map (act γ)) b := by
  have swap : (Z.map (act γ)).map (weil j g) = (Z.map (weil j (γ⁻¹ * g * γ))).map (act γ) := by
    rw [← weil_zero, ReciprocityAllWeights.LocalGlobalCompatibility.map_weil_weil, ReciprocityAllWeights.LocalGlobalCompatibility.map_weil_weil, add_comm, mul_assoc, mul_inv_cancel_left]
  have := congrArg (·.map (act γ)) h
  simp only [map_mul_alg, map_up] at this
  rw [Acts, map_mul_alg, map_up, swap, ← Matrix.mul_assoc, ← up_mul, comm, up_mul, Matrix.mul_assoc, this, Matrix.mul_assoc]

theorem Acts.compare (h : Acts f a Z b) (inv : Z * Z' = 1) (k : Acts f a A b') : Acts f b (Z' * A) b' := by
  have back : Z * (Z' * A) = A := by rw [← mul_assoc, inv, one_mul]
  rw [Acts, mul_assoc, ← k]
  conv_rhs => rw [← back, map_mul_alg, ← mul_assoc (up a), h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 inv, one_mul]

omit [DecidableEq n] in
theorem der_mul' (Z A : Matrix n n 𝔹) : (Z * A).map (der ℓ) = Z.map (der ℓ) * A + Z * A.map (der ℓ) := Matrix.ext fun i j => by
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, der_mul, Finset.sum_add_distrib]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem value_mul_up (Z : Matrix n n 𝔹) (X : Matrix n m 𝕜) : (Z * up X).map (value ℓ) = Z.map (value ℓ) * X := Matrix.ext fun i j => by
  simp only [map_apply, mul_apply, map_sum, up_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

omit [DecidableEq n] in
theorem value_comm (h : up b * Z = Z * up b') : Z.map (value ℓ) * b' = b * Z.map (value ℓ) := by
  rw [← value_mul_up, ← h]
  refine Matrix.ext fun i j => ?_
  simp only [map_apply, mul_apply, map_sum, up_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]

end

variable {x y : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix n n (PadicAlgCl ℓ)} {ρ : x.W → Matrix n n (PadicAlgCl ℓ)} {N : Matrix n n (PadicAlgCl ℓ)}
  {M' : CharactersWithLocalConditions.G → Matrix m m (PadicAlgCl ℓ)} {ρ' : x.W → Matrix m m (PadicAlgCl ℓ)} {N' : Matrix m m (PadicAlgCl ℓ)} {e e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem mem_gal (φ : x.W) : φ.val ∈ CharactersWithLocalConditions.Gal x.k :=
  have := x.max
  (WeilDeligneTheory.weilGroup_le_loc φ.2).2

variable (M ρ N e) in
structure Basis (Z Z' : Matrix n n 𝔹) : Prop where
  inv : Z * Z' = 1
  smooth : ∀ᶠ g in 𝓝 1, Acts (weil 0 g) (M (Periods.restrict e g)) Z 1
  der_eq : Z.map (der ℓ) = Z * up N
  weil_eq : ∀ (φ : x.W) (g : GalK ℚ_[ℓ]) (j : ℕ), Periods.restrict e g = φ → (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) →
    Acts (weil j g) (M (Periods.restrict e g)) Z (ρ φ)

variable (M ρ N) in
def Has : Prop := ∀ e : CharactersWithLocalConditions.Qb →+* 𝕜, (∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) → ∃ Z Z', Basis M ρ N e Z Z'

theorem Has.sum (h : Has M ρ N) (k : Has M' ρ' N') :
    Has (fun g => fromBlocks (M g) 0 0 (M' g)) (fun w => fromBlocks (ρ w) 0 0 (ρ' w)) (fromBlocks N 0 0 N') := fun e along => by
  obtain ⟨Z, Z', h⟩ := h e along
  obtain ⟨Y, Y', k⟩ := k e along
  refine ⟨fromBlocks Z 0 0 Y, fromBlocks Z' 0 0 Y', by rw [blocks_mul, h.inv, k.inv, fromBlocks_one],
    (h.smooth.and k.smooth).mono fun g p => fromBlocks_one (l := n) (m := m) (α := 𝕜) ▸ p.1.sum p.2, ?_,
    fun φ g j a b => (h.weil_eq φ g j a b).sum (k.weil_eq φ g j a b)⟩
  rw [map_blocks (map_zero _), up_blocks, blocks_mul, h.der_eq, k.der_eq]

theorem Has.tensor (h : Has M ρ N) (k : Has M' ρ' N') :
    Has (fun g => M g ⊗ₖ M' g) (fun w => ρ w ⊗ₖ ρ' w) (N ⊗ₖ 1 + 1 ⊗ₖ N') := fun e along => by
  obtain ⟨Z, Z', h⟩ := h e along
  obtain ⟨Y, Y', k⟩ := k e along
  refine ⟨Z ⊗ₖ Y, Z' ⊗ₖ Y', by rw [← mul_kronecker_mul, h.inv, k.inv, one_kronecker_one],
    (h.smooth.and k.smooth).mono fun g p => one_kronecker_one (α := 𝕜) (m := n) (n := m) ▸ p.1.tensor p.2, ?_,
    fun φ g j a b => (h.weil_eq φ g j a b).tensor (k.weil_eq φ g j a b)⟩
  rw [map_add, mul_add, up_kronecker, up_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, up_one, up_one, mul_one, mul_one, ← h.der_eq, ← k.der_eq]
  exact Matrix.ext fun _ _ => der_mul ..

theorem Has.dual (h : Has M ρ N) (hM : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, M g⁻¹ * M g = 1) (hρ : ∀ w, ρ w * ρ w⁻¹ = 1) :
    Has (fun g => (M g⁻¹)ᵀ) (fun w => (ρ w⁻¹)ᵀ) (-Nᵀ) := fun e along => by
  obtain ⟨Z, Z', h⟩ := h e along
  have inv := mul_eq_one_comm.1 h.inv
  refine ⟨Z'ᵀ, Zᵀ, by rw [← transpose_mul, h.inv, transpose_one],
    (h.smooth.and (ReciprocityAllWeights.LocalGlobalCompatibility.eventually_mem x.k e)).mono fun g p => transpose_one (n := n) (α := 𝕜) ▸ p.1.dual h.inv (hM _ p.2) (mul_one 1), ?_,
    fun φ g j a b => (h.weil_eq φ g j a b).dual h.inv (hM _ (a ▸ mem_gal φ)) (hρ φ)⟩
  have zero : (1 : Matrix n n 𝔹).map (der ℓ) = 0 := by
    rw [← up_one]
    exact Matrix.ext fun a b => der_constant ((constants ℓ).algebraMap_mem _)
  have := der_mul' Z' Z
  rw [inv, zero, h.der_eq, ← mul_assoc, inv, one_mul] at this
  rw [transpose_map, ← transpose_neg, up_transpose, ← transpose_mul, map_neg, ← eq_neg_of_add_eq_zero_left this.symm, mul_assoc, h.inv, mul_one]

theorem Has.reindex (h : Has M ρ N) (ε : n ≃ m) : Has (fun g => reindex ε ε (M g)) (fun w => reindex ε ε (ρ w)) (reindex ε ε N) := fun e along => by
  obtain ⟨Z, Z', h⟩ := h e along
  have one {R : Type} [Zero R] [One R] : Matrix.reindex ε ε (1 : Matrix n n R) = 1 := submatrix_one_equiv ε.symm
  exact ⟨Matrix.reindex ε ε Z, Matrix.reindex ε ε Z', (submatrix_mul_equiv Z Z' ε.symm ε.symm ε.symm).trans (h.inv ▸ one),
    h.smooth.mono fun g p => one (R := 𝕜) ▸ p.reindex ε,
    (congrArg (·.submatrix ε.symm ε.symm) h.der_eq).trans (submatrix_mul_equiv Z (up N) ε.symm ε.symm ε.symm).symm,
    fun φ g j a b => (h.weil_eq φ g j a b).reindex ε⟩

theorem exists_local {s : CharactersWithLocalConditions.G} (eq : y.P = s • x.P) (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) (along' : ∀ z : CharactersWithLocalConditions.Zb, z ∈ y.P ↔ ‖e' z‖ < 1) :
    ∃ γ : GalK ℚ_[ℓ], ∀ g, Periods.restrict e (γ⁻¹ * g * γ) = s⁻¹ * Periods.restrict e' g * s := by
  obtain ⟨d, hd⟩ : ∃ d : CharactersWithLocalConditions.G, ∀ z, e (d z) = e' (s z) := by
    let _ := e.toAlgebra
    exact ⟨(e'.comp (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)).toRatAlgHom.restrictNormal' CharactersWithLocalConditions.Qb,
      (e'.comp (s : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)).toRatAlgHom.restrictNormal_commutes CharactersWithLocalConditions.Qb⟩
  let 𝔓 : FontaineMazurTheory.Local.Parameters.PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, ReciprocityAllWeights.EtaleCohomologyOfVarieties.Change.mem_of_along along⟩
  rw [eq] at along'
  have keeps : d ∈ 𝔓.group := inv_mem_iff.1 <| 𝔓.mem_group_iff.2 fun z => by
    rw [inv_inv]
    refine (along _).trans (.trans ?_ ((along' (s • z)).symm.trans Ideal.smul_mem_pointwise_smul_iff))
    exact iff_of_eq (congrArg (‖·‖ < 1) (hd z))
  obtain ⟨γ, hγ⟩ := Embedding.exists_restrict_eq (𝔓 := 𝔓) ⟨e, rfl, along⟩ ⟨d, keeps⟩
  have conj (z) : e' (s z) = γ (e z) := by rw [← hd, ← Periods.restrict_apply, show Periods.restrict e γ = d from hγ]
  refine ⟨γ, fun g => AlgEquiv.ext fun z => e.injective <| γ.injective ?_⟩
  rw [Periods.restrict_apply, ← conj]
  change γ (γ.symm (g (γ (e z)))) = e' (s (s.symm (Periods.restrict e' g (s z))))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, Periods.restrict_apply, conj]

theorem Basis.move {Z Z'} (h : Basis M ρ N e Z Z') (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) {s : CharactersWithLocalConditions.G} (eq : y.P = s • x.P) (T : GL n 𝕜)
    {L : CharactersWithLocalConditions.G → Matrix n n 𝕜} (hL : ∀ g ∈ CharactersWithLocalConditions.Gal y.k, L g * T.val = T.val * M (s⁻¹ * g * s)) {τ : y.W → Matrix n n 𝕜}
    (hτ : ∀ w : y.W, ∃ w' : x.W, w'.val = s⁻¹ * w * s ∧ τ w = ρ w') : Has L τ N := fun e' along' => by
  obtain ⟨γ, moved⟩ := exists_local eq along along'
  refine ⟨up T.val * Z.map (act γ), Z'.map (act γ) * up T⁻¹.val, ?_,
    (((tendsto_conj γ).eventually h.smooth).and (ReciprocityAllWeights.LocalGlobalCompatibility.eventually_mem y.k e')).mono fun g p => p.1.move (by rw [moved, hL _ p.2]), ?_, fun φ g j a b => ?_⟩
  · rw [mul_assoc, ← mul_assoc (Z.map _), ← map_mul_alg, h.inv, Matrix.map_one _ (map_zero _) (map_one _), one_mul, ← up_mul, Units.mul_inv, up_one]
  · rw [map_up_mul, mul_assoc, ← map_up N (act γ), ← map_mul_alg, ← h.der_eq]
    exact congrArg _ (Matrix.ext fun _ _ => der_act ..)
  · obtain ⟨φ', val, e₁⟩ := hτ φ
    rw [e₁]
    refine (h.weil_eq φ' _ j (by rw [moved, a, val]) fun z => ?_).move (by rw [moved, hL _ (a ▸ mem_gal φ)])
    have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (eq ▸ b (s • z))
    rwa [smul_sub, smul_pow', inv_smul_smul, ← mul_smul, ← mul_smul, show s⁻¹ * φ.val⁻¹ * s = φ'.val⁻¹ by rw [val]; group] at this

theorem Has.iso {r : ℕ} {M L : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) 𝕜} {ρ : x.W → Matrix (Fin r) (Fin r) 𝕜} {N} (h : Has M ρ N)
    (same : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, L g = M g) {U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P 𝕜 r} (hU : IsFontaine x L U) (σ : 𝕜 →+* ℂ) {T : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r}
    (hρ : ∀ w, T.ρ w = (ρ w).map σ) (hN : T.N = N.map σ) : (U.map σ).Iso T := by
  obtain ⟨e, A, p⟩ := exists_isPeriodsOf hU
  obtain ⟨Z, Z', h⟩ := h e p.mem_iff
  have back : Z * (Z' * A) = A := by rw [← mul_assoc, h.inv, one_mul]
  have near : {g | ∀ a b, act g ((Z' * A) a b) = (Z' * A) a b} ∈ 𝓝 1 := (h.smooth.and p.smooth).mono fun g k => by
    have := k.1.compare h.inv (A := A) (b' := 1) (by rw [Acts, weil_zero, up_one, mul_one, ← same _ k.2.1]; exact k.2.2)
    rw [Acts, weil_zero, up_one, mul_one, one_mul] at this
    exact congrFun₂ this
  have action (φ g j a b) := (h.weil_eq φ g j a b).compare h.inv (A := A) (b' := U.ρ φ) (by
    rw [Acts, ← same _ (a ▸ mem_gal φ)]; exact p.weil_eq φ g j a b)
  generalize Z' * A = C at back near action
  subst back
  have const (a b) : C a b ∈ constants ℓ := fixed_le near fun g k => k a b
  have mono : up N * C = C * up U.N := by
    have := p.der_eq
    rw [der_mul', show C.map (der ℓ) = 0 from Matrix.ext fun a b => der_constant (const a b), mul_zero, add_zero, h.der_eq] at this
    simpa only [← mul_assoc, mul_eq_one_comm.1 h.inv, one_mul] using congrArg (Z' * ·) this
  obtain ⟨X, hX⟩ : IsUnit (C.map (value ℓ)) := mulVec_injective_iff_isUnit.1 <| (injective_iff_map_eq_zero (C.map (value ℓ)).mulVecLin).2 fun v zero => by
    obtain ⟨η, mem, val, scalar⟩ := exists_idempotent near
    refine p.free η (fixed_le near mem) val v ?_
    have fix (g) (k : ∀ a b, act g (C a b) = C a b) := congrFun₂ (show (C * up (replicateCol Unit v)).map (act g) = C * up (replicateCol Unit v) by
      rw [map_mul_alg, map_up, show C.map (act g) = C from Matrix.ext k])
    have : η • (C * up (replicateCol Unit v)) = 0 := Matrix.ext fun a b => by
      have k : value ℓ ((C * up (replicateCol Unit v)) a b) = 0 := (congrFun₂ (value_mul_up C (replicateCol Unit v)) a b).trans (congrFun zero a)
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm, scalar ((C * up (replicateCol Unit v)) a b) fun g k => fix g k a b, k, zero_smul]
      rfl
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, this, Matrix.mul_zero]
  have push {a b : Matrix (Fin r) (Fin r) 𝕜} (k : up a * C = C * up b) : X.val.map σ * b.map σ = a.map σ * X.val.map σ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hX, value_comm k]
  refine ⟨GeneralLinearGroup.map σ X, hN ▸ push mono, fun φ => ?_⟩
  obtain ⟨ψ, g, j, or, a, b⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_lift_or p.mem_iff φ
  have k : X.val.map σ * (U.map σ).ρ ψ = T.ρ ψ * X.val.map σ := by
    have := action ψ g j a b
    rw [Acts, show C.map (weil j g) = C from Matrix.ext fun c d => (ReciprocityAllWeights.EtaleCohomologyOfVarieties.isWeil_of_along p.mem_iff a b).constant (const c d)] at this
    exact hρ ψ ▸ push this
  rcases or with rfl | rfl
  · exact k
  · exact (SemiconjBy.units_inv_right_iff (x := (U.map σ).ρ.toHomUnits φ) (y := T.ρ.toHomUnits φ)).1 k

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.PeriodMatrices
