import Gln.Results.AllFields.WeilDeligneOperations.PeriodMatrices

set_option autoImplicit false

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.PeriodMatrices

section
variable {K : Type} [Field K] {n m : ℕ}

theorem exists_left {X : Matrix (Fin n) (Fin m) K} (h : ∀ B : Matrix (Fin m) Unit K, X * B = 0 → B = 0) : ∃ S : Matrix (Fin m) (Fin n) K, S * X = 1 := by
  obtain ⟨g, hg⟩ := (toLin' X).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v z => funext fun a =>
    congrFun₂ (h (replicateCol Unit v) (Matrix.ext fun b _ => congrFun z b)) a ())
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', hg, toLin'_one])⟩

theorem exists_factor {e : Matrix (Fin n) (Fin n) K} (h : e * e = e) : ∃ (d : ℕ) (ι : Matrix (Fin n) (Fin d) K) (π : Matrix (Fin d) (Fin n) K), ι * π = e ∧ π * ι = 1 := by
  let W := LinearMap.range (toLin' e)
  let E := (Module.finBasis K W).equivFun
  refine ⟨_, LinearMap.toMatrix' (W.subtype ∘ₗ E.symm.toLinearMap), LinearMap.toMatrix' (E.toLinearMap ∘ₗ (toLin' e).rangeRestrict),
    toLin'.injective (LinearMap.ext fun v => ?_), toLin'.injective (LinearMap.ext fun v => ?_)⟩ <;> rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
  · exact congrArg Subtype.val (E.symm_apply_apply _)
  · obtain ⟨⟨_, v, rfl⟩, rfl⟩ := E.surjective v
    rw [toLin'_one]
    refine congrArg E (Subtype.ext ((congrArg (fun z : W => toLin' e z.val) (E.symm_apply_apply _)).trans ?_))
    exact (toLin'_mul_apply ..).symm.trans (by rw [h])

theorem eq_top (σ : K ≃+* ℂ) (S : Submodule ℂ (Fin m → ℂ)) (h : ∀ u : Matrix Unit (Fin m) K,
    (∀ B : Matrix (Fin m) (Fin n) K, LinearMap.range (B.map σ.toRingHom).mulVecLin ≤ S → u * B = 0) → u = 0) : S = ⊤ := by
  refine eq_top_iff.2 fun y _ => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S y).1 fun φ mem => ?_
  have sum (y) : φ y = ∑ a, φ (Pi.single a 1) * y a := by
    conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have := h (.of fun _ a => σ.symm (φ (Pi.single a 1))) fun B le => Matrix.ext fun _ b => σ.injective <| by
    have := (Submodule.mem_dualAnnihilator φ).1 mem _ (le ⟨Pi.single b 1, rfl⟩)
    rw [sum, mulVecLin_apply, mulVec_single_one] at this
    simpa [mul_apply] using this
  rw [sum]
  exact Finset.sum_eq_zero fun a _ => by rw [σ.symm.map_eq_zero_iff.1 (congrFun₂ this () a), zero_mul]
end

variable {ℓ : ℕ} [Fact ℓ.Prime] {n m l : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem map_inv' {Z Z' : Matrix n n 𝔹} (inv : Z * Z' = 1) (f : 𝔹 →ₐ[𝕜] 𝔹) : Z.map f * Z'.map f = 1 := by
  rw [← map_mul_alg, inv, Matrix.map_one _ (map_zero f) (map_one f)]

theorem Acts.left {f : 𝔹 →ₐ[𝕜] 𝔹} {a b : Matrix n n 𝕜} {Z Z' : Matrix n n 𝔹} (h : Acts f a Z b) (inv : Z * Z' = 1) : up b * Z'.map f = Z' * up a := by
  have := congrArg (Z' * · * Z'.map f) h
  simp only [mul_assoc, map_inv' inv, mul_one] at this
  rw [this, ← mul_assoc, mul_eq_one_comm.1 inv, one_mul]

omit [DecidableEq n] [DecidableEq m] in
theorem value_comm' {b : Matrix n n 𝕜} {d : Matrix m m 𝕜} {C : Matrix n m 𝔹} (h : up b * C = C * up d) : b * C.map (value ℓ) = C.map (value ℓ) * d := Matrix.ext fun i j => by
  have := congrArg (value ℓ) (congrFun₂ h i j)
  simp only [mul_apply, map_sum, up_apply, mul_comm (C _ _), ← Algebra.smul_def, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm (d _ _)] using this

omit [DecidableEq n] [DecidableEq m] in
theorem exists_eta {ι : Type} [Finite ι] {C : ι → Matrix n m 𝔹} (h : ∀ i a b, C i a b ∈ constants ℓ) :
    ∃ η : 𝔹, value ℓ η = 1 ∧ ∀ i, η • C i = η • up ((C i).map (value ℓ)) := by
  obtain ⟨η, -, val, scalar⟩ := exists_idempotent (s := {g | ∀ i a b, act g (C i a b) = C i a b})
    (eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun b => h i a b)
  exact ⟨η, val, fun i => Matrix.ext fun a b => (mul_comm ..).trans ((scalar _ fun g k => k i a b).trans ((Algebra.smul_def ..).trans (mul_comm ..)))⟩

omit [Fintype n] [DecidableEq n] in
theorem zero_of_eta {η : 𝔹} (val : value ℓ η = 1) {u : Matrix l n 𝕜} (h : η • up u = 0) : u = 0 := Matrix.ext fun a b => by
  have : value ℓ (η * algebraMap _ _ (u a b)) = value ℓ 0 := congrArg (value ℓ) (congrFun₂ h a b)
  rwa [mul_comm, ← Algebra.smul_def, map_smul, val, map_zero, smul_eq_mul, mul_one] at this

variable {x y : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix n n (PadicAlgCl ℓ)} {ρ : x.W → Matrix n n (PadicAlgCl ℓ)} {N : Matrix n n (PadicAlgCl ℓ)}
  {M' : CharactersWithLocalConditions.G → Matrix m m (PadicAlgCl ℓ)} {ρ' : x.W → Matrix m m (PadicAlgCl ℓ)} {N' : Matrix m m (PadicAlgCl ℓ)} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}
  {Z Z' : Matrix n n (PeriodRing ℓ)} {Y Y' : Matrix m m (PeriodRing ℓ)} {P : Matrix n m (PadicAlgCl ℓ)} (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1)
include along

theorem Basis.hom (h : Basis M ρ N e Z Z') (k : Basis M' ρ' N' e Y Y') (comm : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, M g * P = P * M' g) (hρ : ∀ w, ρ w * ρ w⁻¹ = 1) (hρ' : ∀ w, ρ' w⁻¹ * ρ' w = 1) :
    (∀ a b, (Z' * up P * Y) a b ∈ constants ℓ) ∧ N * (Z' * up P * Y).map (value ℓ) = (Z' * up P * Y).map (value ℓ) * N' ∧
      ∀ w, ρ w * (Z' * up P * Y).map (value ℓ) = (Z' * up P * Y).map (value ℓ) * ρ' w := by
  have push {f g b d} (mem : g ∈ CharactersWithLocalConditions.Gal x.k) (p : Acts f (M g) Z b) (q : Acts f (M' g) Y d) : up b * (Z' * up P * Y).map f = Z' * up P * Y * up d := by
    rw [map_mul_alg, map_mul_alg, map_up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p.left h.inv, Matrix.mul_assoc Z', ← up_mul, comm g mem, up_mul, Matrix.mul_assoc _ Y, ← q]
    simp only [Matrix.mul_assoc]
  have back : Z * (Z' * up P * Y) = up P * Y := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc, h.inv, Matrix.one_mul]
  have mono := congrArg (Matrix.map · (der ℓ)) back
  simp only [map_up_mul, k.der_eq] at mono
  rw [← Matrix.mul_assoc (up P), ← back] at mono
  generalize Z' * up P * Y = C at push mono
  have const (a b) : C a b ∈ constants ℓ := ((h.smooth.and k.smooth).and (ReciprocityAllWeights.LocalGlobalCompatibility.eventually_mem x.k e)).mono fun g p => by
    have := push p.2 p.1.1 p.1.2
    rw [weil_zero, up_one, up_one, Matrix.mul_one, Matrix.one_mul] at this
    exact congrFun₂ this a b
  refine ⟨const, value_comm' ?_, fun φ => ?_⟩
  · rw [show (Z * C).map (der ℓ) = Z.map (der ℓ) * C from Matrix.ext fun a b => by
      simp only [map_apply, mul_apply, map_sum, der_mul, der_constant (const _ _), mul_zero, add_zero], h.der_eq] at mono
    simpa only [← Matrix.mul_assoc, mul_eq_one_comm.1 h.inv, Matrix.one_mul] using congrArg (Z' * ·) mono
  obtain ⟨ψ, g, j, or, a, b⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_lift_or along φ
  have := push (a ▸ mem_gal ψ) (h.weil_eq ψ g j a b) (k.weil_eq ψ g j a b)
  rw [show C.map (weil j g) = C from Matrix.ext fun c d => (ReciprocityAllWeights.EtaleCohomologyOfVarieties.isWeil_of_along along a b).constant (const c d)] at this
  replace this := value_comm' this
  rcases or with rfl | rfl
  · exact this
  · rw [← Matrix.mul_one (ρ φ * _), ← hρ' φ, Matrix.mul_assoc, ← Matrix.mul_assoc _ (ρ' φ⁻¹), ← this, Matrix.mul_assoc, ← Matrix.mul_assoc, hρ, Matrix.one_mul]

theorem Basis.restrict (h : Basis M ρ N e Z Z') {s : CharactersWithLocalConditions.G} (eq : y.P = s • x.P) {c : y.W → x.W} (hc : ∀ w, (c w).val = s⁻¹ * w * s) :
    ∃ e' : CharactersWithLocalConditions.Qb →+* 𝕜, (∀ z : CharactersWithLocalConditions.Zb, z ∈ y.P ↔ ‖e' z‖ < 1) ∧ Basis (fun g => M (s⁻¹ * g * s)) (fun w => ρ (c w)) N e' Z Z' := by
  let e' := e.comp ((s⁻¹ : CharactersWithLocalConditions.G) : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)
  have moved (g) : Periods.restrict e g = s⁻¹ * Periods.restrict e' g * s := AlgEquiv.ext fun z => e.injective <|
    (Periods.restrict_apply ..).trans (.trans (congrArg (fun z => g (e z)) (s.symm_apply_apply z).symm) (Periods.restrict_apply e' g (s z)).symm)
  refine ⟨e', fun z => eq ▸ Ideal.mem_pointwise_smul_iff_inv_smul_mem.trans (along _), h.inv, h.smooth.mono fun g p => moved g ▸ p, h.der_eq, fun φ g j a b => ?_⟩
  rw [← moved]
  refine h.weil_eq _ g j (by rw [moved, a, hc]) fun z => ?_
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (eq ▸ b (s • z))
  rwa [smul_sub, smul_pow', inv_smul_smul, ← mul_smul, ← mul_smul, show s⁻¹ * φ.val⁻¹ * s = (c φ).val⁻¹ by rw [hc]; group] at this

theorem exists_shift {ι : Type} [Finite ι] (φ : ι → x.W) : ∃ Φ : x.W, ∀ i, ∃ (g : GalK ℚ_[ℓ]) (j : ℕ),
    Periods.restrict e g = (Φ * φ i : x.W) ∧ ∀ z : CharactersWithLocalConditions.Zb, (Φ * φ i).val⁻¹ • z - z ^ ℓ ^ j ∈ x.P := by
  have := x.max
  cases isEmpty_or_nonempty ι
  · exact ⟨1, isEmptyElim⟩
  obtain ⟨J, iff, -⟩ := WeilGroup.exists_degree x (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Change.mem_of_along along)
  obtain ⟨a, max⟩ := Finite.exists_max fun i => WeilDeligneTheory.deg x.k x.P (φ i)
  refine ⟨(φ a)⁻¹, fun i => (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Change.exists_lift along _).imp fun g p => ⟨_, p.1, (iff _ _).2 ⟨?_, rfl⟩⟩⟩
  have neg : WeilDeligneTheory.deg x.k x.P (φ a)⁻¹.val = _ := WeilDeligneTheory.deg_inv (φ a).2
  have add : WeilDeligneTheory.deg x.k x.P ((φ a)⁻¹ * φ i).val = _ := WeilDeligneTheory.deg_mul (φ a)⁻¹.2 (φ i).2
  have := max i
  omega

theorem Basis.span (h : Basis M ρ N e Z Z') (hM : ∀ g ∈ CharactersWithLocalConditions.Gal x.k, ∀ g' ∈ CharactersWithLocalConditions.Gal x.k, M (g * g') = M g * M g') (one : M 1 = 1) {P : n → Matrix n m 𝕜} {Y Y' : n → Matrix m m 𝔹}
    (inv : ∀ i, Y i * Y' i = 1) (const : ∀ i a b, (Z' * up (P i) * Y i) a b ∈ constants ℓ) {φ : n → x.W} {B : n → Matrix m m 𝕜} {q : n → m}
    (span : ∀ i a, (M (φ i) * P i * B i) a (q i) = (1 : Matrix n n 𝕜) a i) {u : Matrix l n 𝕜} (zero : ∀ i w, u * (ρ w * (Z' * up (P i) * Y i).map (value ℓ)) = 0) : u = 0 := by
  obtain ⟨η, val, scalar⟩ := exists_eta const
  obtain ⟨Φ, lift⟩ := exists_shift along φ
  have key : η • (up u * Z' * up (M Φ)) = 0 := Matrix.ext fun a i => by
    obtain ⟨g, j, p, d⟩ := lift i
    have left := (h.weil_eq _ g j p d).left h.inv
    have fix : (Z' * up (P i) * Y i).map (weil j g) = Z' * up (P i) * Y i := Matrix.ext fun c b => (ReciprocityAllWeights.EtaleCohomologyOfVarieties.isWeil_of_along along p d).constant (const i c b)
    have z : η • (up u * (up (ρ (Φ * φ i)) * (Z' * up (P i) * Y i))) = 0 := by
      rw [← Matrix.mul_smul, ← Matrix.mul_smul, scalar, Matrix.mul_smul, Matrix.mul_smul, ← up_mul, ← up_mul, zero, map_zero, smul_zero]
    rw [← fix, map_mul_alg, map_mul_alg, map_up, ← Matrix.mul_assoc (up (ρ _)), ← Matrix.mul_assoc (up (ρ _)), left, p, Subgroup.coe_mul, hM _ (mem_gal _) _ (mem_gal _), up_mul] at z
    have z' : η • (up u * Z' * up (M Φ)) * up (M (φ i) * P i * B i) = 0 := by
      have := congrArg (· * (Y' i).map (weil j g)) z
      simp only [Matrix.smul_mul, Matrix.mul_assoc, map_inv' (inv i), Matrix.mul_one, Matrix.zero_mul] at this
      simpa only [Matrix.smul_mul, Matrix.mul_assoc, Matrix.zero_mul, up_mul] using congrArg (· * up (B i)) this
    refine .trans ?_ (congrFun₂ z' a (q i))
    generalize η • (up u * Z' * up (M Φ)) = D
    simp [mul_apply (M := D), up_apply, span, one_apply, apply_ite (algebraMap 𝕜 𝔹)]
  refine zero_of_eta val ?_
  have := congrArg (· * up (M Φ.val⁻¹) * Z) key
  simp only [Matrix.smul_mul, Matrix.zero_mul] at this
  rwa [Matrix.mul_assoc _ (up _) (up _), ← up_mul, ← hM _ (mem_gal _) _ (inv_mem (mem_gal _)), mul_inv_cancel, one, up_one, Matrix.mul_one, Matrix.mul_assoc, mul_eq_one_comm.1 h.inv, Matrix.mul_one] at this

omit along in
theorem exists_left_value {n m : ℕ} {Z Z' : Matrix (Fin n) (Fin n) 𝔹} {Y Y' : Matrix (Fin m) (Fin m) 𝔹} {P : Matrix (Fin n) (Fin m) 𝕜} {P' : Matrix (Fin m) (Fin n) 𝕜} (h : Z * Z' = 1) (k : Y * Y' = 1) (inv : P' * P = 1)
    (const : ∀ a b, (Z' * up P * Y) a b ∈ constants ℓ) : ∃ S : Matrix (Fin m) (Fin n) 𝕜, S * (Z' * up P * Y).map (value ℓ) = 1 := exists_left fun B zero => by
  obtain ⟨η, val, scalar⟩ := exists_eta (C := fun _ : Unit => Z' * up P * Y) fun _ => const
  refine zero_of_eta val ?_
  have one : Y' * up P' * Z * (Z' * up P * Y) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc Z', ← Matrix.mul_assoc Z, h, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (up P'), ← up_mul, inv, up_one, Matrix.one_mul, mul_eq_one_comm.1 k]
  rw [← Matrix.one_mul (up B), ← one, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul, scalar (), Matrix.smul_mul, ← up_mul, zero, map_zero, smul_zero, Matrix.mul_zero]

omit along in
theorem exists_right_value {n m : ℕ} {Z Z' : Matrix (Fin n) (Fin n) 𝔹} {Y Y' : Matrix (Fin m) (Fin m) 𝔹} {P : Matrix (Fin n) (Fin m) 𝕜} {P' : Matrix (Fin m) (Fin n) 𝕜} (h : Z * Z' = 1) (k : Y * Y' = 1) (inv : P * P' = 1)
    (const : ∀ a b, (Z' * up P * Y) a b ∈ constants ℓ) : ∃ S : Matrix (Fin m) (Fin n) 𝕜, (Z' * up P * Y).map (value ℓ) * S = 1 := by
  have eq : Yᵀ * up Pᵀ * Z'ᵀ = (Z' * up P * Y)ᵀ := by rw [transpose_mul, transpose_mul, up_transpose, Matrix.mul_assoc]
  obtain ⟨S, hS⟩ := exists_left_value (Z := Y'ᵀ) (Z' := Yᵀ) (Y := Z'ᵀ) (Y' := Zᵀ) (P := Pᵀ) (P' := P'ᵀ) (by rw [← transpose_mul, k, transpose_one])
    (by rw [← transpose_mul, h, transpose_one]) (by rw [← transpose_mul, inv, transpose_one]) fun a b => eq ▸ const b a
  refine ⟨Sᵀ, transpose_injective ?_⟩
  rwa [transpose_mul, transpose_transpose, transpose_one, ← transpose_map, ← eq]

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.PeriodMatrices
