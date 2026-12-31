import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open TensorProduct Matrix

namespace GlobalDeRham

variable {k B : Type} [CommRing k] [CommRing B] [Algebra k B] {G G' W W' : Type} [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']

def invariantSpan (T : G → (B →ₐ[k] B) → Prop) (a : G → W →ₗ[k] W) : Submodule B (B ⊗[k] W) :=
  Submodule.span B {d | ∀ σ φ, T σ φ → TensorProduct.map φ.toLinearMap (a σ) d = d}

def admissibleVectors (T : G → (B →ₐ[k] B) → Prop) (a : G → W →ₗ[k] W) : Submodule k W :=
  ((invariantSpan T a).restrictScalars k).comap (TensorProduct.mk k B W 1)

variable {T : G → (B →ₐ[k] B) → Prop} {a : G → W →ₗ[k] W} {T' : G' → (B →ₐ[k] B) → Prop} {a' : G' → W' →ₗ[k] W'}

theorem mem_admissibleVectors {x : W} : x ∈ admissibleVectors T a ↔ (1 : B) ⊗ₜ[k] x ∈ invariantSpan T a := Iff.rfl

theorem invariantSpan_eq_top (h : ∀ x, x ∈ admissibleVectors T a) : invariantSpan T a = ⊤ := by
  refine eq_top_iff.2 fun d _ => ?_
  induction d with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul b x =>
    have := (invariantSpan T a).smul_mem b (mem_admissibleVectors.1 (h x))
    rwa [smul_tmul', smul_eq_mul, mul_one] at this

theorem map_mem_admissibleVectors (f : W →ₗ[k] W')
    (hf : ∀ σ' φ, T' σ' φ → ∃ σ, T σ φ ∧ ∀ x, f (a σ x) = a' σ' (f x)) {x : W} (hx : x ∈ admissibleVectors T a) :
    f x ∈ admissibleVectors T' a' := by
  have le : invariantSpan T a ≤ (invariantSpan T' a').comap (f.baseChange B) := by
    refine Submodule.span_le.2 fun d hd => Submodule.subset_span fun σ' φ h => ?_
    obtain ⟨σ, hσ, eq⟩ := hf σ' φ h
    have comm (z : B ⊗[k] W) : TensorProduct.map φ.toLinearMap (a' σ') (f.baseChange B z) =
        f.baseChange B (TensorProduct.map φ.toLinearMap (a σ) z) := by
      induction z with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b x => simp [eq]
    rw [comm, hd σ φ hσ]
  exact le hx

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mem_admissibleVectors_of_matrix (u : n → W) {M N : Matrix n n B} (one : M * N = 1)
    (h : ∀ σ φ, T σ φ → ∃ C : Matrix n n k, (∀ c, a σ (u c) = ∑ i, C i c • u i) ∧
      C.map (algebraMap k B) * M.map φ = M) (i : n) : u i ∈ admissibleVectors T a := by
  have mem (j : n) : ∑ c, M c j ⊗ₜ[k] u c ∈ invariantSpan T a := Submodule.subset_span fun σ φ hσ => by
    obtain ⟨C, hC, eq⟩ := h σ φ hσ
    simp only [map_sum, map_tmul, hC, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_rhs => rw [← eq]
    simp only [Matrix.mul_apply, Matrix.map_apply, sum_tmul, ← smul_tmul, Algebra.smul_def, AlgHom.toLinearMap_apply]
  have eq : (1 : B) ⊗ₜ[k] u i = ∑ j, N j i • ∑ c, M c j ⊗ₜ[k] u c := by
    simp only [Finset.smul_sum, smul_tmul', smul_eq_mul]
    rw [Finset.sum_comm]
    have entry (c : n) : ∑ j, N j i * M c j = (1 : Matrix n n B) c i := by
      rw [← one, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm ..
    simp only [← sum_tmul, entry]
    rw [Fintype.sum_eq_single i fun c ne => by simp [ne], Matrix.one_apply_eq]
  rw [mem_admissibleVectors, eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem j)

variable {O : Type} [CommRing O] [Algebra O k]

variable (T) in
def HasPeriodMatrix (C : G → Matrix n n O) : Prop := ∃ M N : Matrix n n B, M * N = 1 ∧
  ∀ σ φ, T σ φ → (C σ).map (fun c => algebraMap k B (algebraMap O k c)) * M.map φ = M

theorem mem_admissibleVectors_of_leftMul [Module O W] [IsScalarTower O k W] {A : Type} [Ring A] [Algebra O A]
    (b : Module.Basis n O A) {R : G → A} (h : HasPeriodMatrix T fun σ => Algebra.leftMulMatrix b (R σ))
    (f : A →ₗ[O] W) (hf : ∀ σ X, a σ (f X) = f (R σ * X)) (X : A) : f X ∈ admissibleVectors T a := by
  obtain ⟨M, N, one, h⟩ := h
  have sum (Y : A) : f Y = ∑ i, algebraMap O k (b.repr Y i) • f (b i) := by
    conv_lhs => rw [← b.sum_repr Y]
    simp only [map_sum, map_smul, algebraMap_smul]
  rw [sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  refine mem_admissibleVectors_of_matrix (fun i => f (b i)) one (fun σ φ hσ =>
    ⟨(Algebra.leftMulMatrix b (R σ)).map (algebraMap O k), fun c => ?_, h σ φ hσ⟩) i
  rw [hf, sum]
  simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]

theorem mem_admissibleVectors_of_form {K Λ m : Type} [CommRing K] [Algebra k K] [Algebra O K] [IsScalarTower O k K]
    [CommRing Λ] [Algebra O Λ] [Fintype m] [DecidableEq m] (ι : Λ →+* K) 
    (compat : ∀ c : O, ι (algebraMap O Λ c) = algebraMap O K c)
    (b : Module.Basis n O (Matrix m m Λ)) {R : G → Matrix m m Λ} {ρ : G → Matrix m m K} {P : GL m K}
    (conj : ∀ σ, (R σ).map ι = P.val * ρ σ * P⁻¹.val)
    (h : HasPeriodMatrix T fun σ => Algebra.leftMulMatrix b (R σ)) (x : m → K) :
    x ∈ admissibleVectors T fun σ => (ρ σ).mulVecLin.restrictScalars k := by
  have hι (c : O) (y : Λ) : ι (c • y) = c • ι y := by simp only [Algebra.smul_def, map_mul, compat]
  let f : Matrix m m Λ →ₗ[O] m → K :=
    { toFun X := (P⁻¹.val * X.map ι * P.val) *ᵥ x
      map_add' X Y := by rw [Matrix.map_add _ (map_add ι), mul_add, add_mul, add_mulVec]
      map_smul' c X := by
        rw [Matrix.map_smul _ c (hι c), Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, RingHom.id_apply] }
  have hf (X) : f X = (P⁻¹.val * X.map ι * P.val) *ᵥ x := rfl
  have one : f 1 = x := by rw [hf, Matrix.map_one _ (map_zero ι) (map_one ι), mul_one, Units.inv_mul, one_mulVec]
  rw [← one]
  refine mem_admissibleVectors_of_leftMul b h f (fun σ X => ?_) 1
  rw [hf, hf, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_mulVec, Matrix.map_mul, conj]
  simp only [← mul_assoc, Units.inv_mul, one_mul]

section Padic

variable {ℓ : ℕ} [Fact ℓ.Prime] {D : Type} [CommRing D] [Algebra ℚ_[ℓ] D] {Γ : Type} [Group Γ]
  {S : Γ → (D →ₐ[ℚ_[ℓ]] D) → Prop}

theorem mem_admissibleVectors_of_basis {V Λ m : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V] [Module ℚ_[ℓ] V]
    [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) V] [CommRing Λ] [Algebra ℤ_[ℓ] Λ] [Fintype m] [DecidableEq m]
    (ρ : Representation (PadicAlgCl ℓ) Γ V) (v : Module.Basis m (PadicAlgCl ℓ) V) (ι : Λ →+* PadicAlgCl ℓ)
    (compat : ∀ c : ℤ_[ℓ], ι (algebraMap _ _ c) = algebraMap _ _ c) (b : Module.Basis n ℤ_[ℓ] (Matrix m m Λ))
    {R : Γ → Matrix m m Λ} {P : GL m (PadicAlgCl ℓ)}
    (conj : ∀ σ, (R σ).map ι = P.val * LinearMap.toMatrix v v (ρ σ) * P⁻¹.val)
    (h : HasPeriodMatrix S fun σ => Algebra.leftMulMatrix b (R σ)) (x : V) :
    x ∈ admissibleVectors S fun σ => (ρ σ).restrictScalars ℚ_[ℓ] := by
  obtain ⟨y, rfl⟩ := v.equivFun.symm.surjective x
  refine map_mem_admissibleVectors (v.equivFun.symm.toLinearMap.restrictScalars ℚ_[ℓ]) (fun σ φ hσ => ⟨σ, hσ, fun z => ?_⟩)
    (mem_admissibleVectors_of_form ι compat b conj h y)
  obtain ⟨z, rfl⟩ := v.equivFun.surjective z
  have : LinearMap.toMatrix v v (ρ σ) *ᵥ v.equivFun z = v.equivFun (ρ σ z) := LinearMap.toMatrix_mulVec_repr ..
  simp only [LinearMap.restrictScalars_apply, mulVecLin_apply, this, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem span_invariants_eq_top {r : ℕ} {Δ : Type} (ρ : Γ →* GL (Fin r) (PadicAlgCl ℓ)) (p : Δ → Γ → Prop)
    (q : Δ → (D →ₐ[ℚ_[ℓ]] D) → Prop) (hS : ∀ g σ φ, p g σ → q g φ → S σ φ)
    (h : ∀ x, x ∈ admissibleVectors S fun σ => (((Units.coeHom _).comp ρ) σ).mulVecLin.restrictScalars ℚ_[ℓ]) :
    Submodule.span D {d : D ⊗[ℚ_[ℓ]] (Fin r → PadicAlgCl ℓ) | ∀ (g : Δ) (σ : Γ) (φ : D →ₐ[ℚ_[ℓ]] D), p g σ → q g φ →
      TensorProduct.map φ.toLinearMap ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d} = ⊤ :=
  top_unique <| (invariantSpan_eq_top h).ge.trans <|
    Submodule.span_mono fun _ hd g σ φ hp hq => hd σ φ (hS g σ φ hp hq)

end Padic

end GlobalDeRham
