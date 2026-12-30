import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half

variable {σ : Scale}

theorem kills_extend {F F' : Type} [NontriviallyNormedField F] [CompleteSpace F] [NormedField F'] [NormedAlgebra F F'] [FiniteDimensional F F']
    {ι α β : σ → Type} [∀ i, Fintype (ι i)] {a : ∀ i, Matrix (α i) (ι i) F} {b : ∀ i, Matrix (β i) (ι i) F}
    (h : ∀ x, Moderate x → Kills a x → Kills b x) {x : ∀ i, ι i → F'} (m : Moderate x) (k : Kills (fun i => (a i).map (algebraMap F F')) x) :
    Kills (fun i => (b i).map (algebraMap F F')) x := by
  have le (f : F' →ₗ[F] F) {γ : σ → Type} (y : ∀ i, γ i → F') :
      ∀ᶠ i in σ.𝒰, ∀ r > 0, (∀ u, ‖y i u‖ ≤ r) → ∀ u, ‖f (y i u)‖ ≤ Real.exp (1 * σ.N i) * r := by
    filter_upwards [(Real.tendsto_exp_atTop.comp σ.tendsto_cast).eventually_ge_atTop ‖f.toContinuousLinearMap‖] with i l r _ k u
    exact f.toContinuousLinearMap.le_of_opNorm_le_of_le (by simpa using l) (k u)
  have eq (f : F' →ₗ[F] F) {i} {γ : Type} (c : Matrix γ (ι i) F) (u) : f ((c.map (algebraMap F F')).mulVec (x i) u) = c.mulVec (fun v => f (x i v)) u := by
    simp [Matrix.mulVec, dotProduct, ← Algebra.smul_def]
  have n (f : F' →ₗ[F] F) : Kills b fun i v => f (x i v) :=
    h _ (m.mono 1 (le f x)) ((Null.mono k 1 (le f _)).congr (.of_forall fun i => funext (eq f _)))
  let e := Module.finBasis F F'
  have s (t : Finset (Fin (Module.finrank F F'))) : Adic.Null fun i u => ∑ j ∈ t, e.coord j (((b i).map (algebraMap F F')).mulVec (x i) u) • e j := by
    induction t using Finset.cons_induction with
    | empty => exact Null.zero
    | cons j t _ ih =>
      simp only [Finset.sum_cons]
      refine Null.add (Null.mono (n (e.coord j)) 1 ?_) ih
      filter_upwards [(Real.tendsto_exp_atTop.comp σ.tendsto_cast).eventually_ge_atTop ‖e j‖] with i l r _ k u
      grw [norm_smul, eq, k, l]; simp [mul_comm]
  simpa [Kills] using s .univ

variable [Datum] {m : σ → ℕ} {w : ℝ}

section
variable {F F' : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] (φ : F →ₐ[ℚ_[ℓ]] F')

theorem kills_map [FiniteDimensional ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] F'] (n : ∀ x, ‖φ x‖ = ‖x‖)
    {ι α β : σ → Type} [∀ i, Fintype (ι i)] {a : ∀ i, Matrix (α i) (ι i) F} {b : ∀ i, Matrix (β i) (ι i) F}
    (h : ∀ x, Moderate x → Kills a x → Kills b x) {x : ∀ i, ι i → F'} (m : Moderate x) (k : Kills (fun i => (a i).map φ) x) :
    Kills (fun i => (b i).map φ) x := by
  let _ : NormedAlgebra F F' := { φ.toRingHom.toAlgebra with norm_smul_le c y := ((norm_mul (φ c) y).trans (by rw [n])).le }
  have : IsScalarTower ℚ_[ℓ] F F' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have := FiniteDimensional.complete ℚ_[ℓ] F
  have := FiniteDimensional.right ℚ_[ℓ] F F'
  exact kills_extend h m k

theorem jetRows_map (z ζ : Fin 3 → F) (s) :
    jetRows (fun j => φ (z j)) (fun j => φ (ζ j)) m w s = fun i => (jetRows z ζ m w s i).map φ := by
  ext i p k
  refine .trans ?_ (MvPolynomial.coeff_map (φ : F →+* F') ..)
  rw [map_shifted, map_binom₃]
  exact congrArg (fun v => (shifted v _).coeff _) (funext fun j => by simp [site_apply, map_dot])

end

variable {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {𝕜 𝕜' : Coef} {z ζ : Fin 3 → 𝕜.field} {z' ζ' : Fin 3 → 𝕜'.field}

omit [Complete K] in
theorem top_coef {ι : σ → Type} (R : Chart ι) (𝕜 𝕜' : Coef) : (adic K 𝕜).top R = (adic K 𝕜').top R := by classical rw [adic_top, adic_top]

private theorem kernel_inclusion (R : Chart (Idx m w)) (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) (l : 𝕜.field ≤ 𝕜'.field)
    (A : Addr → ℝ) : kernel (adic K 𝕜) z R ζ A =
      kernel (adic K 𝕜') (fun j => IntermediateField.inclusion l (z j)) R (fun j => IntermediateField.inclusion l (ζ j)) A := by
  obtain ⟨b, k, e⟩ := isCond_kills (bounded_jetRows (ζ := ζ) (w := w) (s := fun i => jetsOf (m i) (σ.N i) A) hz hm fun _ _ h => h.1)
  have k' : Bounded fun i => (b i).map (IntermediateField.inclusion l) := k
  rw [kernel, kernel, vanishes_eq_kills, vanishes_eq_kills, jetRows_map, ker_congr _ _ e]
  trans (adic K 𝕜').ker R (Kills fun i => (b i).map (IntermediateField.inclusion l))
  · rw [ker_kills _ _ k, ker_kills _ _ k', top_coef R 𝕜 𝕜', adic_op, adic_op]; rfl
  · exact ker_congr _ _ fun x h => ⟨kills_map _ (fun _ => rfl) (fun x h => (e x h).2) h, kills_map _ (fun _ => rfl) (fun x h => (e x h).1) h⟩

theorem kernel_coef (R : Chart (Idx m w)) (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) (e : ∀ j, (z j : Cl) = z' j)
    (e' : ∀ j, (ζ j : Cl) = ζ' j) (A : Addr → ℝ) : kernel (adic K 𝕜) z R ζ A = kernel (adic K 𝕜') z' R ζ' A := by
  have hz' : LinearIndependent ℚ_[ℓ] z' := .of_comp 𝕜'.field.val.toLinearMap <| by
    convert hz.map_injOn 𝕜.field.val.toLinearMap Subtype.val_injective.injOn using 1; exact (funext e).symm
  rw [kernel_inclusion (𝕜' := 𝕜 ⊔ 𝕜') R hz hm le_sup_left, kernel_inclusion (𝕜' := 𝕜 ⊔ 𝕜') R hz' hm le_sup_right]
  exact congrArg₂ (fun z ζ => kernel _ z R ζ A) (funext fun j => Subtype.ext (e j)) (funext fun j => Subtype.ext (e' j))

theorem countAt_coef {J : Type*} {μ : J → Mark 𝕜.field K} {ν : J → Mark 𝕜'.field K} (s : Set J) (hz : LinearIndependent ℚ_[ℓ] z)
    (hm : σ.Poly fun i => ℓ ^ m i) (e : ∀ j, (z j : Cl) = z' j)
    (h : ∀ a ∈ s, (∀ j, ((μ a).shift j : Cl) = (ν a).shift j) ∧ (μ a).thick = (ν a).thick ∧ (μ a).sub = (ν a).sub) :
    countAt (adic K 𝕜) z m w (μ '' s) = countAt (adic K 𝕜') z' m w (ν '' s) := by
  have a (R : Chart (Idx m w)) : sol (adic K 𝕜) z R (μ '' s) = sol (adic K 𝕜') z' R (ν '' s) := by
    rw [sol, sol, iInf_image, iInf_image, top_coef R 𝕜 𝕜']
    exact congrArg _ (iInf_congr fun a => iInf_congr fun k => by rw [kernel_coef R hz hm e (h a k).1, (h a k).2.1, (h a k).2.2])
  have b (S) : (∀ x ∈ μ '' s, On S x.sub) ↔ ∀ x ∈ ν '' s, On S x.sub := by
    rw [Set.forall_mem_image, Set.forall_mem_image]; exact forall₂_congr fun a k => by rw [(h a k).2.2]
  simp only [countAt, a, b, top_coef (K := K) _ 𝕜 𝕜']

theorem count_coef {J : Type*} {μ : J → Mark 𝕜.field K} {ν : J → Mark 𝕜'.field K} (s : Set J) (hz : LinearIndependent ℚ_[ℓ] z)
    (e : ∀ j, (z j : Cl) = z' j) (h : ∀ a ∈ s, (∀ j, ((μ a).shift j : Cl) = (ν a).shift j) ∧ (μ a).thick = (ν a).thick ∧ (μ a).sub = (ν a).sub) :
    count (adic K 𝕜) z w (μ '' s) = count (adic K 𝕜') z' w (ν '' s) := countAt_coef s hz (isLevel_stdLevel σ).poly e h

end SteinbergRankThree.Coordinates
