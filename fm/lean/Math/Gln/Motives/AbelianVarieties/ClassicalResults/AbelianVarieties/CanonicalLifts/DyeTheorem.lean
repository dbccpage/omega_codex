import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex)
open ComplexMultiplication (Mx)

theorem exists_fixed_quadratic {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (q₀ : V → ZMod 2) (B : V → V → ZMod 2)
    (f : V →ₗ[ZMod 2] V) (hq : ∀ a b, q₀ (a + b) = q₀ a + q₀ b + B a b) (hf : ∀ a b, B (f a) (f b) = B a b) :
    ∃ q : V → ZMod 2, (∀ a b, q (a + b) = q a + q b + B a b) ∧ ∀ a, q (f a) = q a := by
  let d : V →+ ZMod 2 := AddMonoidHom.mk' (fun a => q₀ (f a) - q₀ a) fun a b => by
    rw [map_add, hq, hq, hf]; ring
  have mem : d.toZModLinearMap 2 ∈ (LinearMap.ker (f - 1)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro a ha
    have : f a = a := sub_eq_zero.1 (LinearMap.mem_ker.1 ha)
    show q₀ (f a) - q₀ a = 0
    rw [this, sub_self]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at mem
  obtain ⟨l, hl⟩ := mem
  refine ⟨fun a => q₀ a - l a, fun a b => by simp only [hq, map_add]; ring, fun a => ?_⟩
  have : l (f a - a) = q₀ (f a) - q₀ a := LinearMap.congr_fun hl a
  rw [map_sub] at this
  linear_combination -this

theorem exists_sub_transpose {g : ℕ} {ψ : Mx g ℤ} (h : ψᵀ = -ψ) : ∃ A : Mx g ℤ, ψ = A - Aᵀ := by
  let e := Fintype.equivFin (HomologyBasisIndex g)
  refine ⟨of fun i k => if e i < e k then ψ i k else 0, ?_⟩
  ext i k
  have h1 : ψ k i = -ψ i k := congrFun (congrFun h i) k
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply]
  rcases lt_trichotomy (e i) (e k) with l | l | l
  · rw [ite_eq_left l, ite_eq_right l.not_gt, sub_zero]
  · obtain rfl := e.injective l
    omega
  · rw [ite_eq_left l, ite_eq_right l.not_gt, h1, zero_sub, neg_neg]

theorem dyeFixedQuadraticForm_holds : DyeFixedQuadraticForm := by
  intro g p F ψ hp alt _ hF
  obtain ⟨A, hA⟩ := exists_sub_transpose alt
  let φ := Int.castRingHom (ZMod 2)
  have two : (2 : ZMod 2) = 0 := rfl
  have h1 : ψ.map φ = A.map φ - (A.map φ)ᵀ := by
    rw [hA]
    ext i k
    simp
  have h2 : (F.map φ)ᵀ * ψ.map φ * F.map φ = ψ.map φ := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hF]
    obtain ⟨m, rfl⟩ := hp
    ext i k
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, map_nsmul, nsmul_eq_mul]
    push_cast
    rw [two, zero_mul, zero_add, one_mul]
  obtain ⟨q, hq, hf⟩ := exists_fixed_quadratic (fun a => a ⬝ᵥ A.map φ *ᵥ a) (fun a b => a ⬝ᵥ ψ.map φ *ᵥ b) (F.map φ).mulVecLin
    (fun a b => by
      have : a ⬝ᵥ (A.map φ)ᵀ *ᵥ b = b ⬝ᵥ A.map φ *ᵥ a := by
        rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
      simp only [h1, Matrix.mulVec_add, Matrix.sub_mulVec, dotProduct_add, add_dotProduct, dotProduct_sub, this]
      linear_combination (b ⬝ᵥ A.map φ *ᵥ a) * two)
    (fun a b => by
      simp only [Matrix.mulVecLin_apply]
      conv_rhs => rw [← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose])
  have mv (M : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) : φ ∘ (M *ᵥ a) = M.map φ *ᵥ (φ ∘ a) := funext fun i => RingHom.map_mulVec φ M a i
  refine ⟨fun a => q (φ ∘ a), fun a b => ?_, fun a => ?_⟩
  · have : φ ∘ (a + b) = φ ∘ a + φ ∘ b := funext fun i => map_add φ _ _
    simp only [this, hq, ← mv]
    rw [← RingHom.map_dotProduct]
    rfl
  · simp only [mv]
    exact hf _

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
