import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Basic
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Same HaveSameReduction Near intMat Family IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem Ample Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

attribute [local instance] MvPolynomial.gradedAlgebra

namespace WeilPairingConjugationIsometry

theorem value_unique {B : AV ℂ} {𝓛 : B.X.left.Modules} (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {n : ℕ} (hn : 0 < n) {x y : B.Pt} (hx : x ^ n = 1)
    (hy : y ^ n = 1) {c c' : ℂ} (h : RiemannForm.IsLevelPairingValue B.X.hom (law B.X) 𝓛 n (homAsPoint x) (homAsPoint y) c)
    (h' : RiemannForm.IsLevelPairingValue B.X.hom (law B.X) 𝓛 n (homAsPoint x) (homAsPoint y) c') : c = c' := by
  obtain ⟨hA, hc, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 ℂ B
  exact (RiemannForm.existsUnique_isLevelPairingValue ℂ B.X.hom (law B.X) hc hA 𝓛 h𝓛 n (Nat.cast_ne_zero.2 hn.ne') _ _
    ((MainClauses.AbelianCuspForms.WeilPairingPoints.nsmul_pt hc x n).2 hx) ((MainClauses.AbelianCuspForms.WeilPairingPoints.nsmul_pt hc y n).2 hy)).unique h h'

theorem value_map (hW : WeilPairingValuePasses) {R : Type} [CommRing R] {𝒳 : AbelianScheme R} {𝓛 : 𝒳.X.left.Modules} (hc : IsCommMonObj 𝒳.X)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {φ : R →+* ℂ} (τ : ℂ →+* ℂ) (F : Fibre 𝒳 φ) (F' : Fibre 𝒳 (τ.comp φ))
    (hF : Scheme.Modules.IsInvertible (F.pull 𝓛)) {n : ℕ} (hn : 0 < n) {x y : F.B.Pt} {x' y' : F'.B.Pt} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (ex : F'.pt x' = sp τ ≫ F.pt x) (ey : F'.pt y' = sp τ ≫ F.pt y) {c : ℂ}
    (h : RiemannForm.IsLevelPairingValue F.B.X.hom (law F.B.X) (F.pull 𝓛) n (homAsPoint x) (homAsPoint y) c) :
    RiemannForm.IsLevelPairingValue F'.B.X.hom (law F'.B.X) (F'.pull 𝓛) n (homAsPoint x') (homAsPoint y') (τ c) := by
  obtain ⟨e, he⟩ := (MainClauses.AbelianCuspForms.base_hom R ℂ φ 𝒳.X 𝒳.X F.B.X F.B.X F.pr F.pr F.isBase F.isBase).1 ℂ (algebraMap ℂ ℂ)
  have tor {z : F.B.Pt} (hz : z ^ n = 1) : e z ^ n = 1 := (map_pow e z n).symm.trans ((congrArg e hz).trans (map_one e))
  obtain ⟨c₀, H⟩ := hW R ℂ 𝒳 𝓛 ((algebraMap ℂ ℂ).comp φ) n (e x) (e y) hc h𝓛 (tor hx) (tor hy)
  have hid : sp (RingHom.id ℂ) = 𝟙 _ := Spec.map_id _
  have e₀ (z : F.B.Pt) : F.pt z = sp (RingHom.id ℂ) ≫ (e z).left := by
    rw [hid]
    exact (he z).symm.trans (Category.id_comp _).symm
  have h₀ : c₀ = c := value_unique hF hn hx hy (H ℂ (RingHom.id ℂ) φ F x y rfl (e₀ x) (e₀ y)) h
  subst h₀
  exact H ℂ τ (τ.comp φ) F' x' y' rfl (ex.trans (congrArg (sp τ ≫ ·) (he x).symm)) (ey.trans (congrArg (sp τ ≫ ·) (he y).symm))

theorem torsion {B : AV ℂ} {g : ℕ} (u : Unif B g) {n : ℕ} (hn : 0 < n) (a : HomologyBasisIndex g → ℤ) : u.e (.ofAdd (u.period fun i => a i / n)) ^ n = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker]
  refine fun i => ⟨a i, ?_⟩
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [Pi.smul_apply, nsmul_eq_mul]
  field_simp

theorem add_eq_zero_of_exp {A B : ℤ} (h : ∀ n : ℕ, 0 < n →
    Complex.exp (2 * Real.pi * Complex.I * B / n) = conj (Complex.exp (2 * Real.pi * Complex.I * A / n))) : A + B = 0 := by
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (((A + B).natAbs + 1 : ℕ) : ℤ)) ?_ (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  generalize hn : (A + B).natAbs + 1 = n
  have hpos : 0 < n := by omega
  have h₁ := h n hpos
  rw [← Complex.exp_conj, Complex.exp_eq_exp_iff_exists_int] at h₁
  obtain ⟨k, hk⟩ := h₁
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast, map_ofNat] at hk
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  refine ⟨k, ?_⟩
  have : ((A : ℂ) + B) = n * k := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    have h₂ := congrArg (· * (n : ℂ)) hk
    simp only [add_mul, div_mul_cancel₀ _ hn0] at h₂
    linear_combination h₂
  exact_mod_cast this

theorem mulVec_div {α κ : Type} [Fintype κ] (f : Matrix α κ ℤ) (a : κ → ℤ) (n : ℕ) :
    (intMat ℝ f *ᵥ fun i => (a i : ℝ) / n) = fun i => ((f *ᵥ a) i : ℝ) / n := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

theorem real_of_int {α : Type} [Fintype α] [DecidableEq α] {f ψ χ : Matrix α α ℤ} (h : ∀ a b : α → ℤ, a ⬝ᵥ ψ *ᵥ b + (f *ᵥ a) ⬝ᵥ χ *ᵥ f *ᵥ b = 0)
    (a b : α → ℝ) : (intMat ℝ f *ᵥ a) ⬝ᵥ intMat ℝ χ *ᵥ intMat ℝ f *ᵥ b = -(a ⬝ᵥ intMat ℝ ψ *ᵥ b) := by
  have key {R : Type} [CommRing R] (f χ : Matrix α α R) (a b : α → R) : (f *ᵥ a) ⬝ᵥ χ *ᵥ f *ᵥ b = a ⬝ᵥ (fᵀ * (χ * f)) *ᵥ b := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have hm : fᵀ * (χ * f) = -ψ := by
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [key, single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    exact eq_neg_of_add_eq_zero_right this
  have hr : (intMat ℝ f)ᵀ * (intMat ℝ χ * intMat ℝ f) = -intMat ℝ ψ := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix hm
    rw [map_mul, map_mul, map_neg] at this
    exact this
  rw [key, hr, neg_mulVec, dotProduct_neg]

theorem norm_eq {g : ℕ} (L : E g →L[ℂ] E g) (h : ∀ v w, (inner ℂ (L v) (L w)).im = (inner ℂ v w).im) (v : E g) : ‖L v‖ = ‖v‖ := by
  have := h v (Complex.I • v)
  rw [map_smul, inner_smul_right, inner_smul_right, Complex.I_mul_im, Complex.I_mul_im] at this
  have h₁ : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans (this.trans (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h₁

theorem inner_conj {g : ℕ} {v w v' w' : E g} (hv : ∀ i, v' i = conj (v i)) (hw : ∀ i, w' i = conj (w i)) :
    inner ℂ v' w' = conj (inner ℂ v w) := by
  simp [PiLp.inner_apply, hv, hw]

theorem norm_conj {g : ℕ} {v v' : E g} (hv : ∀ i, v' i = conj (v i)) : ‖v'‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, hv]

theorem exists_isometry (h₄ : ConjugateUniformisation₂) (h₅ : LLinear) (h₆ : WeilPairingValuePasses) {g d : ℕ} {ε : ℤ} (hd : 0 < d) (hε : ε * ε = 1) {R : Type} [CommRing R]
    {𝒳 : AbelianScheme R} {𝓛 : 𝒳.X.left.Modules} (hc : IsCommMonObj 𝒳.X) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {φ : R →+* ℂ} (F : Fibre 𝒳 φ)
    (F' : Fibre 𝒳 ((starRingEnd ℂ).comp φ)) (hF : Scheme.Modules.IsInvertible (F.pull 𝓛)) (hF' : Scheme.Modules.IsInvertible (F'.pull 𝓛))
    (hg : SmoothOfRelativeDimension g F'.B.X.hom) (u : Unif F.B g) (w : Unif F'.B g) (hu : u.Normal (F.pull 𝓛) d ε)
    (hw : w.Normal (F'.pull 𝓛) d ε) : ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a, ‖w.period (intMat ℝ S *ᵥ a)‖ = ‖u.period a‖ ∧
      sp (starRingEnd ℂ) ≫ F.pt (u.e (.ofAdd (u.period a))) = F'.pt (w.e (.ofAdd (w.period (intMat ℝ S *ᵥ a)))) := by
  obtain ⟨u', hu'⟩ := h₄ g R 𝒳 φ _ F F' u rfl
  obtain ⟨f, L, hL, he⟩ := h₅ g g F'.B F'.B u' w (𝟙 _) hg hg inferInstance
  have pts (a) : F'.pt (w.e (.ofAdd (w.period (intMat ℝ f *ᵥ a)))) = sp (starRingEnd ℂ) ≫ F.pt (u.e (.ofAdd (u.period a))) := by
    rw [← hL, he, Category.comp_id]
    exact (hu' a).2
  obtain ⟨ψ, -, hψ, pψ⟩ := hu
  obtain ⟨χ, -, hχ, pχ⟩ := hw
  have hint (a b : HomologyBasisIndex g → ℤ) : a ⬝ᵥ ψ *ᵥ b + (f *ᵥ a) ⬝ᵥ χ *ᵥ f *ᵥ b = 0 := by
    have h₀ := add_eq_zero_of_exp (A := ε * d * (a ⬝ᵥ ψ *ᵥ b)) (B := ε * d * ((f *ᵥ a) ⬝ᵥ χ *ᵥ f *ᵥ b)) fun n hn => by
      have ea := pts fun i => a i / n
      have eb := pts fun i => b i / n
      rw [mulVec_div] at ea eb
      exact value_unique hF' hn (torsion w hn _) (torsion w hn _) (pχ n _ _ hn)
        (value_map h₆ hc h𝓛 _ F F' hF hn (torsion u hn a) (torsion u hn b) ea eb (pψ n a b hn))
    rw [← mul_add] at h₀
    exact (mul_eq_zero.1 h₀).resolve_left (mul_ne_zero (left_ne_zero_of_mul_eq_one hε) (Nat.cast_ne_zero.2 hd.ne'))
  have iso := norm_eq L fun x y => by
    obtain ⟨a, rfl⟩ := u'.period.surjective x
    obtain ⟨b, rfl⟩ := u'.period.surjective y
    rw [hL, hL, hχ, real_of_int hint, inner_conj (hu' a).1 (hu' b).1, Complex.conj_im, hψ]
  exact ⟨f, fun a => ⟨by rw [← hL, iso, norm_conj (hu' a).1], (pts a).symm⟩⟩

end WeilPairingConjugationIsometry

theorem thetaConj (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : AbelianSchemeFibreProperties) (h₂ : LCoords) (h₃ : LOn) (h₄ : ConjugateUniformisation₂) (h₅ : LLinear) (h₆ : WeilPairingValuePasses) : HThetaConj ℓ := by
  intro d W g z hd hz
  obtain ⟨φ, rfl⟩ : ∃ φ : (W.U g).R →+* ℂ, (W.U g).co φ = z := (((h₃ g d (W.U g)).2 ℂ).1 z).1 hz
  have hp : (W.family g).period ((W.U g).co φ) = ((W.D g).unif φ).period := (W.D g).period_spec φ
  have hp' : (W.family g).period (conj ∘ (W.U g).co φ) = ((W.D g).unif ((starRingEnd ℂ).comp φ)).period :=
    (W.D g).period_spec ((starRingEnd ℂ).comp φ)
  obtain ⟨hc, -, H⟩ := h₁ g (W.U g).N (W.U g).R (W.U g).𝒜
  obtain ⟨S, hS⟩ := WeilPairingConjugationIsometry.exists_isometry h₄ h₅ h₆ hd W.sign (𝓛 := (W.U g).𝒜.pol) hc (W.U g).𝒜.pol_isInvertible ((W.D g).fc φ) ((W.D g).fc _)
    ((H ℂ φ).2 _).2.1.1 ((H ℂ _).2 _).2.1.1 ((H ℂ _).2 _).1 _ _ ((W.D g).normal φ) ((W.D g).normal _)
  refine ⟨S, fun a => ?_⟩
  rw [hp, hp']
  exact ⟨(hS a).1, VersalFamilyBasic.same_map h₂ _ (starRingEnd ℂ) ((W.D g).theta_spec φ _) ((W.D g).theta_spec ((starRingEnd ℂ).comp φ) _) (hS a).2⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
