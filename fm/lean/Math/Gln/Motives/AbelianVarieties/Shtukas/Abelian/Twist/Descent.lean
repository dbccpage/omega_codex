import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial Cardinal

theorem nonempty_algHom (R K L : Type) [CommRing R] [IsDomain R] [Countable R] [Field K] [Field L] [Algebra R K]
    [Algebra R L] [IsAlgClosed K] [IsAlgClosed L] (f : Function.Injective (algebraMap R K))
    (g : Function.Injective (algebraMap R L)) (h : ℵ₀ < #K) (e : #K = #L) :
    ∃ τ : K →+* L, ∀ x, τ (algebraMap R K x) = algebraMap R L x := by
  have := (faithfulSMul_iff_algebraMap_injective R K).2 f
  have := (faithfulSMul_iff_algebraMap_injective R L).2 g
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  obtain ⟨b⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 <| by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0 h,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 (e ▸ h), e]
  let A := Algebra.adjoin R (Set.range ((↑) : s → K))
  let φ : A →ₐ[R] L := (MvPolynomial.aeval (Subtype.val ∘ b)).comp hs.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective φ := fun _ _ k => hs.1.aevalEquiv.symm.injective (ht.1.comp b b.injective k)
  let := φ.toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective A L).2 inj
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let τ : K →ₐ[A] L := IsAlgClosed.lift
  exact ⟨τ, fun x => (τ.commutes (algebraMap R A x)).trans (φ.commutes x)⟩

theorem exists_extend {R : Type} [CommRing R] [IsDomain R] [Countable R] (f g : R →+* ℂ) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ τ : ℂ →+* ℂ, ∀ x, τ (f x) = g x :=
  @nonempty_algHom R ℂ ℂ _ _ _ _ _ f.toAlgebra g.toAlgebra _ _ hf hg (by rw [mk_complex]; exact aleph0_lt_continuum) rfl

theorem rational_of_fixed {x : ℂ} (h : ∀ τ : ℂ →+* ℂ, τ x = x) : ∃ a : ℚ, a = x := by
  have : Countable ℚ[X] := mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  by_cases hx : IsAlgebraic ℚ x
  · have i := hx.isIntegral
    by_contra n
    obtain ⟨y, ne, c⟩ := (notMem_iff_exists_ne_and_isConjRoot (K := ℚ) (minpoly.irreducible i).separable
      (IsAlgClosed.splits _)).1 fun ⟨a, e⟩ => n ⟨a, e⟩
    have := Fact.mk (minpoly.irreducible i)
    have : Countable (AdjoinRoot (minpoly ℚ x)) := AdjoinRoot.mk_surjective.countable
    obtain ⟨τ, e⟩ := exists_extend (AdjoinRoot.lift (algebraMap ℚ ℂ) x (minpoly.aeval ℚ x))
      (AdjoinRoot.lift (algebraMap ℚ ℂ) y c.aeval_eq_zero) (RingHom.injective _) (RingHom.injective _)
    have k := (h τ).symm.trans ((congrArg τ (AdjoinRoot.lift_root _).symm).trans (e (AdjoinRoot.root _)))
    exact ne (k.trans (AdjoinRoot.lift_root _))
  · have t : Transcendental ℚ (x + 1) := fun k => hx (by simpa using k.sub isAlgebraic_one)
    obtain ⟨τ, e⟩ := exists_extend (aeval x : ℚ[X] →ₐ[ℚ] ℂ).toRingHom (aeval (x + 1)).toRingHom
      (transcendental_iff_injective.1 hx) (transcendental_iff_injective.1 t)
    simpa [h] using e X

variable {ι κ : Type} [Fintype ι]

theorem le_span_rational (X : Submodule ℂ (ι → ℂ)) (h : ∀ τ : ℂ →+* ℂ, ∀ y ∈ X, τ ∘ y ∈ X) :
    X ≤ .span ℂ {y | y ∈ X ∧ ∃ w : ι → ℚ, y = fun i => (w i : ℂ)} := by
  intro y
  induction y using (InvImage.wf (Function.support (ι := ι) (M := ℂ)) wellFounded_lt).induction with | _ y ih
  intro hy
  rcases eq_or_ne y 0 with rfl | ne
  · exact zero_mem _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 ne
  replace hk : y k ≠ 0 := hk
  have lt {z : ι → ℂ} (l) (a : ∀ i, y i = 0 → z i = 0) (b : y l ≠ 0) (c : z l = 0) : z.support < y.support :=
    ⟨fun i hi e => hi (a i e), fun le => le b c⟩
  let u := (y k)⁻¹ • y
  have hu : u ∈ X := X.smul_mem _ hy
  by_cases f : ∀ (τ : ℂ →+* ℂ) i, τ (u i) = u i
  · choose w hw using fun i => rational_of_fixed fun τ => f τ i
    rw [← smul_inv_smul₀ hk y]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hu, w, funext fun i => (hw i).symm⟩)
  push Not at f
  obtain ⟨τ, l, n⟩ := f
  let z := τ ∘ u - u
  have hz : z ∈ X := sub_mem (h τ u hu) hu
  have z0 (i) (e : y i = 0) : z i = 0 := by simp [z, u, e]
  have zl : z l ≠ 0 := sub_ne_zero.2 n
  have a := ih z (lt k z0 hk (by simp [z, u, hk])) hz
  have b := ih (y - (y l / z l) • z) (lt l (fun i e => by simp [e, z0 i e]) (mt (z0 l) zl) (by simp [zl]))
    (sub_mem hy (X.smul_mem _ hz))
  simpa using add_mem b (Submodule.smul_mem _ (y l / z l) a)

theorem exists_rational (I : Matrix ι κ ℂ) : ∃ (n : ℕ) (f : Matrix ι (Fin n) ℚ) (r : Matrix (Fin n) ι ℚ), r * f = 1 ∧
    (f * r).map ((↑) : ℚ → ℂ) * I = I ∧
    ∀ Z : Matrix ι ι ℂ, (∀ τ : ℂ →+* ℂ, Z * I.map τ = 0) → Z * f.map ((↑) : ℚ → ℂ) = 0 := by
  classical
  let X : Submodule ℂ (ι → ℂ) := .span ℂ {y | ∃ (τ : ℂ →+* ℂ) (k : κ), y = fun i => τ (I i k)}
  have st (τ : ℂ →+* ℂ) (y) (hy : y ∈ X) : τ ∘ y ∈ X := by
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨τ', k, rfl⟩ := h; exact Submodule.subset_span ⟨τ.comp τ', k, rfl⟩
    | zero => convert zero_mem X; ext; simp
    | add x y _ _ a b => convert add_mem a b; ext; simp
    | smul c y _ a => convert X.smul_mem (τ c) a; ext; simp
  let W : Submodule ℚ (ι → ℚ) := (X.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft ι)
  let b := (Module.finBasis ℚ W).equivFun
  let f := W.subtype ∘ₗ b.symm.toLinearMap
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (by simp [f, LinearMap.ker_comp])
  refine ⟨_, f.toMatrix', r.toMatrix', by rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id], ?_, fun Z hZ => ?_⟩
  · have : X ≤ LinearMap.eqLocus ((f.toMatrix' * r.toMatrix').map ((↑) : ℚ → ℂ)).mulVecLin LinearMap.id := by
      refine (le_span_rational X st).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨h, w, rfl⟩
      have e : f (b ⟨w, h⟩) = w := by simp [f]
      have : (f.toMatrix' * r.toMatrix') *ᵥ w = w := by
        rw [← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_mulVec, ← e]
        exact congrArg f (LinearMap.congr_fun hr _)
      exact funext fun i => ((Rat.castHom ℂ).map_mulVec _ w i).symm.trans (congrArg _ (congrFun this i))
    ext i k
    exact congrFun (this (Submodule.subset_span ⟨.id _, k, rfl⟩)) i
  · have : X ≤ LinearMap.ker Z.mulVecLin := Submodule.span_le.2 <| by
      rintro _ ⟨τ, k, rfl⟩
      exact funext fun i => congrFun₂ (hZ τ) i k
    ext i k
    exact congrFun (this (b.symm (Pi.single k 1)).2) i

end ShtukaTheory.Abelian.Twist
