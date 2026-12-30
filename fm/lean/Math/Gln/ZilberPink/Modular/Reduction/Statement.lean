import Mathlib
import Gln.ZilberPink.Modular.Statement
import Gln.ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev Star (β : Type) : Type := hyp.Germ β

def starHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Star A →+* Star B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def constC : ℂ →+* Star ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def xStar {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → Star ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : Star ℂ)

def rkStar (K0 : IntermediateField ℚ ℂ) (s : Set (Star ℂ)) : ℕ∞ :=
  letI : Algebra K0 (Star ℂ) := (constC.comp (algebraMap K0 ℂ)).toAlgebra
  ZilberPinkModular.rk K0 s

def idealStar {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def R2a : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (starHom f)

def R2b : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (Star C)

def R2c : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : Star F, Filter.Germ.map D f = 0 → ∃ c : Star C, starHom (algebraMap C F) c = f

def R2d : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (Star C) (Star F) := (starHom (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (Star C) (Star F) (Star F), ∀ f : Star F, D' f = Filter.Germ.map D f

def R2e : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Star C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (starHom (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : Star F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Star C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def R2f : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

def AnalyticOnUnitIntervalSet : Set (OpenUnitInterval → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t}

def AnalyticOnUnitIntervalAlgebra : Subalgebra ℂ (OpenUnitInterval → ℂ) where
  carrier := AnalyticOnUnitIntervalSet
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def extendByZeroToReal (f : OpenUnitInterval → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def dt (f : OpenUnitInterval → ℂ) : OpenUnitInterval → ℂ := fun t => deriv (extendByZeroToReal f) t

def R3a : Prop := IsDomain AnalyticOnUnitIntervalAlgebra

def R3b : Prop := ∀ f ∈ AnalyticOnUnitIntervalAlgebra, f ≠ 0 → {t : OpenUnitInterval | f t = 0}.Countable

def R3c : Prop :=
  ∀ [IsDomain AnalyticOnUnitIntervalAlgebra], ∃ D : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra),
    (∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = dt f ∧
      D (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f) = algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) g) ∧
    ∀ u : FractionRing AnalyticOnUnitIntervalAlgebra, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) c = u

def R3d : Prop := ∀ f : AnalyticOnUnitIntervalAlgebra, (∃ s t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) s ≠ (f : OpenUnitInterval → ℂ) t) → Transcendental ℂ f

def R5 : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def R4 : Prop :=
  ∀ z : OpenUnitInterval → ℂ, z ∈ AnalyticOnUnitIntervalAlgebra → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ AnalyticOnUnitIntervalAlgebra ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ AnalyticOnUnitIntervalAlgebra ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ AnalyticOnUnitIntervalAlgebra ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ AnalyticOnUnitIntervalAlgebra ∧
      (∀ s : OpenUnitInterval,
        let t : OpenUnitInterval → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : OpenUnitInterval → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : OpenUnitInterval → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : OpenUnitInterval → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        dt P s = dt t s * (P s ^ 2 - Q s) ∧ dt Q s = dt t s * (4 * (P s * Q s - R s)) ∧
          dt R s = dt t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            ZilberPinkModular.jInvariantOfEisenstein Q R s = ZilberPinkModular.modularJComplex (z s)) ∧
      ((∃ s s' : OpenUnitInterval, z s ≠ z s') → ∃ s s' : OpenUnitInterval, ZilberPinkModular.modularJComplex (z s) ≠ ZilberPinkModular.modularJComplex (z s'))

def T1 : Prop :=
  ∀ z w : OpenUnitInterval → ℂ, z ∈ AnalyticOnUnitIntervalAlgebra → w ∈ AnalyticOnUnitIntervalAlgebra → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : OpenUnitInterval, z s ≠ z s') → (∃ s s' : OpenUnitInterval, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![ZilberPinkModular.modularJComplex (z s), ZilberPinkModular.modularJComplex (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, ModRel N (ZilberPinkModular.modularJComplex (z s)) (ZilberPinkModular.modularJComplex (w s))

def T2 : Prop :=
  ∀ (k0 : Type) [Field k0] [Algebra k0 ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent k0 (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → OpenUnitInterval → ℂ, (∀ i, z i ∈ AnalyticOnUnitIntervalAlgebra) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) k0,
            (∀ s, MvPolynomial.aeval (fun i => ZilberPinkModular.modularJComplex (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : OpenUnitInterval, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def T3a : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def T3b : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def T3c : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def T3d : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), ModRel N (σ x) (σ y) ↔ ModRel N x y) ∧
    ∀ x : ℂ, IsCMValue (σ x) ↔ IsCMValue x

def PointSpecialDimLe {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := ZilberPinkModular.LiesInSpecialDimLe {x} r

def CoreHyp {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, PointSpecialDimLe (x m) r ∧ (w : ℕ∞) ≤ ZilberPinkModular.rk K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ ModRel N (x m i) (x m k)

def T3e : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (CoreHyp K0 x r w → CoreHyp K0 (fun m i => σ m (x m i)) r w) ∧
      idealStar K0 (fun m i => σ m (x m i)) = idealStar K0 x

def T4 : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def T5a : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ ComplexZeroSet q, (ZilberPinkModular.transcendenceDimension q : ℕ∞) ≤ ZilberPinkModular.rk K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) Qb, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap Qb ℂ) F ∈ q

def T5b : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ ComplexZeroSet q,
    (∀ F : MvPolynomial (Fin n) Qb, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap Qb ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), ModRel N (x i) (x k) → ∀ y ∈ ComplexZeroSet q, ModRel N (y i) (y k)) ∧
        ∀ r : ℕ, ZilberPinkModular.LiesInSpecialDimLe (ComplexZeroSet q) r ↔ PointSpecialDimLe x r

def T6 : Prop :=
  ∀ (N : ℕ) (x y : ℂ), ModRel N x y → IsAlgebraic (IntermediateField.adjoin Qb {x}) y

def IsArc {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ZilberPinkModular.modularJTuple (z t) ∈ ZilberPinkModular.ZeroSet Gs ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ Cm → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def PWr : Prop :=
  ∀ (n : ℕ) (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ Cm → i ∈ Cm) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (Sg : Finset (Fin n → ℂ)),
      (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ ZilberPinkModular.MemModularRelationSet Gs a Cm g z) →
      c * T ^ ε < (Sg.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsArc Gs a Cm g z ∧ z 0 ∈ Sg

def PilaWilkieRealOfComplex : Prop := ZilberPinkModular.PilaWilkieCount → PWr

def CoreAt (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), CoreHyp K0 x r w →
    (n : ℕ∞) + w ≤ r + rkStar K0 (Set.range (xStar x))

def CoreAlgAt (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), CoreHyp K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + rkStar K0 (Set.range (xStar x))

def CoreAtAllDimensionsOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B → PWr → ∀ n : ℕ, CoreAt n

def Shape {n : ℕ} (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ Cm ↔ IsCMValue (y i)) ∧ (∀ i ∈ Cm, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ Cm → a i ∈ T ∧ a i ∉ Cm ∧ ∃ N : ℕ, ModRel N (y (a i)) (y i)

open Classical in
def mapPolysToComplex {n : ℕ} {K0 : IntermediateField ℚ ℂ} (Gs : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  Gs.image (MvPolynomial.map (algebraMap K0 ℂ))

def K1 : Prop := ∀ n : ℕ, CoreAlgAt n → CoreAt n

def K2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B → PWr →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      CoreHyp K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
          (Gs : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ CoreHyp K0 x' r 0 ∧
          rkStar K0 (Set.range (xStar x')) = rkStar K0 (Set.range (xStar x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ idealStar K0 x' ↔ F ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, Shape T Cm a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = x' m

def LargeOrbitBoundWith (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMValue x → ModRel N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCMValue x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ ModRel N x x

def K2' : Prop :=
  ∀ c κ : ℝ, LargeOrbitBoundWith c κ → PWr →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      CoreHyp K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
          (Gs : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ CoreHyp K0 x' r 0 ∧
          rkStar K0 (Set.range (xStar x')) = rkStar K0 (Set.range (xStar x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ idealStar K0 x' ↔ F ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, Shape T Cm a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = x' m

def K2_of_K2' : Prop := ZilberPinkModularCurves.LargeGaloisOrbits → K2' → K2

theorem k2_of_k2'_holds : K2_of_K2' := by
  intro hLO hK2' A B hA hU hPW
  obtain ⟨κ, hκ, hκA⟩ := hLO B
  obtain ⟨c, hc, hbody⟩ := hκA A hA hU
  exact hK2' c κ ⟨hκ, hc, hbody⟩ hPW

def algebraicCoordAdjoinField {n : ℕ} (K0 : IntermediateField ℚ ℂ) (xm : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ xm '' (J : Set (Fin n)))

open Classical in
def K3Out {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
    (Gs : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (xm : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t k))) ∧ ModRel N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, ModRel N (ZilberPinkModular.modularJComplex (z t i)) (ZilberPinkModular.modularJComplex (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ Cm).image a).card ≤ I.card + T.card ∧
    x0 ∈ ZilberPinkModular.ZeroSet Gs ∧ (∀ i ∈ J, x0 i = xm i) ∧
    AlgebraicIndependent (algebraicCoordAdjoinField K0 xm J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (algebraicCoordAdjoinField K0 xm J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (algebraicCoordAdjoinField K0 xm J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval xm F = 0

def K3 : Prop :=
  ZilberPinkModular.AxSchanuelModularJ → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (Gs : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (xm : Fin n → ℂ),
      Shape T Cm a xm → IsArc Gs a Cm g z → ZilberPinkModular.modularJTuple (z 0) = xm → K3Out K0 T Cm a Gs z xm

def K4 : Prop :=
  ZilberPinkModular.AxSchanuelModularJ → ∀ n : ℕ, (∀ n' < n, CoreAt n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), CoreHyp K0 x r 0 →
      ∀ (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (Gs : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ idealStar K0 x ↔ F ∈ Ideal.span (Gs : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, Shape T Cm a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            IsArc (mapPolysToComplex Gs) a Cm g z ∧ ZilberPinkModular.modularJTuple (z 0) = x m ∧ K3Out K0 T Cm a (mapPolysToComplex Gs) z (x m)) →
          (n : ℕ∞) ≤ r + rkStar K0 (Set.range (xStar x))

def CoreOfAxSchanuelJ : Prop := ZilberPinkModular.AxSchanuelModularJ → K1 → K2 → K3 → K4 → CoreAtAllDimensionsOfAbc

def SpT {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, IsCMValue c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, ModRel N (x a) (x i)

def IsMinimalSpecialCoordinateSet {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  SpT (ComplexZeroSet p) T' ∧ T'.card = sInf {r : ℕ | ZilberPinkModular.LiesInSpecialDimLe (ComplexZeroSet p) r}

def O1Body : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), IsMinimalSpecialCoordinateSet p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ ComplexZeroSet p, ZilberPinkModularCurves.Rel N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ZilberPinkModular.defect q < ZilberPinkModular.defect p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ ComplexZeroSet q, ZilberPinkModularCurves.Rel N y i k

def O1 : Prop := (∀ n : ℕ, CoreAt n) → O1Body

def ZilberPinkConclusion : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ZilberPinkModular.defect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ZilberPinkModular.defect q < e →
          ∃ q' ∈ Qs, q' ≤ q

def OptimalFinitenessConclusion : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        ZilberPinkModular.defect q < ZilberPinkModular.defect q'}.Finite

def O2 : Prop := O1Body → ZilberPinkConclusion

def O3 : Prop := ZilberPinkConclusion → OptimalFinitenessConclusion

def AndreOortOfZilberPink : Prop := ZilberPinkModular.AbcImpliesZilberPinkAtypicalFinite → ZilberPinkModular.AndreOortModularCurves

def ZilberPinkOfPilaWilkieAxSchanuel : Prop :=
  ZilberPinkModular.PilaWilkieCount → ZilberPinkModular.AxSchanuelModularJ → PilaWilkieRealOfComplex → K1 → K2 → K3 → K4 → O1 → O2 → ZilberPinkModular.AbcImpliesZilberPinkAtypicalFinite

def OptimalFinitenessOfPilaWilkieAxSchanuel : Prop :=
  ZilberPinkModular.PilaWilkieCount → ZilberPinkModular.AxSchanuelModularJ → PilaWilkieRealOfComplex → K1 → K2 → K3 → K4 → O1 → O2 → O3 → ZilberPinkModular.AbcImpliesOptimalSubvarietiesFinite

def AndreOortOfPilaWilkieAxSchanuel : Prop :=
  ZilberPinkModular.PilaWilkieCount → ZilberPinkModular.AxSchanuelModularJ → PilaWilkieRealOfComplex → K1 → K2 → K3 → K4 → O1 → O2 → AndreOortOfZilberPink → ZilberPinkModular.AndreOortModularCurves

theorem iff_body : ZilberPinkModular.AbcImpliesZilberPinkAtypicalFinite ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B → ZilberPinkConclusion := Iff.rfl

theorem opt_iff_body : ZilberPinkModular.AbcImpliesOptimalSubvarietiesFinite ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B → OptimalFinitenessConclusion := Iff.rfl

theorem r2a_holds : R2a := fun _ _ _ _ f => (starHom f).injective

theorem shape_cm_self {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, IsCMValue (y i)) :
    Shape ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end ZilberPinkModular.Z
