import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.CoefficientModule
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.IwahoriAction
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.BinomialSeries
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing

def LatIn {A Δ : Type} [CommRing A] [Monoid Δ] (p : ℕ) (M V : ProfiniteCoefficientModule A Δ) : Prop :=
  ∃ (C : ProfiniteCoefficientModule A Δ) (c : ℕ), ProfiniteCoefficientModule.ShortExactExists M V C ∧ ∀ x : C.X, ((p : ℕ) : A) ^ c • x = 0
def parI {A : Type} [CommRing A] {r : ℕ} (σ : Fin r → A) (k : ℕ) (a : Fin k → A) : Ideal A :=
  Ideal.span {x | ∃ (i : Fin r) (h : (i : ℕ) < k), x = σ i - a ⟨i, h⟩}
def parameterValues {O : Type} [CommRing O] (A : Type) [CommRing A] [Algebra O A] (ϖ : O) (c₁ : ℕ) {k : ℕ} (n : Fin k → ℕ) :
    Fin k → A := fun i => algebraMap O A (ϖ ^ c₁ * (n i : O))
def RegPar {O : Type} [CommRing O] (A : Type) [CommRing A] [Algebra O A] (ϖ : O) (c₁ : ℕ) {r : ℕ} (σ : Fin r → A) :
    Prop := ∀ (k : ℕ) (n : Fin k → ℕ), (parI σ k (parameterValues A ϖ c₁ n)).IsPrime ∧
  Function.Injective (algebraMap O (A ⧸ parI σ k (parameterValues A ϖ c₁ n))) ∧
  ∀ (hk : k < r) (j : ℕ), σ ⟨k, hk⟩ - algebraMap O A (ϖ ^ c₁ * (j : O)) ∉ parI σ k (parameterValues A ϖ c₁ n)
def wtN {Em : Type} {m r : ℕ} (ν₀ : Em → Fin m → ℤ) (δ : Fin r → Em → Fin m → ℤ) (n : Fin r → ℕ) :
    Em → Fin m → ℤ := fun e j => ν₀ e j + ∑ i, (n i : ℤ) * δ i e j
def IsDominantWithGaps {Em : Type} {m : ℕ} (S : Finset Em) (h : ℕ) (μ : Em → Fin m → ℤ) : Prop :=
  (∀ e, Antitone (μ e)) ∧ ∀ e ∈ S, ∀ k : Fin m, (k : ℕ) + 1 < m → h + 1 ≤ wMult (μ e) k

structure LocalHypotheses₂ {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O) : Prop where
  hyp : Hyp L s
  low : ∀ S : Finset L.Emb, LowUp L s S
  loc : LocalBaseHypotheses L ϖ
  pid : IsPrincipalIdealRing O
  dvr : ∀ x : O, x ≠ 0 → ∃ c : ℕ, x ∣ ϖ ^ c
  ne : ϖ ≠ 0
  cpl : IsAdicComplete (Ideal.span {ϖ}) O

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {ϖ : O} (hL : LocalHypotheses₂ L s ϖ)
def LocalHypotheses₂.act (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (S : Finset L.Emb) (γ : L.IwahoriTorusMonoid) :
    classicalSpace lam s S →ₗ[O] classicalSpace lam s S :=
  clAct hL.hyp.hJ hL.hyp.hϖ hL.hyp.hτ hL.hyp.hτu lam hlam s S (hL.low S) γ
open scoped Classical in
def LocalHypotheses₂.rho (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (S : Finset L.Emb) {β : Type} [Fintype β]
    [DecidableEq β] (b : Module.Basis β O (classicalSpace lam s S)) (B : Type) [CommRing B] [Algebra O B] (γ : L.IntegralMatrix₂) :
    Matrix β β B :=
  if h : γ ∈ L.IwahoriTorusMonoid then (LinearMap.toMatrix b b (hL.act lam hlam S ⟨γ, h⟩)).map (algebraMap O B) else 1
def LocalHypotheses₂.IsStd (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) {A : Type} [CommRing A] [IsLocalRing A]
    [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) : Prop :=
  ∃ ε : V.X ≃+ (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I),
    (∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f) ∧
    (∀ γ x f, ε (V.act γ x) f = ε x (hL.act lam hlam Finset.univ γ f)) ∧ ∀ i, V.F i = maximalIdeal A ^ i • ⊤
def LocalHypotheses₂.IsAlg (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) (S : Finset L.Emb) {β : Type} [Fintype β]
    [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ)) {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A]
    (I : Ideal A) (μ : L.Emb → Fin L.m → ℤ) (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → A ⧸ I) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I)) : Prop :=
  Ker A L.IwahoriTorusMonoid (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K ∧
  IsDistributionModule (algebraMap O A ϖ) (maximalIdeal A) (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε ∧
  (∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap A (A ⧸ I) (algebraMap O A ϖ)) (cosetMonomialValue L s S (A ⧸ I)) (ptAct γ.1)
    (clW (A ⧸ I) β (fun e : S => μ e.1) (hL.rho ν₀ hν Sᶜ b (A ⧸ I)) γ.1) (K γ)) ∧
  ∀ j l, K ⟨L.t0, L.t0_mem⟩ j l ∈ Ideal.span {algebraMap A (A ⧸ I) (algebraMap O A ϖ) ^ monomialWeightedDegree₂ L s S l.1} ∧
    (monomialWeightedDegree₂ L s S j.1 < monomialWeightedDegree₂ L s S l.1 → K ⟨L.t0, L.t0_mem⟩ j l = 0)
end

structure IsAnalyticWeightInterpolation {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (ϖ : O) (S : Finset L.Emb)
    (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] {r : ℕ} (σ : Fin r → A) (c₁ c : ℕ)
    (ν₀ : L.Emb → Fin L.m → ℤ) (δ : Fin r → L.Emb → Fin L.m → ℤ) (H : Subgroup (S × Fin L.m → Oˣ))
    (κ : H →* Aˣ) : Prop where
  an : IsAnalyticJointWeight O A ϖ c H κ
  mem : ContainsUnitParts L s S ϖ H
  spec : ∀ (n : Fin r → ℕ) (x : H), Ideal.Quotient.mk (parI σ r (parameterValues A ϖ c₁ n)) (κ x : A) =
    (kapPow (A := A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (fun q : S × Fin L.m => wtN ν₀ δ n q.1.1 q.2.rev) x.1 :
      (A ⧸ parI σ r (parameterValues A ϖ c₁ n))ˣ)
structure IsCoefficientRingSlope {O : Type} [CommRing O] (ϖ : O) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (u : A)
    (p h e : ℕ) : Prop where
  noe : IsNoetherianRing A
  cpl : IsAdicComplete (maximalIdeal A) A
  fin : Finite (A ⧸ maximalIdeal A)
  mem : algebraMap O A ϖ ∈ maximalIdeal A
  slope : ∃ v : Aˣ, u = algebraMap O A ϖ ^ h * v
  pos : 0 < e
  ram : ∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing

def LocalDataAtP.UniformiserPowerDetMonoid {O : Type} [CommRing O] (L : LocalDataAtP O) : Submonoid L.IntegralMatrix₂ where
  carrier := {g | ∃ k : ℕ, g.det ∣ L.ϖp ^ k}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨k, hk⟩ ⟨k', hk'⟩ => ⟨k + k', by rw [Matrix.det_mul, pow_add]; exact mul_dvd_mul hk hk'⟩

def IsStdH {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (lam : L.Emb → Fin L.m → ℤ) {A : Type}
    [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (V' : ProfiniteCoefficientModule A L.UniformiserPowerDetMonoid) : Prop :=
  ∃ (ε : V'.X ≃+ (classicalSpace lam s Finset.univ →ₗ[O] A ⧸ I))
    (ρ : L.UniformiserPowerDetMonoid → classicalSpace lam s Finset.univ →ₗ[O] classicalSpace lam s Finset.univ),
    (∀ (a : A) x f, ε (a • x) f = Ideal.Quotient.mk I a * ε x f) ∧ (∀ g x f, ε (V'.act g x) f = ε x (ρ g f)) ∧
    (∀ i, V'.F i = maximalIdeal A ^ i • ⊤) ∧
    ∀ (g : L.UniformiserPowerDetMonoid) (c : ∀ e : (Finset.univ : Finset L.Emb), Mono (wMult (lam e))) (f : classicalSpace lam s Finset.univ),
      f.1 = clFn lam s Finset.univ c → ∀ q : Pt L s Finset.univ, (ρ g f).1 q =
        ∏ e : (Finset.univ : Finset L.Emb), ((upart (L.τ e L.ϖp) ((L.τ e g.1.det : O) : F) ^ wDet (lam e) : Oˣ) : O) *
          minorMonomial (wMult (lam e)) (c e) ((L.τ e).mapMatrix g.1 * pointMatrixIntegral q e)

namespace T
def StdExt : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type) [CommRing A]
  [IsLocalRing A] [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (p e : ℕ), IsNoetherianRing A →
  Finite (A ⧸ maximalIdeal A) → 0 < e → (∃ w : Oˣ, ((p : ℕ) : O) = ϖ ^ e * w) → hL.IsStd lam hlam I V →
  ∃ (V' : ProfiniteCoefficientModule A L.UniformiserPowerDetMonoid) (ev : V.X ≃ₗ[A] V'.X) (nv : L.IwahoriTorusMonoid → O), IsStdH L s lam I V' ∧
    (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) ∧ (∀ δ : L.IwahoriTorusMonoid, δ.1 ∈ L.UniformiserPowerDetMonoid) ∧
    (∀ (δ : L.IwahoriTorusMonoid) (h : δ.1 ∈ L.UniformiserPowerDetMonoid) x, V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O A (nv δ) • ev (V.act δ x)) ∧
    (∀ k δ k' : L.IwahoriTorusMonoid, k.1 ∈ L.IwahoriSet₂ → k'.1 ∈ L.IwahoriSet₂ → nv (k * δ * k') = nv δ) ∧ nv 1 = 1 ∧
    (∀ δ, ∃ N : ℕ, nv δ ∣ ((p : ℕ) : O) ^ N) ∧
    (∀ (δ : L.IwahoriTorusMonoid) (d : Fin L.m → L.Op) (k : L.Emb → Fin L.m → ℕ), δ.1 = Matrix.diagonal d →
      (∀ e i, ∃ u : Oˣ, L.τ e (d i) = u * L.τ e L.ϖp ^ k e i) →
      nv δ = ∏ e, ∏ i, L.τ e L.ϖp ^ ((lam e i.rev - wDet (lam e)).toNat * k e i)) ∧
    ∀ (z : L.Op) (h : Matrix.diagonal (fun _ => z) ∈ L.UniformiserPowerDetMonoid), ∃ (c : O) (N : ℕ), c ∣ ((p : ℕ) : O) ^ N ∧
      ∀ x, V'.act ⟨_, h⟩ x = algebraMap O A c • x
def StandardModulePowerSeries : Prop := ∀ (F : Type) [Field F] (O' : Subring F) [IsLocalRing O'] (L : LocalDataAtP O') (s : ℕ) (ϖ : O')
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (O : Type) [CommRing O] [IsDomain O]
  [IsLocalRing O] (oe : O ≃+* O') (N r c₁ : ℕ) (j : Fin r → Fin N) (jy : Fin N) (n : Fin r → ℕ) (a₀ : Fin r → O)
  [IsLocalRing (MvPowerSeries (Fin N) O)] [Algebra O' (MvPowerSeries (Fin N) O)]
  (A₀ : Subring (MvPowerSeries (Fin N) O)) (Vy V₀ : ProfiniteCoefficientModule (MvPowerSeries (Fin N) O) L.IwahoriTorusMonoid),
  IsNoetherianRing O → IsAdicComplete (maximalIdeal O) O → oe.symm ϖ ∈ maximalIdeal O → 1 ≤ c₁ →
  Function.Injective j → (∀ i, j i ≠ jy) → (∀ i, a₀ i ∈ maximalIdeal O) →
  (∀ x : O', algebraMap O' (MvPowerSeries (Fin N) O) x = MvPowerSeries.C (oe.symm x)) →
  (∀ f, f ∈ A₀ ↔ ∀ d : Fin N →₀ ℕ, d jy ≠ 0 → MvPowerSeries.coeff d f = 0) →
  hL.IsStd lam hlam (parI (fun i => MvPowerSeries.X (j i) - MvPowerSeries.C (a₀ i)) r
    (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n)) Vy →
  hL.IsStd lam hlam (parI (fun i => MvPowerSeries.X (j i) - MvPowerSeries.C (a₀ i)) r
    (parameterValues (MvPowerSeries (Fin N) O) ϖ c₁ n) ⊔
    Ideal.span {MvPowerSeries.X jy}) V₀ →
  ProfiniteCoefficientModule.IsCokernelOfSmul (MvPowerSeries.X jy) Vy V₀ ∧ (∀ v : V₀.X, (MvPowerSeries.X jy : MvPowerSeries (Fin N) O) • v = 0) ∧
  (∀ a : MvPowerSeries (Fin N) O, ∃ b ∈ A₀, ∃ c : MvPowerSeries (Fin N) O,
    a = b + (MvPowerSeries.X jy : MvPowerSeries (Fin N) O) * c) ∧
  ∃ eV : Vy.X ≃+ (ℕ → V₀.X), (∀ δ v, eV (Vy.act δ v) = fun k => V₀.act δ (eV v k)) ∧
    (∀ c ∈ A₀, ∀ v, eV (c • v) = fun k => c • eV v k) ∧
    (∀ v k, eV ((MvPowerSeries.X jy : MvPowerSeries (Fin N) O) • v) k = if k = 0 then 0 else eV v (k - 1)) ∧
    (∀ i, ∃ k, ∀ v ∈ Vy.F k, ∀ a < i, eV v a ∈ V₀.F i) ∧ ∀ i, ∃ k, ∀ v, (∀ a < k, eV v a ∈ V₀.F k) → v ∈ Vy.F i
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing

namespace T
def KapEx : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (S : Finset L.Emb) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (r : ℕ) (σ : Fin r → A)
  (p h e c₁ d : ℕ) (u : A) (uB : O) (ν₀ : L.Emb → Fin L.m → ℤ) (δ : Fin r → L.Emb → Fin L.m → ℤ),
  LocalHypotheses₂ L s ϖ → IsCoefficientRingSlope ϖ A u p h e → BinomialWeightLine.BinSetting p e ϖ uB → 1 ≤ c₁ → e ≤ d * (p - 1) → c₁ + 1 + d ≤ s →
  (∀ i, σ i ∈ maximalIdeal A) →
  (∀ (i : Fin r) (b : Fin L.m → L.Op), (∀ j, ∃ k : ℕ, b j ∣ L.ϖp ^ k) → ϖ ^ (c₁ + 1 + d) ∣
    ((∏ q : S × Fin L.m, upart (L.τ q.1 L.ϖp) ((L.τ q.1 (b q.2) : O) : F) ^ δ i q.1.1 q.2.rev : Oˣ) : O) - 1) →
  ∃ (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ), IsAnalyticWeightInterpolation L s ϖ S A σ c₁ (c₁ + 1 + d) ν₀ δ H κ
def FamEx : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (r : ℕ)
  (σ : Fin r → A) (p h e c₁ c : ℕ) (u : A) (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e))
  (δ : Fin r → L.Emb → Fin L.m → ℤ) (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
  (β : Type) [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp),
  IsCoefficientRingSlope ϖ A u p h e → RegPar A ϖ c₁ σ → IsAnalyticWeightInterpolation L s ϖ S A σ c₁ c ν₀ δ H κ → c + 1 ≤ s →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ →
  ∃ Dp : ∀ k : ℕ, (Fin k → A) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid,
    (∀ (k : ℕ) (hk : k < r) (n : Fin (k + 1) → ℕ), ProfiniteCoefficientModule.IsCokernelOfSmul (σ ⟨k, hk⟩ - parameterValues A ϖ c₁ n (Fin.last k))
      (Dp k (Fin.init (parameterValues A ϖ c₁ n))) (Dp (k + 1) (parameterValues A ϖ c₁ n))) ∧
    (∀ (k : ℕ) (n : Fin k → ℕ), FinDat 𝔇 t u p (Dp k (parameterValues A ϖ c₁ n))) ∧
    ∀ n : Fin r → ℕ, ∃ K ε, hL.IsAlg ν₀ hν S b (parI σ r (parameterValues A ϖ c₁ n)) (wtN ν₀ δ n) K (Dp r (parameterValues A ϖ c₁ n)) ε
def ClCmp : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A)
  (p h e : ℕ) (u : A) (ν₀ : L.Emb → Fin L.m → ℤ) (hν : ∀ e, Antitone (ν₀ e)) (μ : L.Emb → Fin L.m → ℤ)
  (hμ : ∀ e, Antitone (μ e)) (β : Type) [Fintype β] [DecidableEq β] (b : Module.Basis β O (classicalSpace ν₀ s Sᶜ))
  (K : L.IwahoriTorusMonoid → CosetMonomialIndex L s S × β → CosetMonomialIndex L s S × β → A ⧸ I) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex L s S × β → A ⧸ I))
  (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
  IsCoefficientRingSlope ϖ A u p h e → I.IsPrime → Function.Injective (algebraMap O (A ⧸ I)) → (∀ e ∉ S, μ e = ν₀ e) →
  hL.IsAlg ν₀ hν S b I μ K M ε →
  (N : Set M.X) = AnnihilatorDistributions (algebraMap O A ϖ) (cosetMonomialValue L s S (A ⧸ I)) M ε
    (clV (s := s) (S := S) (A ⧸ I) β (fun e : S => μ e.1) 0) →
  hL.IsStd μ hμ I V → LatIn p (stableQuotientFiltered M N hN) V
def ClassicalIndexAccumulation : Prop := ∀ (Em : Type) [Fintype Em] (m r p h : ℕ) (S : Finset Em) (ν₀ : Em → Fin m → ℤ)
  (δ : Fin r → Em → Fin m → ℤ) (n₀ : Fin r → ℕ), p.Prime → (∀ e, Antitone (ν₀ e)) → (∀ i, ∀ e ∉ S, δ i e = 0) →
  (∀ i : Fin r, (i : ℕ) + 1 = r → ∀ e ∈ S, StrictAnti (δ i e)) →
  ∃ N : Fin r → (Fin r → ℕ) → ℕ, (∀ i n, ∃ a : ℕ, n i ≤ a ∧ N i n = n₀ i + p ^ a) ∧
    ∀ (t : ℕ) (n : Fin r → ℕ), t < r → IsDominantWithGaps S h (wtN ν₀ δ fun i => if (i : ℕ) < t then n₀ i else N i n)
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D IsLocalRing

def IsBoundedDominatedWeight {Em : Type} {m : ℕ} (S : Finset Em) (μ w : Em → Fin m → ℤ) : Prop :=
  (∀ e ∈ S, w e = μ e) ∧ (∀ e, PhiModuleTheory.O.DomLe (w e) (μ e)) ∧ ∀ e k, ∃ a b, μ e a - m ≤ w e k ∧ w e k ≤ μ e b + m

namespace T
def BadFin : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (p h e : ℕ) (u : A)
  (lam w : L.Emb → Fin L.m → ℤ) (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp)
  (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid), LocalHypotheses₂ L s ϖ → IsCoefficientRingSlope ϖ A u p h e → I.IsPrime → Function.Injective (algebraMap O (A ⧸ I)) →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w M →
  FinDat 𝔇 t u p M
def StdEx : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)),
  (∀ S : Finset L.Emb, ∃ n : ℕ, Nonempty (Module.Basis (Fin n) O (classicalSpace lam s S))) ∧
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A), IsNoetherianRing A →
    Finite (A ⧸ maximalIdeal A) → ∃ V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid, hL.IsStd lam hlam I V
def StdCen : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type) [CommRing A] [IsLocalRing A]
  [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (δ : L.IwahoriTorusMonoid) (z : L.Op), hL.IsStd lam hlam I V →
  δ.1 = Matrix.diagonal (fun _ => z) → ∀ x, V.act δ x =
    algebraMap O A ((∏ e, upart (L.τ e L.ϖp) ((L.τ e z : O) : F) ^ (∑ i, lam e i) : Oˣ) : O) • x
def StdFin : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type) [CommRing A] [IsLocalRing A]
  [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (p h e : ℕ) (u : A) (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp), IsCoefficientRingSlope ϖ A u p h e → I.IsPrime → Function.Injective (algebraMap O (A ⧸ I)) →
  hL.IsStd lam hlam I V → FinDat 𝔇 t u p V ∧ ∀ M, LatIn p M V → FinDat 𝔇 t u p M
def StdRad : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s s' : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (hL' : LocalHypotheses₂ L s' ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type)
  [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
  hL.IsStd lam hlam I V → hL'.IsStd lam hlam I V
def LatIso : Prop := ∀ (A Δ T : Type) [CommRing A] [Monoid Δ] [CommRing T] (α : A →+* T) (p : ℕ)
  (𝒦 : DeltaFunctor T (ProfiniteCoefficientModule A Δ)) (M V : ProfiniteCoefficientModule A Δ), IsUnit ((p : ℕ) : T) → (∀ a b c, ProfiniteCoefficientModule.ShortExactExists a b c → 𝒦.Ses a b c) →
  (∀ (x : A) (C : ProfiniteCoefficientModule A Δ), (∀ v : C.X, x • v = 0) → ∀ j (v : 𝒦.K j C), α x • v = 0) → LatIn p M V →
  (∀ j, Nonempty (𝒦.K j M ≃ₗ[T] 𝒦.K j V)) ∧ ∀ (m : Ideal T) (d : ℕ), Good 𝒦 M m d ↔ Good 𝒦 V m d
def StdFull : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (I : Ideal A) (p h e : ℕ) (u : A)
  (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp)
  (Fu : (L.Emb → Fin L.m → ℤ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
  p.Prime → IsCoefficientRingSlope ϖ A u p h e → I.IsPrime → Function.Injective (algebraMap O (A ⧸ I)) →
  (∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O)) → DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  hL.IsStd lam hlam I V →
  (∀ w, (∀ e, PhiModuleTheory.O.DomLe (w e) (lam e) ∧ PhiModuleTheory.O.InBox (w e) (lam e)) →
    PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A) (A ⧸ I) lam w (Fu w)) →
  Gen (fun M' => SmallSl 𝔇 t u p M' ∨ ∃ w, (∀ e, PhiModuleTheory.O.DomLe (w e) (lam e) ∧ PhiModuleTheory.O.InBox (w e) (lam e)) ∧ M' = Fu w) V
def LocEx : Prop := ∀ (F : Type) [Field F] [CharZero F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (S : Finset L.Emb) (A : Type) [CommRing A] [IsLocalRing A] [Algebra O A] (r : ℕ)
  (σ : Fin r → A) (p h h' e c₁ c : ℕ) (u : A) (ν₀ : L.Emb → Fin L.m → ℤ) (δ : Fin r → L.Emb → Fin L.m → ℤ)
  (n₀ n₁ : Fin r → ℕ) (H : Subgroup (S × Fin L.m → Oˣ)) (κ : H →* Aˣ)
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A L.IwahoriTorusMonoid Tp U) (t : Tp),
  p.Prime → h ≤ h' → IsCoefficientRingSlope ϖ A u p h e → RegPar A ϖ c₁ σ → IsAnalyticWeightInterpolation L s ϖ S A σ c₁ c ν₀ δ H κ → c + 1 ≤ s →
  DcH 𝔇 t ⟨L.t0, L.t0_mem⟩ → (∀ k : L.IwahoriTorusMonoid, 𝔇.cls k = 1 ↔ k.1 ∈ L.IwahoriSet₂) →
  (∀ n : ℕ, ¬ p ∣ n → IsUnit ((n : ℕ) : O)) →
  (∀ e, Antitone (ν₀ e)) → (∀ e, Antitone (wtN ν₀ δ n₀ e)) → (∀ e, Antitone (wtN ν₀ δ n₁ e)) →
  (∀ i, ∀ e ∉ S, δ i e = 0) → (∀ i : Fin r, (i : ℕ) + 1 = r → ∀ e ∈ S, StrictAnti (δ i e)) →
  ∃ (Lf : LocFamR A L.IwahoriTorusMonoid Tp U 𝔇 t u p r) (Vi : (Fin r → ℕ) → ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
    Lf.σ = σ ∧ Lf.Adm = Set.range (fun j : ℕ => algebraMap O A (ϖ ^ c₁ * (j : O))) ∧
    Lf.e₀ = parameterValues A ϖ c₁ n₀ ∧ Lf.e₁ = parameterValues A ϖ c₁ n₁ ∧
    Lf.Cls = {a | ∃ n, IsDominantWithGaps S h' (wtN ν₀ δ n) ∧ a = parameterValues A ϖ c₁ n} ∧
    Lf.V₀ = Vi n₀ ∧ Lf.V₁ = Vi n₁ ∧ (∀ n, IsDominantWithGaps S h' (wtN ν₀ δ n) → Lf.Vc (parameterValues A ϖ c₁ n) = Vi n) ∧
    (∀ (n : Fin r → ℕ) (hn : ∀ e, Antitone (wtN ν₀ δ n e)) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid),
      hL.IsStd (wtN ν₀ δ n) hn (parI σ r (parameterValues A ϖ c₁ n)) V → LatIn p (Vi n) V) ∧
    (∀ hν : ∀ e, Antitone (ν₀ e), ∃ (d : ℕ) (b : Module.Basis (Fin d) O (classicalSpace ν₀ s Sᶜ)), ∀ n : Fin r → ℕ, ∃ K ε,
      hL.IsAlg ν₀ hν S b (parI σ r (parameterValues A ϖ c₁ n)) (wtN ν₀ δ n) K (Lf.Dp r (parameterValues A ϖ c₁ n)) ε) ∧
    (∀ i, Lf.bad₀ i → ∃ w, PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n₀) w ∧ PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A)
      (A ⧸ parI σ r (parameterValues A ϖ c₁ n₀)) (wtN ν₀ δ n₀) w (Lf.Bad i)) ∧
    ∀ i, Lf.bad₁ i → ∃ w, PhiModuleTheory.O.BadWeights L S (wtN ν₀ δ n₁) w ∧ PhiModuleTheory.O.IsBad L s A (algebraMap O A ϖ) (maximalIdeal A)
      (A ⧸ parI σ r (parameterValues A ϖ c₁ n₁)) (wtN ν₀ δ n₁) w (Lf.Bad i)
end T
end ChangeOfWeight
end
end
