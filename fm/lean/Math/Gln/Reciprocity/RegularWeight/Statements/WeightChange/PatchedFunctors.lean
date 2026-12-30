import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace T

def BigTw : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp]
  [MulAction Γ Y] (U : Ultrafilter ℕ) (R R' : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (𝒴 : PrimeToPFunctor A Γ U R') (ρ : ∀ n, R n →+* R' n) τ τ' (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ)
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ Tp U) (φ' : ∀ n, MvPolynomial Tp (R' n) ≃+* 𝔇'.H n) ε' (V : ProfiniteCoefficientModule A Δ) (z : (∀ n, R n) →+* Ql p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒴 P 𝒜 ℬ e 𝔇' φ' ε' → (∀ n a, ρ n (𝒳.s n a) = 𝒴.s n a) →
  SemilinearNatMap 𝒳 𝒴 (fun n r r' => r' = ρ n r) τ → SemilinearNatMap 𝒴 𝒳 (fun n r' r => r' = ρ n r) τ' →
  (∀ n X v, τ' n X (τ n X v) = v) → ((Ideal.Quotient.mk (𝔇'.PatchedCohomologyAnnihilator₂ V)).comp (RingHom.pi 𝔇'.s)).Finite →
  (∀ r : ∀ n, R n, (fun n => φ n (MvPolynomial.C (r n))) ∈ 𝔇.PatchedCohomologyAnnihilator₂ V → z r = 0) →
  ∃ z' : (∀ n, 𝔇'.H n) →+* Ql p, 𝔇'.PatchedCohomologyAnnihilator₂ V ≤ RingHom.ker z' ∧
    ∀ r : ∀ n, R n, z' (fun n => φ' n (MvPolynomial.C (ρ n (r n)))) = z r

def GeneratorSequencesSurject : Prop := ∀ (p : ℕ) (A Δ Tp : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Monoid Δ] [One Tp]
  (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (S : ∀ n, Set (𝔇.H n)) (ι : Type) [Finite ι]
  (M : ι → ProfiniteCoefficientModule A Δ), p.Prime → Finite (A ⧸ maximalIdeal A) → IsAdicComplete (maximalIdeal A) A →
  ((p : ℕ) : A) ∈ maximalIdeal A → 𝔇.I = maximalIdeal A → (∀ n, (S n).Nonempty) →
  (∀ n (h : 𝔇.H n), ∃ h' ∈ Subring.closure (Set.range (𝔇.s n) ∪ S n ∪ {y | ∃ x ∈ S n, x * y = 1}), ∀ (a : FiniteCoefficientModule A Δ),
    (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ j (v : (𝔇.D n a).X j), h • v = h' • v) →
  (∀ i j, ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j)) (c : ℕ), ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j → A,
    (((p : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (RingHom.pi 𝔇.s) (coef y) • y) →
  let ev : MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A →+* ∀ n, 𝔇.H n :=
    MvPolynomial.eval₂Hom (RingHom.pi 𝔇.s) Subtype.val
  (∀ f : ∀ n, 𝔇.H n, ∃ g, ∃ c : ℕ, ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j), (((p : ℕ) : ∀ n, 𝔇.H n) ^ c * (f - ev g)) • x = 0) ∧
  ∃ (s : Finset (MvPolynomial {σ : ∀ n, 𝔇.H n // ∀ n, σ n ∈ S n} A)) (c : ℕ), ∀ g, ∃ coef : _ → A,
    ∀ i j (x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u (M i) j),
      (((p : ℕ) : ∀ n, 𝔇.H n) ^ c * ev (g - ∑ y ∈ s, MvPolynomial.C (coef y) * y)) • x = 0
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace T

def SphericalGenerationOverTorus : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) →
  IsUnit ((∏ i ∈ Finset.range m, ∑ k ∈ Finset.range (i + 1), L.q ^ k : ℕ) : A) →
  ∃ N : ℕ, ∀ x : M,
    ((((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2).toList.map fun p =>
      thM L R p.1 - (L.q : A) • thM L R p.2).prod ^ N) x ∈
    Submodule.span A {y | ∃ a ∈ Submonoid.closure {u | ∃ j ≤ m, u = iwahoriOperatorU₂ L R j ∨ u = Ring.inverse (iwahoriOperatorU₂ L R j)},
      ∃ x' : M, y = a (R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x')}
def SatakeBernsteinForm : Prop := ∀ (K : Type) [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (A : Type) [CommRing A] (M : Type)
  [AddCommGroup M] [Module A M] (R : HeckeRingModule (iwahoriSubgroup L m) A M), IsUnit (L.q : A) → ∀ k ≤ m, ∀ x' : M,
  let x := R.rho (fun g => open Classical in if g ∈ integralGL₂ L m then 1 else 0) x'
  ((L.q : A) ^ (k * (k - 1) / 2)) • R.rho (doubleCosetIndicator₃ (integralGL₂ L m) (uniformizerCocharacter L m k)) x =
    ((∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + 1), L.q ^ j : ℕ) : A) •
      ∑ S ∈ (Finset.range m).powersetCard k, (S.toList.map (thM L R)).prod x

def IwahoriHyperspecialComparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A)
  (𝒦₀ : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (j : ℕ) (z : 𝔇.Tr p →+* Ql p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ integralGL₂ (L v) m) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → (∀ g i, ∀ x ∈ V.F i, ac g x ∈ V.F i) →
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), ω g = Pi.mulSingle v (uniformizerCocharacter (L v) m m) → ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac g x = c • x) →
  Nonempty (𝒦₀.K j V ≃ₗ[𝔇.Tr p] LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 V j)) →
  (∀ f : 𝔇.Tr p, (∀ x : 𝒦₀.K j V, f • x = 0) → z f = 0) →
  let u : Pl → ℕ → Ql p := fun v k => z (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k))
  let θ : Pl → ℕ → Ql p := fun v k => ((L v).q : Ql p) ^ k * u v (k + 1) / u v k
  (∀ v, ∀ k ≤ m, u v k ≠ 0) → (∀ v, ∀ a < m, ∀ b < m, a ≠ b → θ v a ≠ ((L v).q : Ql p) * θ v b) →
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' →
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) = 0
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace T
def HeckeOperatorOne : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : Classicality.PrimeToPFunctor A Γ U R) (P : Classicality.HeckeMonoidDatum Γ 𝒢 Tp)
  (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε, Classicality.IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → (P.t 1 : 𝒢) = 1 →
  ∀ n (a : FiniteCoefficientModule A Δ) j (v : (𝔇.D n a).X j), (𝔇.I ^ 𝔇.κ n • ⊤ : Submodule A a.X) = ⊥ → 𝔇.ut n 1 • v = v
end T
end ChangeOfWeight
end
end
