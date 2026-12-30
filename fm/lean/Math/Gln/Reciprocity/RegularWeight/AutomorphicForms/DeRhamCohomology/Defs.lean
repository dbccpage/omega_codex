import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
abbrev Frm (G Gf ι δ : Type) : Type := G × Gf → Finset ι × δ → ℂ
section coef
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {L : ArithmeticGroupCohomology.Level S 𝒢}
  {N : Type} [AddCommGroup N] [Module S N]
theorem transl_map (u : N →ₗ[S] N) (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]
def coefficientRepresentation (a : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) : Representation T Γ (ArithmeticGroupCohomology.Fn a N) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => ρ γ (f.val ((ι γ)⁻¹ * g)), fun k g => by
        show ρ γ (f.val _) = _ • ρ γ (f.val _)
        rw [← mul_assoc, ← map_smul]; exact congrArg _ (f.2 k _)⟩
      map_add' := fun _ _ => ArithmeticGroupCohomology.Fn.ext fun g => map_add _ _ _
      map_smul' := fun t f => ArithmeticGroupCohomology.Fn.ext fun g => by
        show ρ γ (ArithmeticGroupCohomology.transl N _ f.val _) = ArithmeticGroupCohomology.transl N _ (fun y => ρ γ (f.val ((ι γ)⁻¹ * y))) g
        rw [transl_map (ρ γ) _ (fun y => f.val ((ι γ)⁻¹ * y)), ArithmeticGroupCohomology.transl_left]; rfl }
  map_one' := LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by show ρ 1 (f.val _) = f.val g; simp
  map_mul' x y := LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by
    show ρ (x * y) (f.val _) = ρ x (ρ y (f.val _)); simp [mul_assoc]
abbrev coefficientModule (a : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) : Rep T Γ := Rep.of (coefficientRepresentation a ρ ι)
abbrev coefficientCohomology (a : L.Act T) (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (n : ℕ) : ModuleCat T := groupCohomology (coefficientModule a ρ ι) n
def matRep {δ : Type} [Fintype δ] [DecidableEq δ] (W : Γ →* Matrix δ δ S) : Representation S Γ (δ → S) :=
  (Matrix.toLinAlgEquiv' (R := S) (n := δ)).toAlgHom.toMonoidHom.comp W
end coef
section defs
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)
variable (S) in
def rightDerivative (Z : S.g) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => deriv (fun t => c (x.1 * S.ex Z t, x.2)) 0
def dExt (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  ∑ i, ((eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ rightDerivative S (S.Y i) c x + (eps ℂ i ⊗ₖ w.dW (S.Y i)) *ᵥ c x)
def dCod (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  ∑ i, (-(((eps ℂ i)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ rightDerivative S (S.Y i) c x) + ((eps ℂ i)ᵀ ⊗ₖ w.dW (S.Y i)) *ᵥ c x)
def flt (c : Frm G Gf ι δ) (a : δ) : LocallySymmetricDeRham.Frm G Gf ι := fun x P => ∑ b, w.W x.1 a b * c x (P, b)
def dualFlatFrameComponent (c : Frm G Gf ι δ) (a : δ) : LocallySymmetricDeRham.Frm G Gf ι := fun x P => ∑ b, (w.W x.1⁻¹)ᴴ a b * c x (P, b)
variable (S) in
def IsSmoothForm (c : Frm G Gf ι δ) : Prop := ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => c (x, y)
def HasFormDegree (k : ℕ) (c : Frm G Gf ι δ) : Prop := ∀ x p, p.1.card ≠ k → c x p = 0
def degreePart₂ (k : ℕ) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x p => if p.1.card = k then c x p else 0
def IsDual (w' : S.CoefficientSystem δ) : Prop := (∀ x, w'.W x = (w.W x⁻¹)ᵀ) ∧ ∀ Z, w'.dW Z = -(w.dW Z)ᵀ
variable (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf)
structure IsEquivariantForm (c : Frm G Gf ι δ) : Prop where
  eqK : ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ c (x.1 * k, x.2) = c x
  inv : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x
  lev : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x
def IsContinuousEquivariantForm (c : Frm G Gf ι δ) : Prop := IsEquivariantForm w Γ L c ∧ ∀ y, Continuous fun x => c (x, y)
def Form (c : Frm G Gf ι δ) : Prop := IsEquivariantForm w Γ L c ∧ IsSmoothForm S c
def IsExactForm (c : Frm G Gf ι δ) : Prop := ∃ β, Form w Γ L β ∧ dExt w β = c
def HasCompactSupportModLattice (c : Frm G Gf ι δ) : Prop := ∃ Q, IsCompact Q ∧ ∀ x, c x ≠ 0 → ∃ γ ∈ Γ, ∃ q ∈ Q, x = γ * q
def IsBoundedForm (c : Frm G Gf ι δ) : Prop := ∃ C, ∀ x, ‖c x‖ ≤ C
def heckeActionForm (t : MonoidAlgebra ℂ Gf) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x => ArithmeticGroupCohomology.transl _ t (fun y => c (x.1, y)) x.2
def formSmoothing (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (c : Frm G Gf ι δ) : Frm G Gf ι δ :=
  fun x => ∫ z, (complexify₂ (Φ z) ⊗ₖ w.W z) *ᵥ c (x.1 * z, x.2) ∂μ
def contractFlowGenerator (p : ParabolicData S) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun z => (contr (p.xi z.1) ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ c z
def pull (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (t : ℝ) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  (complexify₂ (Lam ((S.adp (p.kk x.1))ᵀ * (D t)ᵀ * S.adp (p.kk x.1))) ⊗ₖ w.W (x.1⁻¹ * (p.flow t x).1)) *ᵥ c (p.flow t x)
def htpy (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (R : ℝ) (c : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  ∫ t in (0 : ℝ)..R, pull w p D t (contractFlowGenerator p c) x
variable {Γ}
section cusps
variable {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S Γ Kf m)
def Dec (c : Frm G Gf ι δ) : Prop := ∀ N : ℝ, 0 ≤ N → ∃ B : ℝ, ∀ x, ‖c x‖ ≤ B ∧ ∀ j, ‖c x‖ ≤ B * Real.exp (-N * C.b j x)
def IsHighInCusp (j : Fin m) (T : ℝ) (x : G × Gf) : Prop := ∃ γ ∈ Γ, T < C.b j (γ * x)
def VanishesHighInCusps (T : ℝ) (c : Frm G Gf ι δ) : Prop := ∀ j x, IsHighInCusp C j T x → c x = 0
structure Flags where
  par : Finset (Fin m) → ParabolicData S
  mem : ∀ σ : Finset (Fin m), σ.Nonempty → ∀ x, x ∈ (par σ).P ↔ ∀ j ∈ σ, x ∈ (C.par j).P
  up : ∀ σ, ∀ j ∈ σ, ∀ x t, 0 ≤ t → C.b j x + t ≤ C.b j ((par σ).flow t x)
  flag : ∀ (σ : Finset (Fin m)) T x, 0 ≤ T → (∀ j ∈ σ, IsHighInCusp C j T x) → ∃ γ ∈ Γ, ∀ j ∈ σ, T < C.b j (γ * x)
end cusps
variable (Γ) in
def parabolicRationalPoints (p : ParabolicData S) : Subgroup (G × Gf) := Γ ⊓ p.P.comap (MonoidHom.fst G Gf)
structure InvariantRegionFamily (Γ : Subgroup (G × Gf)) (K : Subgroup G) (Kf : Subgroup Gf) (R : ℝ → G × Gf → Prop) : Prop where
  anti : ∀ T T' x, T ≤ T' → R T' x → R T x
  inv : ∀ T, ∀ γ ∈ Γ, ∀ x, R T (γ * x) ↔ R T x
  right : ∀ T, ∀ k ∈ K, ∀ u ∈ Kf, ∀ x : G × Gf, R T (x.1 * k, x.2 * u) ↔ R T x
  lip : ∀ Q : Set (G × Gf), IsCompact Q → ∃ c : ℝ, 0 ≤ c ∧ ∀ T x, ∀ q ∈ Q, R (T + c) x → R T (x * q)
variable (Γ) in
def Kill (R : ℝ → G × Gf → Prop) (τ : MonoidAlgebra ℂ Gf) : Prop := ∀ β T, Form w Γ L β → (∀ x, R T x → dExt w β x = 0) →
  ∃ η T', Form w Γ L η ∧ ∀ x, R T' x → heckeActionForm τ β x = dExt w η x
variable (Γ) in
def MakesClosedFormsExact (τ : MonoidAlgebra ℂ Gf) : Prop := ∀ c, Form w Γ L c → dExt w c = 0 → IsExactForm w Γ L (heckeActionForm τ c)
variable (Γ) in
abbrev latticeCoefficientCohomology {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf} (a : L.Act T) (k : ℕ) : ModuleCat T :=
  coefficientCohomology a (matRep (w.W.comp ((MonoidHom.fst G Gf).comp Γ.subtype))) ((MonoidHom.snd G Gf).comp Γ.subtype) k
variable (Γ) in
structure ClMap {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf} (a : L.Act T) (k : ℕ)
    (cl : Frm G Gf ι δ → latticeCoefficientCohomology w Γ a k) : Prop where
  lin : ∀ c c' (s : ℂ), Form w Γ L c → HasFormDegree k c → dExt w c = 0 → Form w Γ L c' → HasFormDegree k c' → dExt w c' = 0 →
    cl (s • c + c') = algebraMap ℂ T s • cl c + cl c'
  surj : ∀ x, ∃ c, Form w Γ L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ cl c = x
  ker : ∀ c, Form w Γ L c → HasFormDegree k c → dExt w c = 0 → (cl c = 0 ↔ IsExactForm w Γ L c)
  hk : ∀ c t, Form w Γ L c → HasFormDegree k c → dExt w c = 0 → cl (heckeActionForm (a.op t) c) = t • cl c
variable (g : Glob G Gf)
def formInnerProduct (c c' : Frm G Gf ι δ) : ℂ := ∫ x in g.D, ∑ p, c (g.e x) p * conj (c' (g.e x) p) ∂g.μ
def SqI (c : Frm G Gf ι δ) : Prop := MemLp (fun x => c (g.e x)) 2 (g.μ.restrict g.D)
def SmoothedCuspFormRapidDecay {Kf : Subgroup Gf} {m : ℕ} (C : Cusps S (latticeImage g) Kf m) : Prop := ∀ (a : G → ℂ) (f : Gf → ℂ), HasCompactSupport a →
  UnitaryBaseChange.IsLocallySmoothRestriction S.toLG a → IsLocallyConstantCompactSupport₂ f → ∀ N : ℝ, 0 ≤ N → ∃ B : ℝ, ∀ φ : C2S g.Γ g.μ g.D g.𝒩, ∀ y,
    ‖∫ x, g.tensorTestFunction₂ a f x * φ.1 (y * x) ∂g.μ‖ ≤ B * ‖EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ‖ ∧
    ∀ j, ‖∫ x, g.tensorTestFunction₂ a f x * φ.1 (y * x) ∂g.μ‖ ≤ B * ‖EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ‖ * Real.exp (-N * C.b j (g.e y))
structure Harm (M : AutomorphicComparison.Rp Gf) (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) : Prop where
  inj : Function.Injective i
  range : ∀ c, c ∈ LinearMap.range i ↔ c ∈ w.RelativeLieCochains g.π1 ∧ ∀ p, c p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2 ∧ S.SmV g.π1 (c p) ∧
    ∑ j, S.DL g.π1 (S.Y j) (S.DL g.π1 (S.Y j) (c p)) - ∑ a, S.DL g.π1 (S.X a) (S.DL g.π1 (S.X a) (c p)) = (w.cas : ℂ) • c p
  eqv : ∀ x y p, i (M.π x y) p = g.π.ρ (g.j2 x) (i y p)
  hm : IsSmoothAdmissibleUnitarisable M
  span : ⨆ Z ∈ {Z | g.π.IrrSub Z}, (Submodule.pi Set.univ fun _ => Z).comap i = ⊤
  closed : ∀ Z, g.π.IrrSub Z → (∃ y, y ≠ 0 ∧ ∀ p, i y p ∈ Z) → ∀ c ∈ w.RelativeLieCochains g.π1, (∀ p, c p ∈ Z ∧ c p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) →
    c ∈ LinearMap.range i ∧ w.d g.π1 c = 0
theorem Harm.of {s₀ M i I} (h : IsHarm g w s₀ M i I) : Harm w g M i := ⟨h.inj, h.range, h.eqv, h.hm, h.span, h.closed⟩
structure HarmonicRepresentatives {M : AutomorphicComparison.Rp Gf} (i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) (h : M.Y →ₗ[ℂ] Frm G Gf ι δ) : Prop where
  rep : ∀ y p, Repr g (i y p) fun x => h y x p
  sm : ∀ y, IsSmoothForm S (h y)
  eqK : ∀ y, ∀ k ∈ S.K, ∀ x : G × Gf, (complexify₂ (Lam (S.adp k)) ⊗ₖ w.W k) *ᵥ h y (x.1 * k, x.2) = h y x
  eqv : ∀ u y (x : G × Gf), h (M.π u y) x = h y (x.1, x.2 * u)
  inj : Function.Injective h
  cl : ∀ y, dExt w (h y) = 0 ∧ dCod w (h y) = 0
def IsOrthogonalToCuspForms (c : Frm G Gf ι δ) : Prop := ∀ p, ∀ φ ∈ SymplecticTransfer.C2 g.Γ g.𝒩 g.μ g.D, ∫ x in g.D, c (g.e x) p * conj (φ x) ∂g.μ = 0
end defs
end AutomorphicCohomology
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
def CohIso : Prop := (∀ (T Γ Γ' : Type) [CommRing T] [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (M : Rep T Γ) (M' : Rep T Γ')
    (φ : M.V ≃ₗ[T] M'.V), (∀ γ x, φ (M.ρ γ x) = M'.ρ (e γ) (φ x)) → ∀ k, Nonempty (groupCohomology M k ≃ₗ[T] groupCohomology M' k)) ∧
  (∀ (T Γ J : Type) [CommRing T] [Group Γ] [Fintype J] (M : Rep T Γ) (M' : J → Rep T Γ) (p : ∀ j, M ⟶ M' j) (s : ∀ j, M' j ⟶ M),
    (∀ x, ∑ j, (s j).hom ((p j).hom x) = x) → ∀ k, ∃ f : groupCohomology M k →ₗ[T] ∀ j, groupCohomology (M' j) k, Function.Injective f) ∧
  ∀ (T Γ J : Type) [CommRing T] [Group Γ] (M : Rep T Γ) (M' : J → Rep T Γ) (p : ∀ j, M ⟶ M' j),
    (Function.Bijective fun x j => (p j).hom x) → ∀ k, Nonempty (groupCohomology M k ≃ₗ[T] ∀ j, groupCohomology (M' j) k)
def ZSplit : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (M : Rep T Γ),
  Nonempty (groupCohomology (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)) M) 0 ≃ₗ[T] groupCohomology M 0) ∧ ∀ k,
  Nonempty (groupCohomology (Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)) M) (k + 1) ≃ₗ[T]
    groupCohomology M (k + 1) × groupCohomology M k)
def NilExt : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (t : T) (n : ℕ),
  (∀ b ≤ n, ∀ x : groupCohomology (Rep.res N.subtype M) b, t • x = 0) → ∀ x : groupCohomology M n, t ^ (n + 1) • x = 0
def TwChar : Prop := ∀ (S T 𝒢 Γ N : Type) [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
  (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ), (∀ u ∈ L.K, ν u = 1) → ∃ a' : L.Act T,
    (∀ t g, (a'.op t).coeff g = ((ν g)⁻¹ : Sˣ) * (a.op t).coeff g) ∧ ∀ (ρ ρ' : Representation S Γ N) (ι : Γ →* 𝒢),
      (∀ γ x, ρ' γ x = (ν (ι γ) : S) • ρ γ x) → ∀ k, Nonempty (coefficientCohomology a ρ ι k ≃ₗ[T] coefficientCohomology a' ρ' ι k)
def ResAct : Prop := ∀ (S T T' 𝒢 Γ N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group 𝒢] [Group Γ]
  [AddCommGroup N] [Module S N] (L : Level S 𝒢) (a : L.Act T) (a' : L.Act T') (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (k : ℕ),
  ∃ e : coefficientCohomology a ρ ι k ≃+ coefficientCohomology a' ρ ι k, ∀ t t', a.op t - a'.op t' ∈ L.ideal → ∀ x, e (t • x) = t' • e x
def ModuleLyingOver₂ : Prop := ∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] [AddCommGroup M] [Module B M]
  (φ : A →ₐ[ℂ] B) (θ : A →ₐ[ℂ] ℂ), φ.toRingHom.IsIntegral → (∀ θ' : B →ₐ[ℂ] ℂ, θ'.comp φ = θ → LocalisationVanishes (RingHom.ker θ') M) →
  ∃ t, θ t ≠ 0 ∧ ∀ x : M, φ t • x = 0
def ProdKill : Prop := ∀ (T T' 𝒢 𝒢' Γ Γ' N : Type) [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
  [Group Γ] [Group Γ'] [AddCommGroup N] [Module ℂ N] (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢')
  (ρ : Representation ℂ (Γ × Γ') N) (b : (Level.triv ℂ (K.prod K')).Act T') (n : ℕ),
  (∀ (a : (Level.triv ℂ K).Act T) t t', b.op t' - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
    (∀ k ≤ n, ∀ x : coefficientCohomology a (ρ.comp (MonoidHom.inl Γ Γ')) ι k, t • x = 0) → ∀ x : coefficientCohomology b ρ (ι.prodMap ι') n, t' ^ (n + 1) • x = 0) ∧
  ∀ (a : (Level.triv ℂ K').Act T) t t', b.op t' - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal →
    (∀ k ≤ n, ∀ x : coefficientCohomology a (ρ.comp (MonoidHom.inr Γ Γ')) ι' k, t • x = 0) → ∀ x : coefficientCohomology b ρ (ι.prodMap ι') n, t' ^ (n + 1) • x = 0
structure AbPar {Q M 𝒬 ℳ κ δ : Type} [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬) (W : Q →* Matrix δ δ ℂ)
    (ad : M →* Matrix κ κ ℝ) (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix δ δ ℂ) : Prop where
  sec : ∀ m, π (σ m) = m
  cmp : ∀ q, p (ι q) = ι' (π q)
  surj : Function.Surjective p
  add : ∀ n n', u (n * n') = u n + u n'
  inj : Function.Injective u
  cj : ∀ q (n n' : π.ker), n'.1 = q * n.1 * q⁻¹ → u n' = (ad (π q)).mulVec (u n)
  lat : ∀ g, ∃ b : Module.Basis κ ℝ (κ → ℝ), ∀ y, y ∈ Submodule.span ℤ (Set.range b) ↔ ∃ n : π.ker, u n = y ∧ g⁻¹ * ι n * g ∈ K
  dense : ∀ g, ∀ x ∈ p.ker, ∃ n : π.ker, g⁻¹ * ((ι n)⁻¹ * x) * g ∈ K
  act : ∀ n : π.ker, W n = U (u n)
  hom : ∀ y y', U (y + y') = U y * U y'
  eqv : ∀ m y, W (σ m) * U y = U ((ad m).mulVec y) * W (σ m)
  pol : ∀ a b, ∃ P : MvPolynomial κ ℂ, ∀ y, U y a b = MvPolynomial.eval (fun i => (y i : ℂ)) P
def PolRes : Prop := ∀ (T Q M 𝒬 ℳ κ δ : Type) [CommRing T] [Algebra ℂ T] [Group Q] [Group M] [Group 𝒬] [Group ℳ] [Fintype κ]
  [LinearOrder κ] [Fintype δ] [DecidableEq δ] (ι : Q →* 𝒬) (ι' : M →* ℳ) (π : Q →* M) (σ : M →* Q) (p : 𝒬 →* ℳ) (K : Subgroup 𝒬)
  (W : Q →* Matrix δ δ ℂ) (ad : M →* Matrix κ κ ℝ) u U (W' : M →* Matrix (Finset κ × δ) (Finset κ × δ) ℂ)
  (a : (Level.triv ℂ K).Act T) (a' : (Level.triv ℂ (K.map p)).Act T) (t : T) (n : ℕ), AbPar ι ι' π σ p K W ad u U →
  (∀ m, W' m = Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad m⁻¹).transpose)) (W (σ m))) →
  (∀ s, a'.op s - MonoidAlgebra.mapDomain p (a.op s) ∈ (Level.triv ℂ (K.map p)).ideal) →
  (∀ k ≤ n, ∀ x : coefficientCohomology a' (matRep W') ι' k, t • x = 0) → ∀ x : coefficientCohomology a (matRep W) ι n, t ^ (n + 1) • x = 0
end AutomorphicCohomology
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level LocalisationVanishes Fn transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.CharacterTwistCohomology
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]

def twist (ν : 𝒢 →* Sˣ) : MonoidAlgebra S 𝒢 →ₐ[S] MonoidAlgebra S 𝒢 :=
  MonoidAlgebra.lift S _ 𝒢
    { toFun := fun g => MonoidAlgebra.single g (ν g : S)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun x y => by simp [MonoidAlgebra.single_mul_single] }

theorem twist_single (ν : 𝒢 →* Sˣ) (g : 𝒢) (c : S) :
    twist ν (MonoidAlgebra.single g c) = MonoidAlgebra.single g (c * (ν g : S)) := by
  simp [twist, MonoidAlgebra.lift_single, MonoidAlgebra.smul_single]

theorem twist_coeff (ν : 𝒢 →* Sˣ) (x : MonoidAlgebra S 𝒢) (g : 𝒢) :
    (twist ν x).coeff g = (ν g : S) * x.coeff g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht, mul_add]
  | single h c =>
    rw [twist_single]
    by_cases e : h = g
    · subst e
      simp [mul_comm]
    · simp [e]

theorem twist_inv (ν : 𝒢 →* Sˣ) (x : MonoidAlgebra S 𝒢) : twist ν (twist ν⁻¹ x) = x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [twist_coeff, twist_coeff, ← mul_assoc, ← Units.val_mul, MonoidHom.inv_apply]
  simp

theorem inv_twist (ν : 𝒢 →* Sˣ) (x : MonoidAlgebra S 𝒢) : twist ν⁻¹ (twist ν x) = x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  rw [twist_coeff, twist_coeff, ← mul_assoc, ← Units.val_mul, MonoidHom.inv_apply]
  simp

theorem twist_ideal (L : Level S 𝒢) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) {x : MonoidAlgebra S 𝒢}
    (hx : x ∈ L.ideal) : twist ν x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [map_sub, twist_single, twist_single, hν k.1 k.2]
    have h : MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 (L.χ k).val ∈ L.ideal :=
      Ideal.subset_span ⟨k, rfl⟩
    simpa using h
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hx

variable {T : Type} [CommRing T] [Algebra S T]

def twAct (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) : L.Act T where
  op t := twist ν⁻¹ (a.op t)
  mem t x hx := by
    have hν' : ∀ u ∈ L.K, ν⁻¹ u = 1 := fun u hu => by simp [hν u hu]
    have h1 := twist_ideal L ν hν hx
    have h2 := twist_ideal L ν⁻¹ hν' (a.mem t _ h1)
    rw [map_mul] at h2
    rwa [inv_twist] at h2
  add s t := by
    have hν' : ∀ u ∈ L.K, ν⁻¹ u = 1 := fun u hu => by simp [hν u hu]
    have := twist_ideal L ν⁻¹ hν' (a.add s t)
    simpa only [map_sub, map_add] using this
  mul s t := by
    have hν' : ∀ u ∈ L.K, ν⁻¹ u = 1 := fun u hu => by simp [hν u hu]
    have := twist_ideal L ν⁻¹ hν' (a.mul s t)
    simpa only [map_sub, map_mul] using this
  alg s := by
    have hν' : ∀ u ∈ L.K, ν⁻¹ u = 1 := fun u hu => by simp [hν u hu]
    have := twist_ideal L ν⁻¹ hν' (a.alg s)
    simpa only [map_sub, AlgHom.commutes] using this

variable {N : Type} [AddCommGroup N] [Module S N]

theorem transl_twist (ν : 𝒢 →* Sˣ) (x : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    transl N (twist ν⁻¹ x) (fun y => (ν y : S) • f y) g = (ν g : S) • transl N x f g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c =>
    rw [twist_single, ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single, smul_smul, smul_smul, map_mul, Units.val_mul,
      MonoidHom.inv_apply]
    congr 1
    have : ((ν h)⁻¹ : Sˣ).val * (ν h : S) = 1 := by rw [← Units.val_mul]; simp
    calc c * ((ν h)⁻¹ : Sˣ).val * ((ν g : S) * (ν h : S))
        = c * (ν g : S) * (((ν h)⁻¹ : Sˣ).val * (ν h : S)) := by ring
      _ = (ν g : S) * c := by rw [this]; ring

def twFn (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) :
    Fn a N →ₗ[T] Fn (twAct L a ν hν) N where
  toFun f := ⟨fun g => (ν g : S) • f.val g, fun k g => by
    show (ν (g * k) : S) • f.val (g * k) = _ • (ν g : S) • f.val g
    rw [map_mul, hν k.1 k.2, mul_one, smul_comm]
    exact congrArg _ (f.2 k g)⟩
  map_add' f f' := Fn.ext fun g => smul_add _ (f.val g) (f'.val g)
  map_smul' t f := Fn.ext fun g => (transl_twist ν (a.op t) f.val g).symm

theorem twFn_val (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) (f : Fn a N) (g : 𝒢) :
    (twFn L a ν hν f).val g = (ν g : S) • f.val g := rfl

theorem twFn_bij (L : Level S 𝒢) (a : L.Act T) (ν : 𝒢 →* Sˣ) (hν : ∀ u ∈ L.K, ν u = 1) :
    Function.Bijective (twFn (N := N) L a ν hν) := by
  have hi : ∀ (g : 𝒢) (v : N), ((ν g)⁻¹ : Sˣ).val • (ν g : S) • v = v := fun g v => by
    rw [smul_smul, ← Units.val_mul]; simp
  have hi' : ∀ (g : 𝒢) (v : N), (ν g : S) • ((ν g)⁻¹ : Sˣ).val • v = v := fun g v => by
    rw [smul_smul, ← Units.val_mul]; simp
  refine ⟨fun f f' h => Fn.ext fun g => ?_, fun f => ?_⟩
  · have := congrArg (fun u => ((ν g)⁻¹ : Sˣ).val • u.val g) h
    simpa only [twFn_val, hi] using this
  · refine ⟨⟨fun g => ((ν g)⁻¹ : Sˣ).val • f.val g, fun k g => ?_⟩, Fn.ext fun g => ?_⟩
    · show ((ν (g * k))⁻¹ : Sˣ).val • f.val (g * k) = _ • ((ν g)⁻¹ : Sˣ).val • f.val g
      rw [map_mul, hν k.1 k.2, mul_one, smul_comm]
      exact congrArg _ (f.2 k g)
    · exact hi' g _

theorem linEquiv_coh {Γ : Type} [Group Γ] (A B : Rep T Γ) (e : A.V ≃ₗ[T] B.V) (h : ∀ g x, e (A.ρ g x) = B.ρ g (e x))
    (k : ℕ) : Nonempty (groupCohomology A k ≃ₗ[T] groupCohomology B k) := by
  let r : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) A B := ⟨e.toLinearMap, h⟩
  let r' : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) B A := ⟨e.symm.toLinearMap, fun g x => by
    apply e.injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [show (MonoidHom.id Γ) g = g from rfl, h]
    simp⟩
  let iA : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) A A := ⟨LinearMap.id, fun _ _ => rfl⟩
  let iB : ArithmeticGroupCohomology.HochschildSerrePairMaps.EquivariantRepMap (MonoidHom.id Γ) B B := ⟨LinearMap.id, fun _ _ => rfl⟩
  refine ⟨LinearEquiv.ofLinearMap (r.coh k) (r'.coh k) (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)⟩
  · exact (ArithmeticGroupCohomology.HochschildSerrePairMaps.coh_comp r' r iB (fun _ => rfl) (fun x => e.apply_symm_apply x) k x).trans
      (ArithmeticGroupCohomology.HochschildSerrePairMaps.coh_id iB (fun _ => rfl) (fun _ => rfl) k x)
  · exact (ArithmeticGroupCohomology.HochschildSerrePairMaps.coh_comp r r' iA (fun _ => rfl) (fun x => e.symm_apply_apply x) k x).trans
      (ArithmeticGroupCohomology.HochschildSerrePairMaps.coh_id iA (fun _ => rfl) (fun _ => rfl) k x)

theorem twChar : TwChar := by
  intro S T 𝒢 Γ N _ _ _ _ _ _ _ L a ν hν
  refine ⟨twAct L a ν hν, fun t g => ?_, fun ρ ρ' ι hρ k => ?_⟩
  · show (twist ν⁻¹ (a.op t)).coeff g = _
    rw [twist_coeff, MonoidHom.inv_apply]
  · refine linEquiv_coh (coefficientModule a ρ ι) (coefficientModule (twAct L a ν hν) ρ' ι)
      (LinearEquiv.ofBijective (twFn L a ν hν) (twFn_bij L a ν hν)) (fun γ f => ?_) k
    refine Subtype.ext (funext fun g => ?_)
    show (ν g : S) • ρ γ (f.val ((ι γ)⁻¹ * g)) = ρ' γ ((ν ((ι γ)⁻¹ * g) : S) • f.val ((ι γ)⁻¹ * g))
    rw [hρ, map_smul, smul_smul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

end AutomorphicCohomology.CharacterTwistCohomology
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level LocalisationVanishes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.LyingOverRestrictedAction

theorem moduleLyingOver : ModuleLyingOver₂ := by
  intro A B M _ _ _ _ _ _ φ θ hi hd
  by_contra hcon
  push Not at hcon
  have hJ : ∀ t, (∀ x : M, φ t • x = 0) → θ t = 0 := by
    intro t ht
    by_contra h
    obtain ⟨x, hx⟩ := hcon t h
    exact hx (ht x)
  let I : Ideal B := Module.annihilator B M
  let ψ : A →+* B ⧸ I := (Ideal.Quotient.mk I).comp φ.toRingHom
  letI : Algebra A (B ⧸ I) := ψ.toAlgebra
  have hint : Algebra.IsIntegral A (B ⧸ I) := ⟨fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, he⟩ := hi b
    refine ⟨p, hp, ?_⟩
    have := Polynomial.hom_eval₂ p φ.toRingHom (Ideal.Quotient.mk I) b
    rw [he, map_zero] at this
    exact this.symm⟩
  let m : Ideal A := RingHom.ker θ
  haveI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective θ fun c => ⟨algebraMap ℂ A c, θ.commutes c⟩
  have hker : RingHom.ker (algebraMap A (B ⧸ I)) ≤ m := fun a ha => by
    apply hJ
    intro x
    have : φ a ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 ha
    exact Module.mem_annihilator.1 this x
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
  let Q' : Ideal B := Q.comap (Ideal.Quotient.mk I)
  haveI hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  letI : Field (B ⧸ Q') := Ideal.Quotient.field Q'
  let p : B →ₐ[ℂ] B ⧸ Q' := Ideal.Quotient.mkₐ ℂ Q'
  have hmem : ∀ a, a ∈ m → φ a ∈ Q' := fun a ha => by
    rw [← hQ] at ha
    exact ha
  have hθ : ∀ a, p (φ a) = algebraMap ℂ (B ⧸ Q') (θ a) := fun a => by
    have h1 : a - algebraMap ℂ A (θ a) ∈ m := by
      show θ _ = 0
      simp
    have h2 := hmem _ h1
    rw [map_sub, AlgHom.commutes] at h2
    have h3 : p (φ a - algebraMap ℂ B (θ a)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h2
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h3
    exact h3
  have hF : Algebra.IsIntegral ℂ (B ⧸ Q') := ⟨fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq, he⟩ := hi b
    refine ⟨q.map θ.toRingHom, hq.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap ℂ (B ⧸ Q')).comp θ.toRingHom = (p : B →+* B ⧸ Q').comp φ.toRingHom :=
      RingHom.ext fun a => (hθ a).symm
    rw [h1]
    have := Polynomial.hom_eval₂ q φ.toRingHom (p : B →+* B ⧸ Q') b
    rw [he, map_zero] at this
    exact this.symm⟩
  have bij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := B ⧸ Q')
  let eq : ℂ ≃ₐ[ℂ] B ⧸ Q' := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ Q')) bij
  let θ' : B →ₐ[ℂ] ℂ := (eq.symm : (B ⧸ Q') →ₐ[ℂ] ℂ).comp p
  have hc : θ'.comp φ = θ := AlgHom.ext fun a => by
    show eq.symm (p (φ a)) = θ a
    rw [hθ]
    exact eq.symm_apply_apply (θ a)
  obtain ⟨b, hb, hk⟩ := hd θ' hc
  apply hb
  have h1 : b ∈ I := Module.mem_annihilator.2 hk
  have h2 : p b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (by
    show Ideal.Quotient.mk I b ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h1]
    exact Q.zero_mem)
  show eq.symm (p b) = 0
  rw [h2, map_zero]

theorem resAct : ResAct := by
  intro S T T' 𝒢 Γ N _ _ _ _ _ _ _ _ _ L a a' ρ ι k
  let φ : (coefficientModule a ρ ι).V ≃+ (coefficientModule a' ρ ι).V := AddEquiv.refl (L.sub N)
  obtain ⟨E, hE⟩ := CocycleAdditiveEquivalence.addEquiv_coh (coefficientModule a ρ ι) (coefficientModule a' ρ ι) φ (fun _ _ => rfl) k
  refine ⟨E, fun t t' h x => hE t t' (fun f => ?_) x⟩
  exact Subtype.ext (Level.Act.congr N h (f : L.sub N).2)

end AutomorphicCohomology.LyingOverRestrictedAction
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.ProductCohomologyBijection
variable {T G H : Type} [CommRing T] [Group G] [Group H]

def toR {A B : Rep T G} (p : A ⟶ B) : EquivariantRepMap (MonoidHom.id G) A B :=
  ⟨p.hom.toLinearMap, fun g x => by
    have := congrArg (fun f => f x) (p.hom.isIntertwining' g)
    exact this⟩

theorem pi_surj (A : Rep T G) (n : ℕ) (x : groupCohomology A n) : ∃ z, π A n z = x :=
  (ModuleCat.epi_iff_surjective (π A n)).1 inferInstance x

theorem i_inj (A : Rep T G) (n : ℕ) : Function.Injective (iCocycles A n) :=
  (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance

theorem kill {A : Rep T G} (t : T) (h : ∀ v : A.V, t • v = 0) (n : ℕ) (x : groupCohomology A n) : t • x = 0 := by
  obtain ⟨z, rfl⟩ := pi_surj A n x
  have h0 : t • z = 0 := by
    apply i_inj A n
    have e1 : iCocycles A n (t • z) = t • iCocycles A n z := (iCocycles A n).hom.map_smul t z
    rw [e1, (iCocycles A n).hom.map_zero]
    funext g
    exact h _
  have e2 : t • π A n z = π A n (t • z) := ((π A n).hom.map_smul t z).symm
  rw [e2, h0]
  exact (π A n).hom.map_zero

theorem i_map {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) (n : ℕ) (z : cocycles A n) (g : Fin n → G) :
    (iCocycles B n (cocyclesMap (MonoidHom.id G) φ.hom n z) : (Fin n → G) → B.V) g =
      φ.l ((iCocycles A n z : (Fin n → G) → A.V) g) := by
  have := congr($(HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) φ.hom) n).hom z)
  exact congrFun this g

theorem coh_pi' {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) (n : ℕ) (z : cocycles A n) :
    φ.coh n (π A n z) = π B n (cocyclesMap (MonoidHom.id G) φ.hom n z) :=
  π_map_apply (MonoidHom.id G) φ.hom n z

theorem coh_sum {J : Type} (s : Finset J) {A B : Rep T G} (φ : J → EquivariantRepMap (MonoidHom.id G) A B)
    (ψ : EquivariantRepMap (MonoidHom.id G) A B) (h : ∀ v, ∑ j ∈ s, (φ j).l v = ψ.l v) (n : ℕ) (x : groupCohomology A n) :
    ∑ j ∈ s, (φ j).coh n x = ψ.coh n x := by
  obtain ⟨z, rfl⟩ := pi_surj A n x
  simp only [coh_pi']
  have e : π B n (∑ j ∈ s, cocyclesMap (MonoidHom.id G) (φ j).hom n z) =
      ∑ j ∈ s, π B n (cocyclesMap (MonoidHom.id G) (φ j).hom n z) := map_sum (π B n).hom _ _
  rw [← e]
  congr 1
  apply i_inj B n
  have e1 : iCocycles B n (∑ j ∈ s, cocyclesMap (MonoidHom.id G) (φ j).hom n z) =
      ∑ j ∈ s, iCocycles B n (cocyclesMap (MonoidHom.id G) (φ j).hom n z) := map_sum (iCocycles B n).hom _ _
  rw [e1]
  funext g
  have e2 : (∑ j ∈ s, iCocycles B n (cocyclesMap (MonoidHom.id G) (φ j).hom n z) : (Fin n → G) → B.V) g =
      ∑ j ∈ s, (iCocycles B n (cocyclesMap (MonoidHom.id G) (φ j).hom n z) : (Fin n → G) → B.V) g :=
    Finset.sum_apply _ _ _
  rw [e2, i_map ψ, Finset.sum_congr rfl (fun j _ => i_map (φ j) n z g)]
  exact h _

def cohEquiv {A : Rep T H} {B : Rep T G} (e : G ≃* H) (φ : EquivariantRepMap e.toMonoidHom A B) (ψ : EquivariantRepMap e.symm.toMonoidHom B A)
    (h1 : ∀ x, ψ.l (φ.l x) = x) (h2 : ∀ x, φ.l (ψ.l x) = x) (n : ℕ) :
    groupCohomology A n ≃ₗ[T] groupCohomology B n :=
  LinearEquiv.ofLinearMap (φ.coh n) (ψ.coh n)
    (LinearMap.ext fun x => (coh_comp ψ φ (⟨LinearMap.id, fun _ _ => rfl⟩ : EquivariantRepMap (MonoidHom.id G) B B)
      (fun x => by simp) h2 n x).trans (coh_id _ (fun _ => rfl) (fun _ => rfl) n x))
    (LinearMap.ext fun x => (coh_comp φ ψ (⟨LinearMap.id, fun _ _ => rfl⟩ : EquivariantRepMap (MonoidHom.id H) A A)
      (fun x => by simp) h1 n x).trans (coh_id _ (fun _ => rfl) (fun _ => rfl) n x))

abbrev dd (A : Rep T G) (n : ℕ) : ((Fin n → G) → A.V) →ₗ[T] ((Fin (n + 1) → G) → A.V) :=
  ((inhomogeneousCochains A).d n (n + 1)).hom

theorem d_map {A B : Rep T G} (φ : EquivariantRepMap (MonoidHom.id G) A B) (n : ℕ) (y : (Fin n → G) → A.V) :
    dd B n (fun g => φ.l (y g)) = fun g => φ.l (dd A n y g) := by
  have := congr($((cochainsMap (MonoidHom.id G) φ.hom).comm n (n + 1)).hom y)
  exact this

theorem d_cyc (A : Rep T G) (n : ℕ) (z : cocycles A n) : dd A n (iCocycles A n z) = 0 :=
  congr($((inhomogeneousCochains A).iCycles_d n (n + 1)).hom z)

theorem exists_iCocycles_eq_of_dd_eq_zero (A : Rep T G) (n : ℕ) (w : (Fin n → G) → A.V) (h : dd A n w = 0) :
    ∃ z, (iCocycles A n z : (Fin n → G) → A.V) = w := by
  have h' : inhomogeneousCochains.d A n w = 0 := by
    rw [← h, dd, inhomogeneousCochains.d_def]
  exact ⟨cocyclesMk w h', iCocycles_mk w h'⟩

theorem bd (A : Rep T G) (n : ℕ) (z : cocycles A (n + 1)) (h : π A (n + 1) z = 0) :
    ∃ y : (Fin n → G) → A.V, dd A n y = iCocycles A (n + 1) z := by
  let K := inhomogeneousCochains A
  have hp : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  have hc := K.homologyIsCokernel n (n + 1) hp
  let S := ShortComplex.mk (K.toCycles n (n + 1)) (K.homologyπ (n + 1)) (K.toCycles_comp_homologyπ n (n + 1))
  have hS : S.Exact := S.exact_of_g_is_cokernel hc
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS z h
  refine ⟨y, ?_⟩
  rw [← hy]
  exact congr($(K.toCycles_i n (n + 1)).hom y).symm

theorem bd' (A : Rep T G) (n : ℕ) (z : cocycles A (n + 1)) (y : (Fin n → G) → A.V)
    (h : dd A n y = iCocycles A (n + 1) z) : π A (n + 1) z = 0 := by
  let K := inhomogeneousCochains A
  have e : K.toCycles n (n + 1) y = z := by
    apply i_inj A (n + 1)
    rw [← h]
    exact congr($(K.toCycles_i n (n + 1)).hom y)
  rw [← e]
  exact congr($(K.toCycles_comp_homologyπ n (n + 1)).hom y)

theorem prod_bij {J : Type} {M : Rep T G} {M' : J → Rep T G} (P : ∀ j, EquivariantRepMap (MonoidHom.id G) M (M' j))
    (hb : Function.Bijective fun x j => (P j).l x) (n : ℕ) :
    Function.Bijective (LinearMap.pi fun j => (P j).coh n) := by
  let q : (∀ j, (M' j).V) → M.V := Function.surjInv hb.2
  have hq : ∀ f j, (P j).l (q f) = f j := fun f j => congrFun (Function.surjInv_eq hb.2 f) j
  have jinj : ∀ v v', (∀ j, (P j).l v = (P j).l v') → v = v' := fun v v' h => hb.1 (funext h)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hx' : ∀ j, (P j).coh n x = 0 := fun j => congrFun hx j
    cases n with
    | zero =>
      apply cohomologyZeroIncl_injective M
      rw [(cohomologyZeroIncl M).map_zero]
      apply jinj
      intro j
      rw [← cohomologyZeroIncl_coh, hx', (cohomologyZeroIncl _).map_zero, (P j).l.map_zero]
    | succ n =>
      obtain ⟨z, rfl⟩ := pi_surj M _ x
      have h1 := fun j => bd (M' j) n _ ((coh_pi' (P j) _ z).symm.trans (hx' j))
      choose y hy using h1
      refine bd' M n z (fun g => q fun j => y j g) ?_
      funext g
      apply jinj
      intro j
      have e1 := congrFun (d_map (P j) n (fun g => q fun j => y j g)) g
      refine e1.symm.trans ?_
      have e2 : (fun g => (P j).l (q fun j => y j g)) = y j := funext fun g => hq _ j
      rw [e2, hy j]
      exact i_map (P j) _ z g
  · intro Y
    have h1 := fun j => pi_surj (M' j) n (Y j)
    choose z hz using h1
    have hw : dd M n (fun g => q fun j => (iCocycles (M' j) n (z j) : (Fin n → G) → (M' j).V) g) = 0 := by
      funext g
      apply jinj
      intro j
      have e1 := congrFun (d_map (P j) n (fun g => q fun j => (iCocycles (M' j) n (z j) : (Fin n → G) → (M' j).V) g)) g
      refine e1.symm.trans ?_
      have e2 : (fun g => (P j).l (q fun j => (iCocycles (M' j) n (z j) : (Fin n → G) → (M' j).V) g)) =
          iCocycles (M' j) n (z j) := funext fun g => hq _ j
      rw [e2, d_cyc]
      exact ((P j).l.map_zero).symm
    obtain ⟨c, hc⟩ := exists_iCocycles_eq_of_dd_eq_zero M n _ hw
    refine ⟨π M n c, funext fun j => ?_⟩
    refine (coh_pi (P j) n c (z j) fun g => ?_).trans (hz j)
    have e3 : (iCocycles M n c : (Fin n → G) → M.V) (fun i => MonoidHom.id G (g i)) =
        q fun j => (iCocycles (M' j) n (z j) : (Fin n → G) → (M' j).V) g := congrFun hc g
    rw [e3, hq]

end AutomorphicCohomology.ProductCohomologyBijection
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.NilpotentExtensionBound
variable {T X A : Type} [CommRing T] [AddCommGroup X] [Module T X] [AddCommGroup A] [Module T A]

theorem pow_succ_smul_eq_zero_of_isBoundedForm {U V : Submodule T X} (h : ArithmeticGroupCohomology.HochschildSerrePairMaps.IsQuotientBoundedBy U V A) (t : T) (hA : ∀ a : A, t • a = 0) (m : ℕ)
    (hU : ∀ u ∈ U, t ^ m • u = 0) : ∀ v ∈ V, t ^ (m + 1) • v = 0 := by
  obtain ⟨R, hR, hR'⟩ := h
  intro v hv
  obtain ⟨a, ha⟩ := hR v hv
  have h1 : t • ((a, v) : A × X) ∈ R := R.smul_mem t ha
  have h2 : t • ((a, v) : A × X) = (0, t • v) := by simp [hA a]
  rw [h2] at h1
  rw [pow_succ, mul_smul]
  exact hU _ (hR' _ h1)

theorem nil_ext {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (t : T) (n : ℕ)
    (h : ∀ b ≤ n, ∀ x : groupCohomology (Rep.res N.subtype M) b, t • x = 0) (x : groupCohomology M n) :
    t ^ (n + 1) • x = 0 := by
  obtain ⟨F, h0, hn, hs⟩ := filt N n M
  have key : ∀ b, b ≤ n → ∀ v ∈ F b, t ^ (b + 1) • v = 0 := by
    intro b
    induction b with
    | zero =>
      intro _ v hv
      rw [h0] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [zero_add, pow_one, ← map_smul, AutomorphicCohomology.ProductCohomologyBijection.kill (A := cohomologyQuotientRep N M 0) t (h 0 (Nat.zero_le _)), map_zero]
    | succ b ih =>
      intro hb
      refine pow_succ_smul_eq_zero_of_isBoundedForm (hs b (n - (b + 1)) (by omega)) t (AutomorphicCohomology.ProductCohomologyBijection.kill (A := cohomologyQuotientRep N M (b + 1)) t (h (b + 1) hb) _) _
        (ih (by omega))
  exact key n le_rfl x (hn ▸ Submodule.mem_top)

end AutomorphicCohomology.NilpotentExtensionBound
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.GroupCohomologySplitting

theorem split_alg {T A1 F0 F1 C1 C0 : Type} [CommRing T] [AddCommGroup A1] [Module T A1] [AddCommGroup F0] [Module T F0]
    [AddCommGroup F1] [Module T F1] [AddCommGroup C1] [Module T C1] [AddCommGroup C0] [Module T C0]
    (dl : F0 →ₗ[T] A1) (i1 : A1 →ₗ[T] F1) (R : A1 →ₗ[T] C1) (s : C1 →ₗ[T] A1) (E1 : F1 ≃ₗ[T] C1) (E0 : F0 ≃ₗ[T] C0)
    (hE : ∀ c, E1 (i1 c) = R c) (hR : ∀ c, R (s c) = c) (ex : Function.Exact dl i1) (hd : Function.Injective dl) :
    Nonempty (A1 ≃ₗ[T] C1 × C0) := by
  let Ψ : (C1 × C0) →ₗ[T] A1 := s.coprod (dl ∘ₗ E0.symm.toLinearMap)
  have hΨ : ∀ c b, Ψ (c, b) = s c + dl (E0.symm b) := fun c b => by simp [Ψ]
  have hi : ∀ y, i1 (dl y) = 0 := fun y => (ex _).2 ⟨y, rfl⟩
  have hb : Function.Bijective Ψ := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨c, b⟩ h
      rw [hΨ] at h
      have h1 : R (s c + dl (E0.symm b)) = 0 := by rw [h, map_zero]
      rw [map_add, hR, ← hE (dl _), hi, map_zero, add_zero] at h1
      subst h1
      rw [map_zero, zero_add] at h
      have h2 : E0.symm b = 0 := hd (h.trans (map_zero dl).symm)
      have h3 : b = 0 := by simpa using h2
      rw [h3]
      rfl
    · intro x
      have h1 : i1 (x - s (R x)) = 0 := by
        apply E1.injective
        rw [hE, map_zero, map_sub, hR, sub_self]
      obtain ⟨y, hy⟩ := (ex _).1 h1
      refine ⟨(R x, E0 y), ?_⟩
      rw [hΨ, E0.symm_apply_apply, hy]
      abel
  exact ⟨(LinearEquiv.ofBijective Ψ hb).symm⟩

def TranslationIntegers : Type := ℤ

instance (Γ : Type) [Group Γ] : MulAction (Γ × Multiplicative ℤ) TranslationIntegers where
  smul g x := (Multiplicative.toAdd g.2 + (show ℤ from x) : ℤ)
  one_smul x := zero_add (show ℤ from x)
  mul_smul g h x := add_assoc (Multiplicative.toAdd g.2) (Multiplicative.toAdd h.2) (show ℤ from x)

def nx (x : TranslationIntegers) : TranslationIntegers := ((show ℤ from x) + 1 : ℤ)

variable {T Γ : Type} [CommRing T] [Group Γ]

theorem smul_next_comm (g : Γ × Multiplicative ℤ) (x : TranslationIntegers) : g • nx x = nx (g • x) :=
  (add_assoc (Multiplicative.toAdd g.2) (show ℤ from x) 1).symm

abbrev rA (M : Rep T Γ) : Rep T (Γ × Multiplicative ℤ) := Rep.res (MonoidHom.fst Γ (Multiplicative ℤ)) M
abbrev rF (M : Rep T Γ) : Rep T (Γ × Multiplicative ℤ) := funRep TranslationIntegers (rA M)

def prim {V : Type} [AddCommGroup V] (f : ℤ → V) : ℤ → V
  | Int.ofNat n => ∑ i ∈ Finset.range n, f (i : ℤ)
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), f (-((i : ℤ) + 1))

theorem prim_step {V : Type} [AddCommGroup V] (f : ℤ → V) (x : ℤ) : prim f (x + 1) - prim f x = f x := by
  cases x with
  | ofNat n =>
    have : (Int.ofNat n + 1 : ℤ) = Int.ofNat (n + 1) := rfl
    rw [this]
    simp only [prim, Finset.sum_range_succ]
    simp
  | negSucc n =>
    cases n with
    | zero =>
      have : (Int.negSucc 0 + 1 : ℤ) = Int.ofNat 0 := rfl
      rw [this]
      simp [prim]
    | succ n =>
      have : (Int.negSucc (n + 1) + 1 : ℤ) = Int.negSucc n := by
        simp [Int.negSucc_eq]
      rw [this]
      simp only [prim]
      rw [Finset.sum_range_succ _ (n + 1)]
      have e : (-(((n + 1 : ℕ) : ℤ) + 1)) = Int.negSucc (n + 1) := by
        simp [Int.negSucc_eq]
      rw [e]
      abel

def dif (V : Type) [AddCommGroup V] [Module T V] : (TranslationIntegers → V) →ₗ[T] (TranslationIntegers → V) :=
  LinearMap.funLeft T V nx - LinearMap.id

theorem dif_apply {V : Type} [AddCommGroup V] [Module T V] (f : TranslationIntegers → V) (x : TranslationIntegers) :
    dif (T := T) V f x = f (nx x) - f x := rfl

abbrev iR (M : Rep T Γ) : EquivariantRepMap (MonoidHom.id _) (rA M) (rF M) := AutomorphicCohomology.ProductCohomologyBijection.toR (constHom TranslationIntegers (rA M))

def pR (M : Rep T Γ) : EquivariantRepMap (MonoidHom.id _) (rF M) (rF M) :=
  ⟨dif M.V, fun g f => by
    funext x
    show (rA M).ρ g (f (g⁻¹ • nx x)) - (rA M).ρ g (f (g⁻¹ • x)) = (rA M).ρ g (f (nx (g⁻¹ • x)) - f (g⁻¹ • x))
    rw [smul_next_comm, map_sub]⟩

def seq (M : Rep T Γ) : RepShortExact (rA M) (rF M) (rF M) where
  i := iR M
  p := pR M
  inj := fun u v h => congrFun h ((0 : ℤ) : TranslationIntegers)
  ex := fun f => by
    constructor
    · intro h
      have h1 : ∀ x : TranslationIntegers, f (nx x) = f x := fun x => sub_eq_zero.1 (congrFun h x)
      have h2 : ∀ x : ℤ, f x = f ((0 : ℤ) : TranslationIntegers) := by
        intro x
        induction x using Int.induction_on with
        | zero => rfl
        | succ n ih => exact (h1 (n : ℤ)).trans ih
        | pred n ih =>
          refine Eq.trans ?_ ih
          have := h1 ((-(n : ℤ) - 1 : ℤ) : TranslationIntegers)
          have e : nx ((-(n : ℤ) - 1 : ℤ) : TranslationIntegers) = ((-(n : ℤ)) : ℤ) :=
            show (-(n : ℤ) - 1 + 1 : ℤ) = -(n : ℤ) from sub_add_cancel _ _
          rw [e] at this
          exact this.symm
      exact ⟨f ((0 : ℤ) : TranslationIntegers), funext fun x => (h2 x).symm⟩
    · rintro ⟨v, rfl⟩
      funext x
      exact sub_self _
  surj := fun f => ⟨prim f, funext fun x => prim_step f x⟩

def z0 : TranslationIntegers := (0 : ℤ)

abbrev translationStabilizerZero (Γ : Type) [Group Γ] : Subgroup (Γ × Multiplicative ℤ) := (MonoidHom.snd Γ (Multiplicative ℤ)).ker

def stbEq (Γ : Type) [Group Γ] : Γ ≃* translationStabilizerZero Γ where
  toFun γ := ⟨(γ, 1), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (p.2).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one _).symm)

def rR (M : Rep T Γ) : EquivariantRepMap (MonoidHom.inl Γ (Multiplicative ℤ)) (rA M) M := ⟨LinearMap.id, fun _ _ => rfl⟩
def rI (M : Rep T Γ) : EquivariantRepMap (MonoidHom.fst Γ (Multiplicative ℤ)) M (rA M) := ⟨LinearMap.id, fun _ _ => rfl⟩

theorem res_inf (M : Rep T Γ) (j : ℕ) (c : groupCohomology M j) : (rR M).coh j ((rI M).coh j c) = c :=
  (coh_comp (rI M) (rR M) (⟨LinearMap.id, fun _ _ => rfl⟩ : EquivariantRepMap (MonoidHom.id Γ) M M) (fun _ => rfl) (fun _ => rfl) j c).trans
    (coh_id _ (fun _ => rfl) (fun _ => rfl) j c)

theorem shapiro_int_functions (M : Rep T Γ) (j : ℕ) : ∃ E : groupCohomology (rF M) j ≃ₗ[T] groupCohomology M j,
    ∀ c, E ((iR M).coh j c) = (rR M).coh j c := by
  have hP : ∀ γ : Γ × Multiplicative ℤ, γ ∈ translationStabilizerZero Γ ↔ γ • z0 = z0 := fun γ => by
    constructor
    · intro h
      have h' : γ.2 = 1 := h
      show Multiplicative.toAdd γ.2 + (0 : ℤ) = 0
      rw [h']
      rfl
    · intro h
      have h' : Multiplicative.toAdd γ.2 + (0 : ℤ) = 0 := h
      exact Multiplicative.toAdd.injective (by simpa using h')
  have htr : ∀ y : TranslationIntegers, ∃ γ : Γ × Multiplicative ℤ, γ • z0 = y := fun y =>
    ⟨(1, Multiplicative.ofAdd (show ℤ from y)), add_zero (show ℤ from y)⟩
  obtain ⟨e, he⟩ := ArithmeticGroupCohomology.shapiroLemma_holds T (Γ × Multiplicative ℤ) TranslationIntegers z0 (translationStabilizerZero Γ) (rA M) htr hP j
  let ι : EquivariantRepMap (stbEq Γ).toMonoidHom (Rep.res (translationStabilizerZero Γ).subtype (rA M)) M := ⟨LinearMap.id, fun _ _ => rfl⟩
  let ι' : EquivariantRepMap (stbEq Γ).symm.toMonoidHom M (Rep.res (translationStabilizerZero Γ).subtype (rA M)) := ⟨LinearMap.id, fun _ _ => rfl⟩
  let sb : EquivariantRepMap (translationStabilizerZero Γ).subtype (rA M) (Rep.res (translationStabilizerZero Γ).subtype (rA M)) := ⟨LinearMap.id, fun _ _ => rfl⟩
  refine ⟨e.trans (AutomorphicCohomology.ProductCohomologyBijection.cohEquiv (stbEq Γ) ι ι' (fun _ => rfl) (fun _ => rfl) j), fun c => ?_⟩
  have h1 : e ((iR M).coh j c) = sb.coh j c := he c
  show ι.coh j (e ((iR M).coh j c)) = _
  rw [h1]
  exact coh_comp sb ι (rR M) (fun _ => rfl) (fun _ => rfl) j c

theorem i_surj (M : Rep T Γ) (j : ℕ) : Function.Surjective ((iR M).coh j) := by
  obtain ⟨E, hE⟩ := shapiro_int_functions M j
  intro y
  refine ⟨(rI M).coh j (E y), E.injective ?_⟩
  rw [hE, res_inf]

theorem p_zero (M : Rep T Γ) (j : ℕ) (y) : (pR M).coh j y = 0 := by
  obtain ⟨c, rfl⟩ := i_surj M j y
  exact ((seq M).ex2 j _).2 ⟨c, rfl⟩

theorem dl_injective (M : Rep T Γ) (k : ℕ) : Function.Injective ((seq M).dl k) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨u, rfl⟩ := ((seq M).ex3 k _).1 hy
  exact p_zero M k u

theorem split_succ (M : Rep T Γ) (k : ℕ) :
    Nonempty (groupCohomology (rA M) (k + 1) ≃ₗ[T] groupCohomology M (k + 1) × groupCohomology M k) := by
  obtain ⟨E1, h1⟩ := shapiro_int_functions M (k + 1)
  obtain ⟨E0, _⟩ := shapiro_int_functions M k
  exact split_alg ((seq M).dl k) ((iR M).coh (k + 1)) ((rR M).coh (k + 1)) ((rI M).coh (k + 1)) E1 E0 h1
    (res_inf M (k + 1)) ((seq M).ex1 k) (dl_injective M k)

theorem split_zero (M : Rep T Γ) : Nonempty (groupCohomology (rA M) 0 ≃ₗ[T] groupCohomology M 0) := by
  refine ⟨LinearEquiv.ofBijective ((rR M).coh 0) ⟨fun u v h => ?_, fun y => ?_⟩⟩
  · apply cohomologyZeroIncl_injective (rA M)
    have e := congrArg (cohomologyZeroIncl M) h
    rwa [cohomologyZeroIncl_coh, cohomologyZeroIncl_coh] at e
  · obtain ⟨u, hu⟩ := exists_cohomologyZeroIncl_eq_of_invariant (rA M) (cohomologyZeroIncl M y) fun g => rho_cohomologyZeroIncl M y g.1
    refine ⟨u, cohomologyZeroIncl_injective M ?_⟩
    rw [cohomologyZeroIncl_coh]
    exact hu

end AutomorphicCohomology.GroupCohomologySplitting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology

theorem cohIso_holds : CohIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro T Γ Γ' _ _ _ e M M' φ h k
    exact ⟨ProductCohomologyBijection.cohEquiv e.symm (⟨φ.toLinearMap, fun g x => by
        have := h (e.symm g) x
        simpa using this⟩ : EquivariantRepMap e.symm.toMonoidHom M M')
      (⟨φ.symm.toLinearMap, fun g x => by
        have := h g (φ.symm x)
        simp only [LinearEquiv.apply_symm_apply] at this
        have e2 := congrArg φ.symm this
        simpa using e2.symm⟩ : EquivariantRepMap e.symm.symm.toMonoidHom M' M)
      (fun x => by simp) (fun x => by simp) k⟩
  · intro T Γ J _ _ _ M M' p s h k
    refine ⟨LinearMap.pi fun j => (ProductCohomologyBijection.toR (p j)).coh k, (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
    have hx' : ∀ j, (ProductCohomologyBijection.toR (p j)).coh k x = 0 := fun j => congrFun hx j
    let χ : J → EquivariantRepMap (MonoidHom.id Γ) M M := fun j =>
      ⟨(ProductCohomologyBijection.toR (s j)).l ∘ₗ (ProductCohomologyBijection.toR (p j)).l, fun g v => ((ProductCohomologyBijection.toR (p j)).comp (ProductCohomologyBijection.toR (s j))).h g v⟩
    have h1 := ProductCohomologyBijection.coh_sum Finset.univ χ (⟨LinearMap.id, fun _ _ => rfl⟩ : EquivariantRepMap (MonoidHom.id Γ) M M) h k x
    rw [coh_id _ (fun _ => rfl) (fun _ => rfl) k x] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← coh_comp (ProductCohomologyBijection.toR (p j)) (ProductCohomologyBijection.toR (s j)) (χ j) (fun _ => rfl) (fun _ => rfl) k x, hx', map_zero]
  · intro T Γ J _ _ M M' p h k
    exact ⟨LinearEquiv.ofBijective _ (ProductCohomologyBijection.prod_bij (fun j => ProductCohomologyBijection.toR (p j)) h k)⟩

theorem zSplit_holds : ZSplit := fun T Γ _ _ M => ⟨GroupCohomologySplitting.split_zero M, GroupCohomologySplitting.split_succ M⟩

theorem nilExt_holds : NilExt := fun T Γ _ _ N _ M t n h x => NilpotentExtensionBound.nil_ext N M t n h x

end AutomorphicCohomology
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (Level LocalisationVanishes Fn transl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology.ProductGroupAnnihilation
variable {T T' 𝒢 𝒬 Γ Qg N J : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒬]
  [Group Γ] [Group Qg] [AddCommGroup N] [Module ℂ N]

theorem triv_mem {G : Type} [Group G] {K : Subgroup G} {f : G → N} :
    f ∈ (Level.triv ℂ K).sub N ↔ ∀ k ∈ K, ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have := h ⟨k, hk⟩ g
    simpa [Level.triv] using this
  · intro h k g
    have := h k.1 k.2 g
    simpa [Level.triv] using this

theorem transl_map {j : 𝒢 →* 𝒬} (qq : 𝒬) (hq : ∀ h, j h * qq = qq * j h) (x : MonoidAlgebra ℂ 𝒢) (f : 𝒬 → N) (g : 𝒢) :
    transl N (MonoidAlgebra.mapDomain j x) f (j g * qq) = transl N x (fun y => f (j y * qq)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single h c =>
    have e1 : j g * qq * j h = j (g * h) * qq := by rw [map_mul, mul_assoc, ← hq, mul_assoc]
    rw [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single, ArithmeticGroupCohomology.transl_single, e1]

variable {K : Subgroup 𝒢} {KP : Subgroup 𝒬} {j : 𝒢 →* 𝒬}
  {b : (Level.triv ℂ KP).Act T'} {a : (Level.triv ℂ K).Act T}

def cut (hK : ∀ k ∈ K, j k ∈ KP) (qq : 𝒬) (hq : ∀ h, j h * qq = qq * j h) : Fn b N →+ Fn a N :=
  AddMonoidHom.mk' (fun f => ⟨fun g => f.val (j g * qq), triv_mem.2 fun k hk g => by
    rw [map_mul, mul_assoc, hq, ← mul_assoc]
    exact triv_mem.1 f.2 _ (hK k hk) _⟩) (fun f f' => rfl)

theorem cut_val (hK : ∀ k ∈ K, j k ∈ KP) (qq : 𝒬) (hq : ∀ h, j h * qq = qq * j h) (f : Fn b N) (g : 𝒢) :
    (cut (a := a) hK qq hq f).val g = f.val (j g * qq) := rfl

theorem kill_abs (K : Subgroup 𝒢) (KP : Subgroup 𝒬) (j : 𝒢 →* 𝒬) (ι : Γ →* 𝒢) (ιP : Qg →* 𝒬) (e : Γ →* Qg)
    (ρ : Representation ℂ Qg N) (b : (Level.triv ℂ KP).Act T') (a : (Level.triv ℂ K).Act T) (q : J → 𝒬)
    (he : Function.Injective e) [e.range.Normal] (hι : ∀ γ, ιP (e γ) = j (ι γ))
    (hcomm : ∀ i h, j h * q i = q i * j h) (hK : ∀ k ∈ K, j k ∈ KP)
    (hbij : ∀ F : J → 𝒢 → N, (∀ i, F i ∈ (Level.triv ℂ K).sub N) →
      ∃! f : 𝒬 → N, f ∈ (Level.triv ℂ KP).sub N ∧ ∀ i g, f (j g * q i) = F i g)
    (t : T) (t' : T') (n : ℕ)
    (ha : b.op t' - MonoidAlgebra.mapDomain j (a.op t) ∈ (Level.triv ℂ KP).ideal)
    (hk : ∀ k ≤ n, ∀ x : coefficientCohomology a (ρ.comp e) ι k, t • x = 0) (x : coefficientCohomology b ρ ιP n) : t' ^ (n + 1) • x = 0 := by
  refine AutomorphicCohomology.nilExt_holds T' Qg e.range (coefficientModule b ρ ιP) t' n (fun k hk' y => ?_) x
  refine CocycleAdditiveEquivalence.kill_family (Rep.res e.range.subtype (coefficientModule b ρ ιP)) (coefficientModule a (ρ.comp e) ι) (MonoidHom.ofInjective he)
    (fun i => cut (b := b) (a := a) hK (q i) (hcomm i)) ?_ ?_ t t' ?_ k (hk k hk') y
  · intro i g (f : Fn b N)
    refine Subtype.ext (funext fun y => ?_)
    show ρ (e g) (f.val ((ιP (e g))⁻¹ * (j y * q i))) = ρ (e g) (f.val (j ((ι g)⁻¹ * y) * q i))
    rw [hι, map_mul, map_inv, mul_assoc]
  · constructor
    · intro (f : Fn b N) (f' : Fn b N) h
      have hv : ∀ i g, f.val (j g * q i) = f'.val (j g * q i) := fun i g =>
        congrArg (fun u : Fn a N => u.val g) (congrFun h i)
      obtain ⟨u, -, hu⟩ := hbij (fun i g => f.val (j g * q i)) fun i => (cut (b := b) (a := a) hK (q i) (hcomm i) f).2
      have h1 := hu f.val ⟨f.2, fun _ _ => rfl⟩
      have h2 := hu f'.val ⟨f'.2, fun i g => (hv i g).symm⟩
      exact Subtype.ext (h1.trans h2.symm)
    · intro (F : J → Fn a N)
      obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hbij (fun i => (F i).val) fun i => (F i).2
      refine ⟨⟨u, hu⟩, funext fun i => Subtype.ext (funext fun g => hu' i g)⟩
  · intro i (f : Fn b N)
    refine Subtype.ext (funext fun g => ?_)
    show transl N (b.op t') f.val (j g * q i) = transl N (a.op t) (fun y => f.val (j y * q i)) g
    have h1 : transl N (b.op t') f.val = transl N (MonoidAlgebra.mapDomain j (a.op t)) f.val := Level.Act.congr N ha f.2
    rw [h1, transl_map (q i) (hcomm i)]

variable {𝒢' Γ' : Type} [Group 𝒢'] [Group Γ']

theorem glue_inl (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (F : 𝒢' ⧸ K' → 𝒢 → N) (hF : ∀ i, F i ∈ (Level.triv ℂ K).sub N) :
    ∃! f : 𝒢 × 𝒢' → N, f ∈ (Level.triv ℂ (K.prod K')).sub N ∧
      ∀ i g, f (MonoidHom.inl 𝒢 𝒢' g * ((1 : 𝒢), i.out)) = F i g := by
  refine ⟨fun x => F (QuotientGroup.mk x.2) x.1, ⟨triv_mem.2 ?_, ?_⟩, ?_⟩
  · rintro ⟨k, k'⟩ ⟨hk, hk'⟩ ⟨g, g'⟩
    show F (QuotientGroup.mk (g' * k')) (g * k) = F (QuotientGroup.mk g') g
    rw [QuotientGroup.mk_mul_of_mem _ hk']
    exact triv_mem.1 (hF _) k hk g
  · intro i g
    show F (QuotientGroup.mk (1 * i.out)) (g * 1) = F i g
    simp
  · rintro f ⟨hf, h⟩
    funext ⟨g, g'⟩
    have h1 := h (QuotientGroup.mk g') g
    have hmem : (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g' ∈ K' := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := triv_mem.1 hf ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g') ⟨K.one_mem, hmem⟩
      (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out)
    have e1 : MonoidHom.inl 𝒢 𝒢' g * ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out) =
        (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out) := by simp
    have e2 : (g, (QuotientGroup.mk g' : 𝒢' ⧸ K').out) *
        ((1 : 𝒢), (QuotientGroup.mk g' : 𝒢' ⧸ K').out⁻¹ * g') = (g, g') := by simp
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1

theorem glue_inr (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (F : 𝒢 ⧸ K → 𝒢' → N) (hF : ∀ i, F i ∈ (Level.triv ℂ K').sub N) :
    ∃! f : 𝒢 × 𝒢' → N, f ∈ (Level.triv ℂ (K.prod K')).sub N ∧
      ∀ i g, f (MonoidHom.inr 𝒢 𝒢' g * (i.out, (1 : 𝒢'))) = F i g := by
  refine ⟨fun x => F (QuotientGroup.mk x.1) x.2, ⟨triv_mem.2 ?_, ?_⟩, ?_⟩
  · rintro ⟨k, k'⟩ ⟨hk, hk'⟩ ⟨g, g'⟩
    show F (QuotientGroup.mk (g * k)) (g' * k') = F (QuotientGroup.mk g) g'
    rw [QuotientGroup.mk_mul_of_mem _ hk]
    exact triv_mem.1 (hF _) k' hk' g'
  · intro i g
    show F (QuotientGroup.mk (1 * i.out)) (g * 1) = F i g
    simp
  · rintro f ⟨hf, h⟩
    funext ⟨g, g'⟩
    have h1 := h (QuotientGroup.mk g) g'
    have hmem : (QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have h2 := triv_mem.1 hf ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g, (1 : 𝒢')) ⟨hmem, K'.one_mem⟩
      ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g')
    have e1 : MonoidHom.inr 𝒢 𝒢' g' * ((QuotientGroup.mk g : 𝒢 ⧸ K).out, (1 : 𝒢')) =
        ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g') := by simp
    have e2 : ((QuotientGroup.mk g : 𝒢 ⧸ K).out, g') *
        ((QuotientGroup.mk g : 𝒢 ⧸ K).out⁻¹ * g, (1 : 𝒢')) = (g, g') := by simp
    rw [e1] at h1
    rw [e2] at h2
    exact h2.trans h1

theorem normal_inl : (MonoidHom.inl Γ Γ').range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ ⟨g, g'⟩
  exact ⟨g * x * g⁻¹, by simp [Prod.ext_iff]⟩

theorem normal_inr : (MonoidHom.inr Γ Γ').range.Normal := by
  constructor
  rintro _ ⟨x, rfl⟩ ⟨g, g'⟩
  exact ⟨g' * x * g'⁻¹, by simp [Prod.ext_iff]⟩

theorem prodKill : ProdKill := by
  intro T T' 𝒢 𝒢' Γ Γ' N _ _ _ _ _ _ _ _ _ _ K K' ι ι' ρ b n
  refine ⟨fun a t t' ha hk x => ?_, fun a t t' ha hk x => ?_⟩
  · haveI := normal_inl (Γ := Γ) (Γ' := Γ')
    exact kill_abs K (K.prod K') (MonoidHom.inl 𝒢 𝒢') ι (ι.prodMap ι') (MonoidHom.inl Γ Γ') ρ b a
      (fun i : 𝒢' ⧸ K' => ((1 : 𝒢), i.out)) (fun x y h => congrArg Prod.fst h)
      (fun γ => by simp [Prod.ext_iff]) (fun i h => by simp [Prod.ext_iff])
      (fun k hk => ⟨hk, K'.one_mem⟩) (fun F hF => glue_inl K K' F hF) t t' n ha hk x
  · haveI := normal_inr (Γ := Γ) (Γ' := Γ')
    exact kill_abs K' (K.prod K') (MonoidHom.inr 𝒢 𝒢') ι' (ι.prodMap ι') (MonoidHom.inr Γ Γ') ρ b a
      (fun i : 𝒢 ⧸ K => (i.out, (1 : 𝒢'))) (fun x y h => congrArg Prod.snd h)
      (fun γ => by simp [Prod.ext_iff]) (fun i h => by simp [Prod.ext_iff])
      (fun k hk => ⟨K.one_mem, hk⟩) (fun F hF => glue_inr K K' F hF) t t' n ha hk x

end AutomorphicCohomology.ProductGroupAnnihilation
end
end
section
namespace AutomorphicCohomology
theorem twChar_holds : TwChar := CharacterTwistCohomology.twChar
theorem resAct_holds : ResAct := LyingOverRestrictedAction.resAct
theorem moduleLyingOver_holds : ModuleLyingOver₂ := LyingOverRestrictedAction.moduleLyingOver
theorem prodKill_holds : ProdKill := ProductGroupAnnihilation.prodKill
end AutomorphicCohomology
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
def ForAllCoefficientSystems (P : ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (S : Sym G A ι κ), S.CoefficientSystem δ → Prop) : Prop :=
  ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (S : Sym G A ι κ) (w : S.CoefficientSystem δ),
    HasCompactOpenSubgroupBasis Gf → P G A ι κ Gf δ S w
def Flat : Prop := ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => (∃ w' : S.CoefficientSystem δ, IsDual w w') ∧
  (∀ c : Frm G Gf ι δ, (IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a)) ∧ (IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (dualFlatFrameComponent w c a)) ∧
    (IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a) ∧ dualFlatFrameComponent w (dCod w c) a = LocallySymmetricDeRham.dCod S (dualFlatFrameComponent w c a)) ∧
    (∀ L, (IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a)) ∧ (IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (dualFlatFrameComponent w c a))) ∧
    ∀ c' x, ∑ p, c x p * conj (c' x p) = ∑ a, ∑ P, flt w c a x P * conj (dualFlatFrameComponent w c' a x P)) ∧
  (∀ F : δ → LocallySymmetricDeRham.Frm G Gf ι, (∃! c : Frm G Gf ι δ, flt w c = F) ∧ ∃! c : Frm G Gf ι δ, dualFlatFrameComponent w c = F) ∧
  ∀ Z : S.g, ∃ C : ℝ, ∀ t, ∀ k ∈ S.K, ∀ k' ∈ S.K, ∀ a b, ‖w.W (k * S.ex Z t * k') a b‖ ≤ Real.exp (C * (1 + |t|))
def Calc : Prop := ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf),
  (∀ c c' (s : ℂ), Form w Γ L c → Form w Γ L c' → Form w Γ L (s • c + c') ∧ dExt w (s • c + c') = s • dExt w c + dExt w c' ∧
    dCod w (s • c + c') = s • dCod w c + dCod w c') ∧
  (∀ c, Form w Γ L c → Form w Γ L (dExt w c) ∧ Form w Γ L (dCod w c) ∧ dExt w (dExt w c) = 0 ∧ dCod w (dCod w c) = 0 ∧
    (HasCompactSupportModLattice Γ c → HasCompactSupportModLattice Γ (dExt w c) ∧ HasCompactSupportModLattice Γ (dCod w c)) ∧
    (∀ k, HasFormDegree k c → HasFormDegree (k + 1) (dExt w c) ∧ HasFormDegree (k - 1) (dCod w c) ∧ (k = 0 → dCod w c = 0)) ∧
    (∀ k, Form w Γ L (degreePart₂ k c) ∧ dExt w (degreePart₂ k c) = degreePart₂ (k + 1) (dExt w c) ∧ dCod w (degreePart₂ (k + 1) c) = degreePart₂ k (dCod w c)) ∧
    (∀ t ∈ L.hecke, Form w Γ L (heckeActionForm t c) ∧ dExt w (heckeActionForm t c) = heckeActionForm t (dExt w c) ∧ dCod w (heckeActionForm t c) = heckeActionForm t (dCod w c) ∧
      (HasCompactSupportModLattice Γ c → HasCompactSupportModLattice Γ (heckeActionForm t c))) ∧ (∀ t ∈ L.ideal, heckeActionForm t c = 0) ∧
    ∀ f : G × Gf → ℝ, (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) → (∀ k ∈ S.K, ∀ x : G × Gf, f (x.1 * k, x.2) = f x) →
      dExt w (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt w c x +
        ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ c x) ∧
  (OpenLev L → ∀ c, IsContinuousEquivariantForm w Γ L c → Continuous c) ∧
  (∀ L' : ArithmeticGroupCohomology.Level ℂ Gf, OpenLev L → OpenLev L' → IsCompact (L.K : Set Gf) → ∀ h : L'.K ≤ L.K, (∀ u : L'.K, L'.χ u = L.χ ⟨u, h u.2⟩) →
    ∀ c, Form w Γ L c → Form w Γ L' c ∧ (IsExactForm w Γ L' c → IsExactForm w Γ L c)) ∧
  ∀ g : Glob G Gf, Γ = latticeImage g → OpenLev L → (∀ c c', Form w Γ L c → Form w Γ L c' → HasCompactSupportModLattice Γ c ∨ HasCompactSupportModLattice Γ c' →
    formInnerProduct g (dExt w c) c' = formInnerProduct g c (dCod w c')) ∧
    ∀ c, IsContinuousEquivariantForm w Γ L c → SqI g c → formInnerProduct g c c = 0 → c = 0
def GeodesicAction : Prop := ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ p : ParabolicData S, ∃ D, p.IsAdjointFlowMatrix D ∧
  (∀ q ∈ p.P, ∀ k ∈ S.K, p.xi (q * k) = (S.adp k)ᵀ *ᵥ p.a ∧ ∀ t (y : Gf), p.flow t (q * k, y) = (q * S.ex p.A0 t * k, y)) ∧
  UnitaryBaseChange.IsLocallySmoothRestriction S.toLG p.xi ∧ Continuous (fun z : ℝ × G × Gf => p.flow z.1 z.2) ∧
  (∃ C : ℝ, ∀ t, 0 ≤ t → ∀ (c : Frm G Gf ι δ) x, ‖pull w p D t c x‖ ≤ Real.exp (C * (1 + t)) * ‖c (p.flow t x)‖ ∧
    ‖pull w p D t (contractFlowGenerator p c) x‖ ≤ Real.exp (C * (1 + t)) * ‖c (p.flow t x)‖) ∧
  ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ γ ∈ Γ, γ.1 ∈ p.P) →
    (∀ c, IsContinuousEquivariantForm w Γ L c → (∀ y, Continuous fun z : ℝ × G => pull w p D z.1 c (z.2, y)) ∧
      (∀ t, IsContinuousEquivariantForm w Γ L (pull w p D t c) ∧ IsContinuousEquivariantForm w Γ L (htpy w p D t c)) ∧ IsContinuousEquivariantForm w Γ L (contractFlowGenerator p c) ∧
      ∀ k t, HasFormDegree k c → HasFormDegree k (pull w p D t c) ∧ HasFormDegree (k - 1) (htpy w p D t c) ∧ (k = 0 → htpy w p D t c = 0)) ∧
    ∀ c t, Form w Γ L c → Form w Γ L (pull w p D t c) ∧ Form w Γ L (htpy w p D t c) ∧
      dExt w (pull w p D t c) = pull w p D t (dExt w c) ∧
      dExt w (htpy w p D t c) + htpy w p D t (dExt w c) = pull w p D t c - c
def SmoothingProperties : Prop := ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ],
  (∀ Φ, EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ c, IsContinuousEquivariantForm w Γ L c → Form w Γ L (formSmoothing w μ Φ c) ∧
      (∀ k, HasFormDegree k c → HasFormDegree k (formSmoothing w μ Φ c)) ∧ (HasCompactSupportModLattice Γ c → HasCompactSupportModLattice Γ (formSmoothing w μ Φ c)) ∧
      (Form w Γ L c → dExt w (formSmoothing w μ Φ c) = formSmoothing w μ Φ (dExt w c)) ∧
      ∀ c' (s : ℂ), IsContinuousEquivariantForm w Γ L c' → formSmoothing w μ Φ (s • c + c') = s • formSmoothing w μ Φ c + formSmoothing w μ Φ c') ∧
    ∃ (Q : Set G) (C : ℝ), IsCompact Q ∧ ∀ (c : Frm G Gf ι δ), (∀ y, Continuous fun x => c (x, y)) → ∀ x B,
      (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖formSmoothing w μ Φ c x‖ ≤ C * B ∧ ‖dExt w (formSmoothing w μ Φ c) x‖ ≤ C * B) ∧
  (∀ Φ, EulerPoincareKernel S μ Φ → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), g.μG = μ → OpenLev L → ∀ γ c', IsContinuousEquivariantForm w (latticeImage g) L γ → IsBoundedForm γ →
    Form w (latticeImage g) L c' → IsBoundedForm c' → (∀ Z, IsBoundedForm (rightDerivative S Z c')) → dCod w c' = 0 → formInnerProduct g (dExt w (formSmoothing w μ Φ γ)) c' = 0) ∧
  ∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S μ Φ → (∀ x ∉ V, Φ x = 0) → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), g.μG = μ →
    OpenLev L → ∀ c c', Form w (latticeImage g) L c → Form w (latticeImage g) L c' → dExt w c = 0 → dCod w c' = 0 →
      HasCompactSupportModLattice (latticeImage g) c ∨ HasCompactSupportModLattice (latticeImage g) c' → formInnerProduct g (formSmoothing w μ Φ c) c' = formInnerProduct g c c'
def Cut : Prop := ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf)) (Kf : Subgroup Gf),
  (∀ R, IsOpen (Kf : Set Gf) → InvariantRegionFamily Γ S.K Kf R → ∃ c : ℝ, 0 ≤ c ∧ ∀ T, ∃ f : G × Gf → ℝ, (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) ∧
    (∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) ∧ (∀ k ∈ S.K, ∀ u ∈ Kf, ∀ x : G × Gf, f (x.1 * k, x.2 * u) = f x) ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, f x ≠ 0 → R T x) ∧ ∀ x, R (T + c) x → f x = 1) ∧
  (∀ R R', InvariantRegionFamily Γ S.K Kf R → InvariantRegionFamily Γ S.K Kf R' → InvariantRegionFamily Γ S.K Kf (fun T x => R T x ∧ R' T x) ∧
    InvariantRegionFamily Γ S.K Kf fun T x => R T x ∨ R' T x) ∧
  ∀ m (C : Cusps S Γ Kf m), (∀ j, InvariantRegionFamily Γ S.K Kf (IsHighInCusp C j)) ∧
    (∀ (F : Flags C) σ, σ.Nonempty → InvariantRegionFamily (parabolicRationalPoints Γ (F.par σ)) S.K Kf fun T x => ∀ j ∈ σ, T < C.b j x) ∧
    ∀ c : Frm G Gf ι δ, (∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) → (HasCompactSupportModLattice Γ c ↔ ∃ T, VanishesHighInCusps C T c)
def DecayingFormReduction : Prop := Calc → GeodesicAction → SmoothingProperties → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ,
  EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m), L.K ≤ Kf → OpenLev L → ∀ T, ∃ T', 
  ∀ β k, Form w Γ L β → HasFormDegree k β → Dec C β → VanishesHighInCusps C T (dExt w β) → ∃ β₀ γ, Form w Γ L β₀ ∧ HasFormDegree k β₀ ∧ VanishesHighInCusps C T' β₀ ∧
    IsContinuousEquivariantForm w Γ L γ ∧ IsBoundedForm γ ∧ β₀ = (formSmoothing w μ Φ)^[m] β - dExt w (formSmoothing w μ Φ γ)
def DeRhamIsomorphism : Prop := Flat → Calc → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => IsStarShapedChart S →
  ∀ (Γ : Subgroup (G × Gf)) (T : Type) [CommRing T] [Algebra ℂ T] (L : ArithmeticGroupCohomology.Level ℂ Gf) (a : L.Act T),
    Disc Γ → OpenLev L → IsCompact (L.K : Set Gf) → ∀ k, ∃ cl, ClMap w Γ a k cl
def ClosedOrthogonalIsExact : Prop := Flat → Calc → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => IsStarShapedChart S →
  ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ c k, Form w (latticeImage g) L c → HasFormDegree k c →
    dExt w c = 0 → (∀ c', Form w (latticeImage g) L c' → HasFormDegree k c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g c c' = 0) →
    IsExactForm w (latticeImage g) L c
def MayerVietorisGermVanishing : Prop := Calc → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf))
  (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T) (t : T), L.K ≤ Kf → OpenLev L →
  (∀ σ : Finset (Fin m), σ.Nonempty → Kill w Γ L (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) (a.op t)) →
  ∃ N : ℕ, ∀ β k, Form w Γ L β → HasFormDegree k β → HasCompactSupportModLattice Γ (dExt w β) →
    ∃ η, Form w Γ L η ∧ HasFormDegree (k - 1) η ∧ (k = 0 → η = 0) ∧ HasCompactSupportModLattice Γ (heckeActionForm (a.op (t ^ N)) β - dExt w η)
def FlowHomotopyLimit : Prop := Calc → GeodesicAction → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (Γ : Subgroup (G × Gf))
  (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m) (F : Flags C) σ, ∀ τ ∈ L.hecke, L.K ≤ Kf → OpenLev L → σ.Nonempty →
  MakesClosedFormsExact w (parabolicRationalPoints Γ (F.par σ)) L τ → Kill w Γ L (fun T x => ∀ j ∈ σ, IsHighInCusp C j T x) τ
def InteriorCohomologyFinite : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → Cut → DecayingFormReduction → GeodesicAction → ClosedOrthogonalIsExact → Flat → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  IsStarShapedChart S → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
  ∀ k, ∃ (n : ℕ) (c : Fin n → Frm G Gf ι δ), (∀ j, Form w (latticeImage g) L (c j) ∧ HasFormDegree k (c j) ∧ dExt w (c j) = 0 ∧ HasCompactSupportModLattice (latticeImage g) (c j)) ∧
    ∀ β, Form w (latticeImage g) L β → HasFormDegree k β → dExt w β = 0 → HasCompactSupportModLattice (latticeImage g) β → ∃ z : Fin n → ℂ, IsExactForm w (latticeImage g) L (β - ∑ j, z j • c j)
def ForAllHarmonicModules (P : ∀ (G A ι κ Gf δ : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
    [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] [Group Gf]
    [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] (S : Sym G A ι κ) (w : S.CoefficientSystem δ) (g : Glob G Gf)
    (M : AutomorphicComparison.Rp Gf), (M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)) → Prop) : Prop :=
  ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => ∀ (g : Glob G Gf) M i, g.SmoothedCuspFormsBounded₃ S → Harm w g M i → P G A ι κ Gf δ S w g M i
def HarmonicCochainsSmoothDecaying : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∃ h, HarmonicRepresentatives w g i h ∧
  (∀ y, IsBoundedForm (h y) ∧ ∀ Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → Dec C (h y)) ∧
  (∀ y Z, IsBoundedForm (rightDerivative S Z (h y))) ∧
  (∃ V, IsOpen V ∧ (S.K : Set G) ⊆ V ∧ ∀ Φ, EulerPoincareKernel S g.μG Φ → (∀ x ∉ V, Φ x = 0) → ∀ y, formSmoothing w g.μG Φ (h y) = h y) ∧
  (∀ y k, ∃ y', h y' = degreePart₂ k (h y)) ∧
  (∀ L y, IsIsotypicVector L M y ↔ Form w (latticeImage g) L (h y)) ∧
  (∀ (t : MonoidAlgebra ℂ Gf) y, h (M.π.asAlgebraHom t y) = heckeActionForm t (h y)) ∧
  ∀ v : Finset ι × δ → g.π.E, (∀ p, v p ∈ LocalHarmonicAnalysis.OpenFixedVectors g.π g.j2) → v ∈ w.RelativeLieCochains g.π1 →
    (∀ u ∈ w.RelativeLieCochains g.π1, (∀ p, S.SmV g.π1 (u p)) → ∑ p, inner ℂ (v p) (w.d g.π1 u p) = 0 ∧
      ∑ p, inner ℂ (v p) ((∑ j, (-matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)) 1 (fun q => S.DL g.π1 (S.Y j) (u q)) +
        matrixTensorOperator ((eps ℂ j)ᵀ ⊗ₖ w.dW (S.Y j)) 1 u)) p) = 0) → ∃ y, i y = v
def Hodge : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → HarmonicCochainsSmoothDecaying → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → OpenLev L → ∀ Φ, EulerPoincareKernel S g.μG Φ → ∀ c k,
    Form w (latticeImage g) L c → HasFormDegree (k + 1) c → IsBoundedForm c → dExt w c = 0 → (∀ p, ∃ v, Repr g v fun x => c x p) →
    (∀ y, formInnerProduct g c (h y) = 0) → ∃ β, Form w (latticeImage g) L β ∧ HasFormDegree k β ∧ Dec C β ∧ dExt w β = formSmoothing w g.μG Φ c
def DeRhamInputs : Prop := LocallySymmetricDeRham.EulerPoincareProperties ∧ Flat ∧ Calc ∧ GeodesicAction ∧ SmoothingProperties ∧ Cut ∧ DecayingFormReduction ∧ ClosedOrthogonalIsExact ∧ HarmonicCochainsSmoothDecaying ∧ Hodge
def HarmonicCuspFormsInject : Prop := DeRhamInputs → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → OpenLev L → L.K ≤ Kf → ∀ y, IsIsotypicVector L M y →
    (IsExactForm w (latticeImage g) L (h y) → y = 0) ∧ ∀ k, HasFormDegree k (h y) →
      ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧ IsExactForm w (latticeImage g) L (h y - c)
def CuspidalLevelClassesHarmonic : Prop := DeRhamInputs → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => IsStarShapedChart S → ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), SmoothedCuspFormRapidDecay g C → OpenLev L → L.K ≤ Kf → IsCompact (L.K : Set Gf) →
    CuspLev L g → ∀ c k, Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 →
      ∃ y, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ IsExactForm w (latticeImage g) L (c - h y)
def HarmonicProjection₂ : Prop := DeRhamInputs → ForAllHarmonicModules fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w g M i => ∀ h, HarmonicRepresentatives w g i h →
  ∀ (L : ArithmeticGroupCohomology.Level ℂ Gf), OpenLev L → IsCompact (L.K : Set Gf) → ∀ (X : Type) (t : X → MonoidAlgebra ℂ Gf) (θ : X → ℂ) k c,
    (∀ x, t x ∈ L.hecke) → Form w (latticeImage g) L c → HasFormDegree k c → dExt w c = 0 → HasCompactSupportModLattice (latticeImage g) c →
    (∀ x, ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ heckeActionForm (t x) c - θ x • c = dExt w b) →
    ∃ y ψ, IsIsotypicVector L M y ∧ HasFormDegree k (h y) ∧ Form w (latticeImage g) L ψ ∧ HasFormDegree k ψ ∧ dExt w ψ = 0 ∧ dCod w ψ = 0 ∧ SqI g ψ ∧ IsOrthogonalToCuspForms g ψ ∧
      (∀ x, heckeActionForm (t x) ψ = θ x • ψ ∧ M.π.asAlgebraHom (t x) y = θ x • y) ∧
      (∃ Φ, EulerPoincareKernel S g.μG Φ ∧ formSmoothing w g.μG Φ ψ = ψ) ∧
      ∀ c', Form w (latticeImage g) L c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g (h y + ψ) c' = formInnerProduct g c c'
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DualCoefficientSmoothness
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem smooth_W_apply (a b : δ) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => w.W x a b := fun x => w.sm a b x
theorem smooth_W_inv_entry (a b : δ) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => w.W x⁻¹ a b := (smooth_W_apply w a b).inv
theorem W_im (x : G) : w.W x⁻¹ * w.W x = 1 := by rw [← map_mul]; simp
theorem W_mul_W_inv (x : G) : w.W x * w.W x⁻¹ = 1 := by rw [← map_mul]; simp
theorem ex_inv (Z : S.g) (t : ℝ) : (S.ex Z t)⁻¹ = S.ex Z (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← S.toLG.ex_add, add_neg_cancel, S.toLG.ex_zero])
def contragredientCoefficients : G →* Matrix δ δ ℂ where
  toFun x := (w.W x⁻¹)ᵀ
  map_one' := by simp
  map_mul' x y := by simp [mul_inv_rev, map_mul, Matrix.transpose_mul]
theorem contragredientCoefficients_apply (x : G) : contragredientCoefficients w x = (w.W x⁻¹)ᵀ := rfl
theorem hasDerivAt_W_ex_neg (Z : S.g) (a b : δ) : HasDerivAt (fun t => w.W (S.ex Z (-t)) a b) (-(w.dW Z a b)) 0 := by
  have h0 : HasDerivAt (fun t => w.W (S.ex Z t) a b) (w.dW Z a b) (-(0 : ℝ)) := by simpa using w.hasDerivAtCoefficient Z a b
  have := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  simpa [Function.comp_def] using this
theorem unit_r {k : G} (hk : k ∈ S.K) : w.W k * (w.W k)ᴴ = 1 := mul_eq_one_comm.1 (w.unit k hk)
def dual : S.CoefficientSystem δ where
  W := contragredientCoefficients w
  sm a b x := smooth_W_inv_entry w b a x
  dW Z := -(w.dW Z)ᵀ
  hasDerivAtCoefficient Z a b := by
    have := hasDerivAt_W_ex_neg w Z b a
    simp only [contragredientCoefficients_apply, Matrix.transpose_apply, ex_inv, Matrix.neg_apply]
    exact this
  herm i := by
    ext a b
    have := congrFun (congrFun (w.herm i) b) a
    simp only [Matrix.conjTranspose_apply] at this
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.transpose_apply, star_neg]
    rw [← this]
  unit k hk := by
    have h := unit_r w (S.K.inv_mem hk)
    have e : ((w.W k⁻¹)ᵀ)ᴴ = ((w.W k⁻¹)ᴴ)ᵀ := by ext; simp
    rw [contragredientCoefficients_apply, e, ← Matrix.transpose_mul, h, Matrix.transpose_one]
  cas := w.cas
  casimirEq := by
    simp only [neg_mul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_sum, ← Matrix.transpose_sub, w.casimirEq,
      Matrix.transpose_smul, Matrix.transpose_one]
  I := w.Iᵀ
  I_eq x := by
    rw [contragredientCoefficients_apply, contragredientCoefficients_apply, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    congr 1
    have h := w.I_eq (S.θ x⁻¹)
    rw [S.θθ] at h
    rw [show (S.θ x)⁻¹ = S.θ x⁻¹ from (map_inv S.θ x).symm, h]
theorem dual_isDual : IsDual w (dual w) := ⟨fun _ => rfl, fun _ => rfl⟩
end DualCoefficientSmoothness
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedDerivativePairing
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

def twistVec (m : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (a : δ) : Finset ι → ℂ := fun P => ∑ b, m a b * v (P, b)
def tw (M : G → Matrix δ δ ℂ) (c : Frm G Gf ι δ) (a : δ) : LocallySymmetricDeRham.Frm G Gf ι := fun x => twistVec (M x.1) (c x) a
theorem twistVec_add (m : Matrix δ δ ℂ) (v v' : Finset ι × δ → ℂ) (a : δ) : twistVec m (v + v') a = twistVec m v a + twistVec m v' a := by
  funext P; simp [twistVec, mul_add, Finset.sum_add_distrib]
theorem twistVec_neg (m : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (a : δ) : twistVec m (-v) a = -twistVec m v a := by
  funext P; simp [twistVec]
theorem twistVec_smul (m : Matrix δ δ ℂ) (s : ℂ) (v : Finset ι × δ → ℂ) (a : δ) : twistVec m (s • v) a = s • twistVec m v a := by
  funext P; simp [twistVec, Finset.mul_sum, mul_left_comm]
theorem twistVec_sum {J : Type} (s : Finset J) (m : Matrix δ δ ℂ) (v : J → Finset ι × δ → ℂ) (a : δ) :
    twistVec m (∑ i ∈ s, v i) a = ∑ i ∈ s, twistVec m (v i) a := by
  funext P
  simp only [twistVec, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem twistVec_matrix_add (m m' : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (a : δ) : twistVec (m + m') v a = twistVec m v a + twistVec m' v a := by
  funext P; simp [twistVec, add_mul, Finset.sum_add_distrib]
theorem twistVec_matrix_neg (m : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (a : δ) : twistVec (-m) v a = -twistVec m v a := by
  funext P; simp [twistVec]
theorem twv_kronecker_mulVec (m : Matrix δ δ ℂ) (B : Matrix (Finset ι) (Finset ι) ℂ) (C : Matrix δ δ ℂ) (v : Finset ι × δ → ℂ) (a : δ) :
    twistVec m ((B ⊗ₖ C) *ᵥ v) a = B *ᵥ twistVec (m * C) v a := by
  funext P
  simp only [twistVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
theorem twistVec_kronecker_one_mulVec (m : Matrix δ δ ℂ) (B : Matrix (Finset ι) (Finset ι) ℂ) (v : Finset ι × δ → ℂ) (a : δ) :
    twistVec m ((B ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ v) a = B *ᵥ twistVec m v a := by rw [twv_kronecker_mulVec, mul_one]
def untwist₃ (m : Matrix δ δ ℂ) (F : δ → Finset ι → ℂ) : Finset ι × δ → ℂ := fun p => ∑ a, m p.2 a * F a p.1
theorem twistVec_untwist {m n : Matrix δ δ ℂ} (h : m * n = 1) (F : δ → Finset ι → ℂ) (a : δ) : twistVec m (untwist₃ n F) a = F a := by
  funext P
  have : ∑ b, m a b * ∑ e, n b e * F e P = ∑ e, (m * n) a e * F e P := by
    simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [twistVec, untwist₃]
  rw [this, h]
  simp [Matrix.one_apply]
theorem untwist_twistVec {m n : Matrix δ δ ℂ} (h : n * m = 1) (v : Finset ι × δ → ℂ) : untwist₃ n (fun a => twistVec m v a) = v := by
  funext p
  obtain ⟨P, b⟩ := p
  have : ∑ a, n b a * ∑ e, m a e * v (P, e) = ∑ e, (n * m) b e * v (P, e) := by
    simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [twistVec, untwist₃]
  rw [this, h]
  simp [Matrix.one_apply]
theorem eq_of_twv_eq {m n : Matrix δ δ ℂ} (h : n * m = 1) {v v' : Finset ι × δ → ℂ} (e : ∀ a, twistVec m v a = twistVec m v' a) : v = v' := by
  rw [← untwist_twistVec h v, ← untwist_twistVec h v']
  exact congrArg _ (funext e)
theorem pair (m n : Matrix δ δ ℂ) (h : n * m = 1) (v v' : δ → ℂ) :
    ∑ b, v b * conj (v' b) = ∑ a, (∑ b, m a b * v b) * conj (∑ b, nᴴ a b * v' b) := by
  have e1 : ∀ a, conj (∑ b, nᴴ a b * v' b) = (nᵀ *ᵥ fun b => conj (v' b)) a := fun a => by
    simp [Matrix.mulVec, dotProduct, map_sum, Matrix.conjTranspose_apply]
  have e2 : ∀ a, ∑ b, m a b * v b = (m *ᵥ v) a := fun a => rfl
  simp only [e1, e2]
  show _ = (m *ᵥ v) ⬝ᵥ (nᵀ *ᵥ fun b => conj (v' b))
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rfl
theorem pair_eq_sum_twv_mul_conj (m n : Matrix δ δ ℂ) (h : n * m = 1) (v v' : Finset ι × δ → ℂ) :
    ∑ p, v p * conj (v' p) = ∑ a, ∑ P, twistVec m v a P * conj (twistVec nᴴ v' a P) := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun P _ => pair m n h _ _
end TwistedDerivativePairing
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DecayReductionStatements
def DecayReductionCuspStep : Prop := Calc → GeodesicAction → SmoothingProperties → Cut → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ, EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m),
  L.K ≤ Kf → OpenLev L → ∀ T, ∃ T', ∀ (J : Finset (Fin m)) (j₀ : Fin m) β k, Form w Γ L β → HasFormDegree k β → Dec C β →
    VanishesHighInCusps C T (dExt w β) → j₀ ∉ J → (∀ j ∈ J, ∀ x, IsHighInCusp C j T x → β x = 0) →
    ∃ η, IsContinuousEquivariantForm w Γ L η ∧ IsBoundedForm η ∧ Form w Γ L (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η)) ∧
      HasFormDegree k (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η)) ∧ Dec C (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η)) ∧
      VanishesHighInCusps C T' (dExt w (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η))) ∧
      ∀ j ∈ insert j₀ J, ∀ x, IsHighInCusp C j T' x → (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η)) x = 0
def DeepCuspPrimitive : Prop := Calc → GeodesicAction → SmoothingProperties → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  ∀ (μ : Measure G) [IsTwoSidedHaarMeasure μ] Φ, EulerPoincareKernel S μ Φ → ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S Γ Kf m),
  L.K ≤ Kf → OpenLev L → ∀ T, ∃ T', ∀ (j : Fin m) β k, Form w Γ L β → HasFormDegree k β → Dec C β → VanishesHighInCusps C T (dExt w β) →
  ∃ η₀ : Frm G Gf ι δ, IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j)) L η₀ ∧ HasFormDegree (k - 1) η₀ ∧
    (∀ N : ℝ, ∃ B : ℝ, ∀ x, 0 < C.b j x → ‖η₀ x‖ ≤ B * Real.exp (-N * C.b j x) ∧
      ∀ j', ∀ γ ∈ Γ, 0 < C.b j' (γ * x) → ‖η₀ x‖ ≤ B * Real.exp (-N * C.b j' (γ * x))) ∧
    (∀ x, (∀ t, 0 ≤ t → β ((C.par j).flow t x) = 0) → η₀ x = 0) ∧
    (k = 0 → η₀ = 0) ∧ ∀ x, T' < C.b j x → dExt w (formSmoothing w μ Φ η₀) x = formSmoothing w μ Φ β x
end DecayReductionStatements
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector IsStarShapedChart Disc CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FinitenessReductionStatements
def Red : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → Cut → DecayingFormReduction → GeodesicAction → ClosedOrthogonalIsExact → Flat → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  IsStarShapedChart S → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
  ∀ k, ∃ T' : ℝ, ∀ β, Form w (latticeImage g) L β → HasFormDegree k β → dExt w β = 0 → HasCompactSupportModLattice (latticeImage g) β →
    ∃ β₀, Form w (latticeImage g) L β₀ ∧ HasFormDegree k β₀ ∧ dExt w β₀ = 0 ∧ VanishesHighInCusps C T' β₀ ∧ IsExactForm w (latticeImage g) L (β - β₀)
def TruncatedClosedFormsFinite : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → Cut → DecayingFormReduction → GeodesicAction → ClosedOrthogonalIsExact → Flat → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w =>
  IsStarShapedChart S → ∀ (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
  ∀ k (T' : ℝ), ∃ (n : ℕ) (c : Fin n → Frm G Gf ι δ), (∀ j, Form w (latticeImage g) L (c j) ∧ HasFormDegree k (c j) ∧ dExt w (c j) = 0 ∧ HasCompactSupportModLattice (latticeImage g) (c j)) ∧
    ∀ β, Form w (latticeImage g) L β → HasFormDegree k β → dExt w β = 0 → VanishesHighInCusps C T' β → ∃ z : Fin n → ℂ, IsExactForm w (latticeImage g) L (β - ∑ j, z j • c j)
end FinitenessReductionStatements
end AutomorphicCohomology
end
end
