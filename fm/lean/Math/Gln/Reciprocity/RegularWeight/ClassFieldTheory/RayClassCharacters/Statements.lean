import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {L : Fld} [NumberField L]
def IsPrincipalWithDivisor (T : Finset (Pl L)) (e : Pl L → ℕ) (x : ∀ v : Pl L, (Fv L v)ˣ) (d : Pl L →₀ ℤ) (γ : Lˣ) : Prop :=
  (∀ v ∈ T, ‖algebraMap L (Fv L v) γ * ((x v)⁻¹ : (Fv L v)ˣ) - 1‖ ≤ ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ e v) ∧
    ∀ u ∉ T, ‖algebraMap L (Fv L u) γ‖ = ‖(SymplecticTransfer.unif u : Fv L u)‖ ^ d u
def FrAt (w : Pl L) (φ : G) : Prop := ∃ P, TameTaylorWilesSystems.Ov w P ∧ IsFrob L P φ
def IsRay (T : Finset (Pl L)) (e : Pl L → ℕ) (N : Fld) : Prop :=
  FiniteDimensional ℚ N ∧ (∀ (w : Pl L) P, w ∉ T → TameTaylorWilesSystems.Ov w P → Ine P ⊓ Gal L ≤ Gal N) ∧
  (∀ g ∈ Gal L, ∀ h ∈ Gal L, g * h * g⁻¹ * h⁻¹ ∈ Gal N) ∧ (∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal N, g * h * g⁻¹ ∈ Gal N) ∧
  ∀ x : ∀ v : Pl L, (Fv L v)ˣ, ∃ g ∈ Gal L, ((∀ v ∈ T, x v = 1) → g = 1) ∧ ∀ (k : ℕ) (w : Fin k → Pl L) (φ : Fin k → G) (n : Fin k → ℤ),
    (∀ i, w i ∉ T ∧ FrAt (w i) (φ i)) → g⁻¹ * (List.ofFn fun i => φ i ^ n i).prod ∈ Gal N →
    ∃ γ : Lˣ, IsPrincipalWithDivisor T e x (∑ i, Finsupp.single (w i) (n i)) γ
def eig {K : Type} [Field K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) : Multiset K := A.charpoly.roots
end
structure IsInternalSequenceRep {l : ℕ} [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) {N : ℕ}
    (r : (ℕ → G) → GL (Fin N) (Ql l)) : Prop where
  mul : ∀ a b, (∀ n, a n ∈ Gal L) → (∀ n, b n ∈ Gal L) → r (a * b) = r a * r b
  fin : ∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ a, (∀ n, a n ∈ Gal L) → ∀ i j, (r a).val i j ∈ LocalLiftingRing.OE E
  int : ∀ K : ℕ, ∃ ρ : ℕ → G → Matrix (Fin N) (Fin N) (Ol l), (∀ᶠ n in (U : Filter ℕ),
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M, FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
      ∀ (w : Pl L) P, w ∉ S n → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Gal L, ∀ h ∈ Ine P ⊓ Gal L,
        FramedDeformation.CrystallineBox.Small K ((ρ n (g * h) - ρ n g).map (↑) : Matrix _ _ (Ql l))) ∧
    ∀ a, (∀ n, a n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), FramedDeformation.CrystallineBox.Small K ((ρ n (a n)).map (↑) - (r a).val : Matrix _ _ (Ql l))
def IsSemisimpleOnSequences {l : ℕ} [Fact l.Prime] (L : Fld) {N : ℕ} (r : (ℕ → G) → GL (Fin N) (Ql l)) : Prop :=
  ∀ V : Submodule (Ql l) (Fin N → Ql l), (∀ a, (∀ n, a n ∈ Gal L) → ∀ v ∈ V, (r a).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Ql l) (Fin N → Ql l), (∀ a, (∀ n, a n ∈ Gal L) → ∀ v ∈ V', (r a).val *ᵥ v ∈ V') ∧ IsCompl V V'
namespace T
def RayClassFieldExists : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (T : Finset (Pl L)) (e : Pl L → ℕ), ∃ N, IsRay T e N
def LocFin : Prop := ∀ (k : Fld) [NumberField k] (P : Ideal Zb) (n : ℕ), P.IsMaximal → ∃ N : Fld, FiniteDimensional ℚ N ∧
  ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n → IsHom (loc k P) f → LocalLiftingRing.Sm (loc k P) f → ∀ g ∈ loc k P ⊓ Gal N, f g = 1
def ResidualCentralCharacter : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (L : Fld) [NumberField L] [IsCMField L] (m l₂ : ℕ) (T Z : Finset (Pl L))
  (e : Pl L → ℕ) (N L₁ : Fld) (ρ ρ' : G → GL (Fin m) K) (θ θ' : G → Kˣ) (c : Pl L → K) (x : G) (q : Pl L) (Q : Ideal Zb),
  IsRay T e N → l₂.Prime → (2 * m).choose m ≤ l₂ → m < l₂ → IsHom (Gal L) ρ → IsHom (Gal L) ρ' → IsHom (Gal L) θ → IsHom (Gal L) θ' →
  LocalLiftingRing.Sm (Gal L) ρ → LocalLiftingRing.Sm (Gal L) ρ' → LocalLiftingRing.Sm (Gal L) θ → LocalLiftingRing.Sm (Gal L) θ' → FiniteDimensional ℚ L₁ → GalOver L L₁ →
  (∀ γ ∈ Gal L, ∃ σ ∈ Gal L, σ ∉ Gal L₁ ∧ σ * γ ∉ Gal L₁) → q ∉ T → TameTaylorWilesSystems.Ov q Q → x ∈ Ine Q ⊓ Gal L → x ∈ Gal L₁ →
  ρ x = 1 → ρ' x = 1 → θ x = 1 → IsPrimitiveRoot (θ' x : K) l₂ →
  (∀ (d : Pl L →₀ ℤ) (γ : Lˣ), (∀ w ∈ d.support, w ∉ T ∧ w ≠ q) → IsPrincipalWithDivisor T e 1 d γ → (d.prod fun w n => c w ^ n) = 1) →
  (∀ w, w ∉ T → w ≠ q → c w ≠ 0) →
  (∀ w φ, w ∉ Z → cP w ≠ w → FrAt w φ → φ ∉ Gal L₁ → ∃ a : Multiset K, a.card = m ∧ a.prod = c w ∧
    a ≤ (eig (ρ φ⁻¹).val).map (· * (θ φ⁻¹ : K)) + (eig (ρ' φ⁻¹).val).map (· * (θ' φ⁻¹ : K))) →
  (∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ w ∉ T ∧ w ≠ q ∧ cP w ≠ w ∧ FrAt w φ ∧ g⁻¹ * φ ∈ Gal M) →
  ∀ w φ, w ∉ T → w ≠ q → FrAt w φ → (∀ P, TameTaylorWilesSystems.Ov w P → ∀ h ∈ Ine P ⊓ Gal L, ρ h = 1 ∧ θ h = 1) →
    c w = (ρ φ⁻¹).val.det * (θ φ⁻¹ : K) ^ m
def GaloisUltralimitExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] (U : Ultrafilter ℕ) (S : ℕ → Set (Pl L)) (N : ℕ)
  (t : (ℕ → G) → Ql l) (a : ℕ → Ql l) (P : Ideal Zb) (j : Qb →+* Ql l) (Φ : PadicHodge.LRep l N → (ℕ → Ql l) → Prop),
  P.IsMaximal → PadicHodge.Ind j P → (∃ E : LocalLiftingRing.Cf l, FiniteDimensional ℚ_[l] E ∧ (∀ γ, t γ ∈ LocalLiftingRing.OE E) ∧ ∀ i, a i ∈ LocalLiftingRing.OE E) →
  (∀ K : ℕ, ∃ x : ℕ → G → Ql l, (∀ᶠ n in (U : Filter ℕ), ∃ (J : Type) (_ : Fintype J) (σ : J → Rep N (Ol l)) (b : J → ℕ → Ql l),
      (∀ i, IsRep (Gal L) (σ i) ∧ (∀ (w : Pl L) P', w ∉ S n → TameTaylorWilesSystems.Ov w P' → Unram L P' (σ i)) ∧ (∀ e, ‖b i e‖ ≤ 1) ∧
        Φ (PadicHodge.localPullbackRep j (σ i)) (b i)) ∧
      ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol l),
        (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ i) g).val.trace) (b i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x n g) a) Q‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ), ‖x n (γ n) - t γ‖ ≤ ‖(l : Ql l)‖ ^ K) →
  ∃ r : (ℕ → G) → GL (Fin N) (Ql l), IsInternalSequenceRep L U S r ∧ IsSemisimpleOnSequences L r ∧ (∀ γ, (∀ n, γ n ∈ Gal L) → (r γ).val.trace = t γ) ∧
    IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) ∧ IsRelationLimit (PadicHodge.localGaloisComap j L P) (fun g => r fun _ => PadicHodge.res j g) a Φ
def IwahoriHeckeIdentity : Prop := ∀ (L : Fld) [NumberField L] (v : Pl L) (N : ℕ),
  let I := ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)
  let K := ArithmeticGroupCohomology.Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))
  let q : ℚ := Ideal.absNorm v.asIdeal
  ∃ (a : I.Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)) (eK : MonoidAlgebra ℚ (GLv (Fin N) v)) (r : ℕ) (h h' : Fin r → MonoidAlgebra ℚ (GLv (Fin N) v)) (e : ℕ),
    (∀ i : Fin N, a.op ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin N ⊕ Fin N) ℚ) * (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) ℚ)) - 1 ∈ I.ideal) ∧
    (∀ i ≤ N, a.op (∏ b : Fin N, if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1) -
      (q ^ (i * (i - 1) / 2)) • ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N i) ∈ I.ideal) ∧
    (eK = ∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ)) ∧
    (∀ i ≤ N, (∀ y ∈ I.hecke, a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * y -
        y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈ I.ideal) ∧
      a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈ K.hecke ∧
      ∀ ρ : AutomorphicComparison.Rp (GLv (Fin N) v), ρ.Good → ρ.Sph → ∀ y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), ρ.π k y = y) →
        ((a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i))).coeff.sum fun g c => (c : ℂ) • ρ.π g y) =
          (((AutomorphicTensorProduct.sat ρ).map fun α => (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α).esymm i) • y) ∧
    (∀ k, h k ∈ I.hecke ∧ h' k ∈ I.hecke) ∧
    a.op ((∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((MvPolynomial.X (Sum.inl z.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) - q • (MvPolynomial.X (Sum.inl z.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ))) ^ e) -
      ∑ k, h k * eK * h' k ∈ I.ideal
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
abbrev PrimeToPFunctor.int {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (M : ProfiniteCoefficientModule A P.Δ) :=
  (𝒳.tw P M).rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x
def evL {O S : Type} [CommRing O] [CommRing S] [Algebra O S] {q m : ℕ} (t : PlaceRankIndex q m → Sˣ) : LaurentRingAtQ O q m →ₐ[O] S :=
  AddMonoidAlgebra.lift O S _ ((Units.coeHom S).comp
    { toFun := fun e => ∏ z, t z ^ Multiplicative.toAdd e z, map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add, Finset.prod_mul_distrib] })
def laurentVar (O : Type) [CommRing O] {q m : ℕ} (z : PlaceRankIndex q m) : LaurentRingAtQ O q m := AddMonoidAlgebra.single (Pi.single z 1) 1
def BlkInv {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (x : LaurentRingAtQ O q N) : Prop :=
  ∀ w : NormFunctor.WQ q N, (∀ i l, (w • ((i, l) : PlaceRankIndex q N)).2 ∈ B ↔ l ∈ B) → AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x = x
def BlkEqv {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (x : PlaceRankIndex q N → LaurentRingAtQ O q N) : Prop :=
  ∀ w : NormFunctor.WQ q N, (∀ i l, (w • ((i, l) : PlaceRankIndex q N)).2 ∈ B ↔ l ∈ B) → ∀ z, x (w • z) = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) (x z)
def blockEsymmSub {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (x : Fin q × Bool × Fin (N + 1)) : LaurentRingAtQ O q N :=
  (((if x.2.1 then B else Bᶜ).val.map fun a => laurentVar O (x.1, a)).esymm x.2.2) -
    algebraMap _ _ (((if x.2.1 then B else Bᶜ).val.map fun a => (τ (x.1, a) : O)).esymm x.2.2)
namespace T
def IntCl : Prop := TowerLongExactSequence → TwLaw → TwOf → Coef → ∀ (A Γ 𝒢 σ Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (D k h c p : ℕ) (M V : ProfiniteCoefficientModule A P.Δ) (a : σ) (ϖ : A)
  (v : Aˣ) (f : M.X →ₗ[A] V.X) (hf : ∀ δ x, f (M.act δ x) = V.act δ (f x)) (y : Ideal (∀ n, MvPolynomial σ (R n))) (j : ℕ),
  𝒳.HasBoundedCohomology (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D → 𝒳.HasBoundedCohomology P IntegralDuality.InvariantDownwardFamily.all 𝒮 D → h < k → IsTopologicallyNilpotentOn 𝒳.I M → IsTopologicallyNilpotentOn 𝒳.I V → NilpotentOnQuotients ϖ M →
  (∀ i, ∃ i', M.F i' ≤ (V.F i).comap f) → (∀ i, ∃ i', (V.F i').comap f ≤ M.F i ⊔ LinearMap.ker f) →
  (∀ x : V.X, (p : A) ^ c • x ∈ LinearMap.range f) →
  SmP P a ϖ k (filteredSubmodule₂ M (LinearMap.ker f) fun δ x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [hf, hx, map_zero]) →
  y.IsPrime → (p : ∀ n, MvPolynomial σ (R n)) ∉ y → 𝒳.al σ ϖ ∉ y → (∃ (e : ℕ) (x : A), (p : A) ^ e = ϖ * x) →
  (IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone (𝒳.th a (ϖ ^ h * v))).L U j) →
    IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy (Y := Y) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp V).cone (𝒳.th a (ϖ ^ h * v))).L U j)) ∧
  (¬ ZeroAt y (LinearMap.range (((𝒳.int P 𝒮 M).cone (𝒳.th a (ϖ ^ h * v))).lm U j)) →
    ¬ ZeroAt y (LinearMap.range (((𝒳.int P 𝒮 V).cone (𝒳.th a (ϖ ^ h * v))).lm U j)))
def ConeInt : Prop := ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (T' T : ComplexTower₂ R) (f : T'.Hom T) (θ : ∀ n, R n) (j i n : ℕ) (g b : R n),
  (∀ x : ComplexCohomology (T'.X n (f.σ i)) (j + 1), g • x = 0) → KillsCohomologyImage f j i n b → KillsCohomologyImage (f.cone θ) (j + 1) i n (g * b)
def FamilyAtQExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (ϖ : LocalLiftingRing.OE E) (q m N : ℕ) (B : Finset (Fin N)) (τ : PlaceRankIndex q N → (LocalLiftingRing.OE E)ˣ)
  (η' : Fin q → LocalLiftingRing.OE E) (κ : ℕ → ℕ), FiniteDimensional ℚ_[l] E → FramedDeformation.Unif ϖ → B.card = m → 0 < m →
  (∀ i a b, a ∈ B → b ∉ B → IsUnit ((τ (i, a) : LocalLiftingRing.OE E) - τ (i, b))) → (∀ i, ‖((ϖ * η' i : LocalLiftingRing.OE E) : Ql l)‖ < ‖((m * l : ℕ) : Ql l)‖) →
  ∃ c : ℕ → PlaceRankIndex q N → Fin 1 → LaurentRingAtQ (LocalLiftingRing.OE E) q N, Eqv c ∧
    (∀ n, ∃ (Q : Fin q × Bool × Fin (N + 1) → PlaceRankIndex q N → LaurentRingAtQ (LocalLiftingRing.OE E) q N) (y : PlaceRankIndex q N → LaurentRingAtQ (LocalLiftingRing.OE E) q N), (∀ x, BlkEqv B (Q x)) ∧ BlkEqv B y ∧
      ∀ z, c n z 0 = (if z.2 ∈ B then AddMonoidAlgebra.single (-Pi.single z 1) (η' z.1) else 0) + ∑ x, blockEsymmSub B τ x * Q x z +
        algebraMap _ _ (ϖ ^ κ n) * y z) ∧
    ∀ j, ∀ᶠ n in atTop, ∀ i (b : Bool), ∃ (r : ℕ) (x : Fin r → LaurentRingAtQ (LocalLiftingRing.OE E) q N) (g : Fin r → Fin j → LaurentRingAtQ (LocalLiftingRing.OE E) q N) (y : LaurentRingAtQ (LocalLiftingRing.OE E) q N),
      (∀ s, BlkInv B (x s)) ∧ BlkInv B y ∧ (∀ s k, g s k = algebraMap _ _ ϖ ∨ ∃ x', g s k = blockEsymmSub B τ x') ∧
      ∏ a ∈ (if b then B else Bᶜ), (1 + algebraMap _ _ ϖ * c n (i, a) 0) =
        algebraMap _ _ (if b then ∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : (LocalLiftingRing.OE E)ˣ)) else 1) + ∑ s, x s * ∏ k, g s k +
          algebraMap _ _ (ϖ ^ κ n) * y
def UnitEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (T : Finset (Pl L)) (e : Pl L → ℕ) (X : Finset (L →+* ℂ)), X.Nonempty →
  (∃ τ, τ ∉ X ∧ ComplexEmbedding.conjugate τ ∉ X) → ∃ γ : Lˣ, IsPrincipalWithDivisor T e 1 0 γ ∧ (∀ v ∈ T, ‖algebraMap L (Fv L v) γ‖ = 1) ∧
    IsCMField.complexConj L γ = γ ∧ ∀ n > 0, (∏ τ ∈ X, τ γ) ^ n ≠ 1
def PrincipalSplitPrimeExists : Prop := RayClassFieldExists → ∀ (L E₀ : Fld) [NumberField L] [IsCMField L], UnitarySimilitudeShimura.Base L E₀ →
  (∀ (Z : Finset (Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ∉ Z ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
    FrAt w φ ∧ g⁻¹ * φ ∈ Gal M) ∧
  ∀ (T Z : Finset (Pl L)) (e : Pl L → ℕ) (x : ∀ v : Pl L, (Fv L v)ˣ), ∃ (w : Pl L) (γ : Lˣ), w ∉ T ∧ w ∉ Z ∧ cP w ∉ Z ∧ cP w ≠ w ∧
    UnitarySimilitudeShimura.SplitE E₀ w ∧ IsPrincipalWithDivisor T e x (Finsupp.single w 1) γ
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ)
  (M : FiniteCoefficientModule A P.Δ)
def kernelConvolution (Z : 𝒢 →₀ Module.End A M.X) (f : 𝒢 → FX P F M) : 𝒢 → FX P F M := fun g => Z.sum fun x φ => fm F φ (f (g * x))
def IsKer (Z : 𝒢 →₀ Module.End A M.X) (β : indRep P F M ⟶ indRep P F M) : Prop :=
  ∀ f : IndS P F M, (show IndS P F M from β.hom f).1 = kernelConvolution P F M Z f.1
variable {F} in
def cosetKernelSum (Z : 𝒢 →₀ Module.End A M.X) (c : 𝒢 ⧸ P.K) : Module.End A M.X :=
  Z.sum fun x φ => if h : x⁻¹ * c.out ∈ P.K then φ * M.act ⟨_, P.le _ h⟩ else 0
def KerEq (Z Z' : 𝒢 →₀ Module.End A M.X) : Prop := ∀ c, cosetKernelSum P M Z c = cosetKernelSum P M Z' c
def endConvolution (Z Z' : 𝒢 →₀ Module.End A M.X) : 𝒢 →₀ Module.End A M.X := Z.sum fun x φ => Z'.sum fun y ψ => Finsupp.single (x * y) (φ * ψ)
def uOperatorKernel (a : σ) : 𝒢 →₀ Module.End A M.X := ∑ x ∈ P.rep a, Finsupp.single (x : 𝒢) (M.act x)
def IsCommutingHeckeKernel (Z : 𝒢 →₀ Module.End A M.X) : Prop :=
  (∀ k (hk : k ∈ P.K), KerEq P M (endConvolution P M (Finsupp.single k (M.act ⟨k, P.le k hk⟩)) Z) Z) ∧
    ∀ a, KerEq P M (endConvolution P M (uOperatorKernel P M a) Z) (endConvolution P M Z (uOperatorKernel P M a))
def interiorCohomology₂ {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (j : ℕ) :
    Submodule T (ComplexCohomology (cyC (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp N) j) :=
  LinearMap.range (hm (cyM (IntegralDuality.Mor.ofLe (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x)
    fun _ _ x => False.elim x) (𝟙 N)) j)
def KillsInteriorClasses {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) {N : Rep.{0} T Γ} (j : ℕ) (β : N ⟶ N) : Prop :=
  ∀ x ∈ interiorCohomology₂ 𝒮 N j, hm (coefficientChangeMap IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp β) j x = 0
end
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {Γ ι : Type} [Group Γ]
structure IsAdj (𝒩 : RepTower R Γ) (Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i) (𝒩' : RepTower (fun n => MvPolynomial ι (R n)) Γ)
    (e : ∀ n i, (𝒩'.N n i).V ≃+ (𝒩.N n i).V) : Prop where
  rho : ∀ n i γ x, e n i ((𝒩'.N n i).ρ γ x) = (𝒩.N n i).ρ γ (e n i x)
  con : ∀ n i (r : R n) x, e n i ((MvPolynomial.C r : MvPolynomial ι (R n)) • x) = r • e n i x
  var : ∀ n i a x, e n i ((MvPolynomial.X a : MvPolynomial ι (R n)) • x) = (Z a n i).hom (e n i x)
  tr : ∀ n i i' (h : i ≤ i') x, e n i ((𝒩'.tr n h).hom x) = (𝒩.tr n h).hom (e n i' x)
abbrev RepTower.int {Y : Type} [MulAction Γ Y] (𝒩 : RepTower R Γ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) :=
  𝒩.rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x
end
namespace T
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
def KerLaw : Prop := ∀ (A R Γ 𝒢 σ : Type) [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ _root_.Rep.{0} R Γ)
  [F.Additive] (M : FiniteCoefficientModule A P.Δ), (∀ Z, IsCommutingHeckeKernel P M Z → ∃ β, IsKer P F M Z β) ∧
  (∀ Z Z' β β', IsKer P F M Z β → IsKer P F M Z' β' → (KerEq P M Z Z' → β = β') ∧ IsKer P F M (endConvolution P M Z Z') (β' ≫ β) ∧
    IsKer P F M (Z + Z') (β + β')) ∧
  ∀ a, IsCommutingHeckeKernel P M (uOperatorKernel P M a) ∧ ∀ β, IsKer P F M (uOperatorKernel P M a) β → ∀ x, β.hom x = (MvPolynomial.X a : MvPolynomial σ R) • x
def IntAdj : Prop := TwLaw → IntPt → ConeInt → OperatorQuotientFinite → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (U : Ultrafilter ℕ) (Γ Y ι : Type) [Group Γ] [MulAction Γ Y] [IsLocalRing (PS E h)] (α : PS E h →+* ∀ n, R n) (𝒩 : RepTower R Γ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y)
  (Z : ι → ∀ n i, 𝒩.N n i ⟶ 𝒩.N n i) (θ g : ∀ n, R n) (j : ℕ) (y : (∀ n, R n) →+* Ql l), FiniteDimensional ℚ_[l] E →
  (∀ a b n i, Z a n i ≫ Z b n i = Z b n i ≫ Z a n i) → (∀ a n i i' (h : i ≤ i'), Z a n i' ≫ 𝒩.tr n h = 𝒩.tr n h ≫ Z a n i) →
  (𝒩.cy IntegralDuality.InvariantDownwardFamily.all 𝒮).Bdd U → (𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Bdd U →
  (∀ x ∈ IsLocalRing.maximalIdeal (PS E h), (𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Nil U (α x)) →
  IsFiniteUpToPower α l (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U (j + 1)) → IsIntegralPoint₂ (α.comp MvPowerSeries.C) y →
  (𝒩.cy IntegralDuality.InvariantDownwardFamily.all 𝒮).KillsCohomology₂ U (j + 1) g → ¬ ZeroAt (RingHom.ker y) (LinearMap.range (((𝒩.int 𝒮).cone θ).lm U (j + 1))) →
  ∃ (𝒩' : RepTower (fun n => MvPolynomial ι (R n)) Γ) (e : _) (y' : (∀ n, MvPolynomial ι (R n)) →+* Ql l), IsAdj 𝒩 Z 𝒩' e ∧
    (∀ b : ∀ n, R n, y' (fun n => MvPolynomial.C (b n)) = y b) ∧ (∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ t, y' t ∈ OE E') ∧
    (∀ b : ∀ n, MvPolynomial ι (R n), (∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ x : (𝒩'.N n i).V, b n • x = 0) → y' b = 0) ∧
    ∀ K : ℕ, ∃ i, ∃ x : ∀ n, MvPolynomial ι (R n) → Ql l, (∀ᶠ n in (U : Filter ℕ),
      (∀ b : MvPolynomial ι (R n), (∀ v ∈ interiorCohomology₂ 𝒮 (𝒩'.N n i) j, b • v = 0) → ‖x n (MvPolynomial.C (g n) * b)‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
      (∀ b, ‖x n b‖ ≤ 1) ∧ ‖x n 1 - 1‖ ≤ ‖(l : Ql l)‖ ^ K ∧ ∀ b b', ‖x n (b + b') - (x n b + x n b')‖ ≤ ‖(l : Ql l)‖ ^ K ∧
        ‖x n (b * b') - x n b * x n b'‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ b : ∀ n, MvPolynomial ι (R n), ∀ᶠ n in (U : Filter ℕ), ‖x n (b n) - y' b‖ ≤ ‖(l : Ql l)‖ ^ K
end T
end Classicality
end
end
section

open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {L : Fld} [NumberField L] [IsCMField L] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
def scaledHeckeEigenvalues (S : Finset (Pl L)) (v : Pl L) (κ : Ql p) (P : Cusp L (Fin N)) : UnitaryTraceFormula.Ix N S ⊕ ℕ → Ql p :=
  Sum.elim (fun x => ι.symm (UnitaryTraceFormula.ev x.1.1 N x.2 (AutomorphicTensorProduct.sat (P.loc x.1.1)))) fun e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial N v (AutomorphicTensorProduct.sat (P.loc v))).coeff e)
def CuspLim (U : Ultrafilter ℕ) (S : ℕ → Finset (Pl L)) (v : Pl L) (wt : (L →+* ℂ) → Fin N → ℤ) (κ : Ql p)
    (y : (∀ n, UnitaryTraceFormula.Ix N (S n)) → Ql p) (a : ℕ → Ql p) : Prop :=
  (∃ E : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E ∧ (∀ w, y w ∈ LocalLiftingRing.OE E) ∧ ∀ e, a e ∈ LocalLiftingRing.OE E) ∧
  ∀ K : ℕ, ∃ x : ∀ n, UnitaryTraceFormula.Ix N (S n) → Ql p, (∀ᶠ n in (U : Filter ℕ), ∃ (J : Type) (_ : Fintype J) (P : J → Cusp L (Fin N)),
      (∀ j, UnitaryTraceFormula.Coh wt (P j) ∧ UnitaryTraceFormula.SphIn (P j) ∧ (∀ w ∉ S n, ((P j).loc w).Sph) ∧ ((P j).loc v).Sph ∧ ∀ z, ‖scaledHeckeEigenvalues ι (S n) v κ (P j) z‖ ≤ 1) ∧
      ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix N (S n) ⊕ ℕ) (Ol p), (∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues ι (S n) v κ (P j)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (x n) a) Q‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
    ∀ w : ∀ n, UnitaryTraceFormula.Ix N (S n), ∀ᶠ n in (U : Filter ℕ), ‖x n (w n) - y w‖ ≤ ‖(p : Ql p)‖ ^ K
def htW (wt : (L →+* ℂ) → Fin N → ℤ) (j : Qb →+* Ql p) (δ : PadicHodge.Γ p) (l : Fin N) : ℤ :=
  wt (NonPolarizableAndCovers.emb ι L ((δ : Ql p →+* Ql p).comp j)) l.rev + l.val
def TrAt (S : ℕ → Finset (Pl L)) (A : Set (Pl L)) (y : (∀ n, UnitaryTraceFormula.Ix N (S n)) → Ql p) (r : (ℕ → G) → GL (Fin N) (Ql p)) : Prop :=
  ∀ (w : ∀ n, UnitaryTraceFormula.Ix N (S n)) (φ : ℕ → G), (∀ n, (w n).2.val = 1 ∧ (w n).1.1 ∈ A ∧ FrAt (w n).1.1 (φ n)) →
    (r fun n => (φ n)⁻¹).val.trace = y w
end
namespace T
def AllG (Φ : ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (_ι : Ql p ≃+* ℂ) (_U : Ultrafilter ℕ)
    (_S : ℕ → Finset (Pl L)) (v : Pl L) (_V : UnitarySimilitudeShimura.Over L v) (_j : Qb →+* Ql p) (_f : ℕ), Prop) : Prop :=
  ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (U : Ultrafilter ℕ) (S : ℕ → Finset (Pl L))
    (v : Pl L) (V : UnitarySimilitudeShimura.Over L v) (j : Qb →+* Ql p) (f : ℕ), (U : Filter ℕ) ≤ cofinite → (∀ n, UnitaryTraceFormula.ovP L p ⊆ S n) → v ∈ UnitaryTraceFormula.ovP L p →
    PadicHodge.Ind j V.P → UnitarySimilitudeShimura.qw v = p ^ f → Φ L p ι U S v V j f
def CuspFormRepAtSphericalPlace : Prop := AllG fun L _ _ p _ ι U S v V j f => ∀ (n : ℕ) (wt : (L →+* ℂ) → Fin (n + 1) → ℤ) (κ : Ql p) (P : Cusp L (Fin (n + 1))),
  UnitaryTraceFormula.Coh wt P → (∀ τ, Antitone (wt τ)) → (P.loc v).Sph → (∀ e, ‖κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) v (AutomorphicTensorProduct.sat (P.loc v))).coeff e)‖ ≤ 1) →
  ∃ r : Rep (n + 1) (Ol p), IsRep (Gal L) r ∧ (∀ (w : Pl L) (W : UnitarySimilitudeShimura.Over L w), w ∉ UnitaryTraceFormula.ovP L p → (P.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L W.P r (UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) ∧
    IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ (PadicHodge.localPullbackRep j r) fun e => κ * ι.symm ((UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) v (AutomorphicTensorProduct.sat (P.loc v))).coeff e)
def LimitCuspFormGaloisRep : Prop := CuspFormRepAtSphericalPlace → GaloisUltralimitExists → AllG fun L _ _ p _ ι U S v V j f => ∀ (n : ℕ) (wt : (L →+* ℂ) → Fin (n + 1) → ℤ) (κ : Ql p)
  (y : (∀ k, UnitaryTraceFormula.Ix (n + 1) (S k)) → Ql p) (a : ℕ → Ql p), (∀ τ, Antitone (wt τ)) → CuspLim ι U S v wt κ y a →
  ∃ r : (ℕ → G) → GL (Fin (n + 1)) (Ql p), IsInternalSequenceRep L U (fun k => S k) r ∧ IsSemisimpleOnSequences L r ∧ TrAt S Set.univ y r ∧
    IsIntegralRepOverFiniteExt (PadicHodge.localGaloisComap j L V.P) (fun g => r fun _ => PadicHodge.res j g) ∧
    IsRelationLimit (PadicHodge.localGaloisComap j L V.P) (fun g => r fun _ => PadicHodge.res j g) a (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ)
def SeqLim : Prop := WeightedShifting.TraceEqOfEqOffCharacterKernel → WeightedShifting.TaylorZ → ∀ (L : Fld) [NumberField L] [IsCMField L] (p : ℕ) [Fact p.Prime] (U : Ultrafilter ℕ)
  (S S' : ℕ → Finset (Pl L)) (N : ℕ) (ψ : G → (Ql p)ˣ) (r : ℕ → (ℕ → G) → GL (Fin N) (Ql p)) (y : ℕ → (∀ n, UnitaryTraceFormula.Ix N (S n)) → Ql p)
  (r₀ : (ℕ → G) → GL (Fin N) (Ql p)) (y₀ : (∀ n, UnitaryTraceFormula.Ix N (S n)) → Ql p) (A : Set (Pl L)), PhiModuleTheory.T.ConjugatesConvergeOfTraces p → (U : Filter ℕ) ≤ cofinite → 0 < N →
  IsHom (Gal L) ψ → LocalLiftingRing.Sm (Gal L) ψ → (∀ e : ℕ, 0 < e → e ≤ (N + N) ^ 2 → ∃ g ∈ Gal L, ψ g ^ e ≠ 1) →
  (∀ (Z : Finset (Pl L)), ∀ g ∈ Gal L, ∀ M : Fld, FiniteDimensional ℚ M → ∃ w φ, w ∉ Z ∧ cP w ≠ w ∧ (ψ g ≠ 1 → w ∈ A) ∧
    FrAt w φ ∧ g⁻¹ * φ ∈ Gal M) →
  (∀ k, IsInternalSequenceRep L U (fun n => S n) (r k) ∧ TrAt S Set.univ (y k) (r k)) → IsInternalSequenceRep L U (fun n => S' n) r₀ → IsSemisimpleOnSequences L r₀ → TrAt S A y₀ r₀ →
  (∀ k w, ‖y k w - y₀ w‖ ≤ ‖(p : Ql p)‖ ^ k) →
  ∃ X : ℕ → GL (Fin N) (Ql p), ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ a b,
    ‖(X k * r k γ * (X k)⁻¹).val a b - (r₀ γ).val a b‖ ≤ ε
def RefinedPointConjStable : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (f N : ℕ) (W : PadicHodge.Γ p → Fin N → ℤ) (α : Fin N → Ql p)
  (ρ : PadicHodge.LRep p N) (X : GL (Fin N) (Ql p)), IsRefinedCrystallinePoint H f W α ρ → (∀ g ∈ H, ∀ s t, ‖(X * ρ g * X⁻¹).val s t‖ ≤ 1) →
  IsRefinedCrystallinePoint H f W α fun g => X * ρ g * X⁻¹
end T
end Classicality
end
end
section

open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open IntegralDuality (InteriorCohomology unitaryIsotropicSubspaces)
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def IwahoriHeckeIdentityData {L : Fld} [NumberField L] (v : Pl L) (N : ℕ) (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)).Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))
    (eK : MonoidAlgebra ℚ (GLv (Fin N) v)) {r : ℕ} (h h' : Fin r → MonoidAlgebra ℚ (GLv (Fin N) v)) (e : ℕ) : Prop :=
  let I := ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw v N)
  let K := ArithmeticGroupCohomology.Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))
  let q : ℚ := Ideal.absNorm v.asIdeal
  (∀ i : Fin N, a.op ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin N ⊕ Fin N) ℚ) * (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin N ⊕ Fin N) ℚ)) - 1 ∈ I.ideal) ∧
    (∀ i ≤ N, a.op (∏ b : Fin N, if b.val < i then (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1) -
      (q ^ (i * (i - 1) / 2)) • ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N i) ∈ I.ideal) ∧
    (eK = ∑ᶠ x ∈ {x : GLv (Fin N) v ⧸ AutomorphicRepresentationsGL.Iw v N | x.out ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)}, MonoidAlgebra.single x.out (1 : ℚ)) ∧
    (∀ i ≤ N, (∀ y ∈ I.hecke, a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) * y -
        y * a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈ I.ideal) ∧
      a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i)) ∈ K.hecke ∧
      ∀ ρ : AutomorphicComparison.Rp (GLv (Fin N) v), ρ.Good → ρ.Sph → ∀ y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), ρ.π k y = y) →
        ((a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i))).coeff.sum fun g c => (c : ℂ) • ρ.π g y) =
          (((AutomorphicTensorProduct.sat ρ).map fun α => (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α).esymm i) • y) ∧
    (∀ k, h k ∈ I.hecke ∧ h' k ∈ I.hecke) ∧
    a.op ((∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((MvPolynomial.X (Sum.inl z.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) - q • (MvPolynomial.X (Sum.inl z.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ))) ^ e) -
      ∑ k, h k * eK * h' k ∈ I.ideal
theorem iwahoriHeckeIdentityData_of_identity (h : T.IwahoriHeckeIdentity) (L : Fld) [NumberField L] (v : Pl L) (N : ℕ) :
    ∃ a eK r, ∃ (h h' : Fin r → _) (e : ℕ), IwahoriHeckeIdentityData v N a eK h h' e := h L v N
section
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]
def scQ (κ : Ql p) (z : MonoidAlgebra ℚ H) : MonoidAlgebra (Ql p) H := ∑ g ∈ z.coeff.support, MonoidAlgebra.single g (κ * (z.coeff g : Ql p))
def cfT (N e : ℕ) : MvPolynomial (Fin N ⊕ Fin N) ℚ :=
  if e ≤ N then (-1) ^ (N - e) * MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ (N - e)) else 0
def offDiagonalThetaProduct (N : ℕ) (q : ℚ) : MvPolynomial (Fin N ⊕ Fin N) ℚ := ∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag,
  ((MvPolynomial.X (Sum.inl z.1) : MvPolynomial (Fin N ⊕ Fin N) ℚ) - q • (MvPolynomial.X (Sum.inl z.2) : MvPolynomial (Fin N ⊕ Fin N) ℚ))
def ApH {T : Type} [CommRing T] (K : ℕ) (x : T → Ql p) : Prop :=
  (∀ b, ‖x b‖ ≤ 1) ∧ ‖x 1 - 1‖ ≤ ‖(p : Ql p)‖ ^ K ∧ ∀ b b', ‖x (b + b') - (x b + x b')‖ ≤ ‖(p : Ql p)‖ ^ K ∧
    ‖x (b * b') - x b * x b'‖ ≤ ‖(p : Ql p)‖ ^ K
end
namespace T
variable [Rank]
def IwahoriGaloisDeterminant : Prop := AutomorphicCohomology.ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : AutomorphicCohomology.UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (E' : LocalLiftingRing.Cf p) (M' T : Type) [AddCommGroup M'] [Module (LocalLiftingRing.OE E') M']
  [Algebra (LocalLiftingRing.OE E') (Ol p)] [CommRing T] [Algebra (LocalLiftingRing.OE E') T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) (LocalLiftingRing.OE E'))
  (κ' : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) M') (κ : Representation (LocalLiftingRing.OE E') (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : _root_.Rep.{0} T (UUq E)) ev
  (s : UnitaryTraceFormula.Ix (2 * Rank.r) S → T) (z : ℕ → T) (ξ : T) a eK (r : ℕ) (h h' : Fin r → _) (e : ℕ) (c c' : Ql p) (K : ℕ) (x : T → Ql p) (g : T),
  FiniteDimensional ℚ_[p] E' → (∀ o : LocalLiftingRing.OE E', AutomorphicCohomology.toQ (p := p) o = o) → Finite M' → (∀ y : M', (p : LocalLiftingRing.OE E') ^ k • y = 0) →
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J v = AutomorphicRepresentationsGL.Iw v (2 * Rank.r) → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) →
  ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ (Function.update J v (SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))))) → (∀ w, (ℓ : 𝓞 E) ∈ w.asIdeal → w ∉ S) →
  AutomorphicCohomology.WeightComponentContinuity ι l v W → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)), ∀ i j, W u i j ∈ LocalLiftingRing.OE E') →
  (∀ u : unitaryProductLevel₂ J, (W₀ u).map (AutomorphicCohomology.toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 = 1) → κ' u = 1) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = AutomorphicCohomology.matrixActionEnd (W₀ u) fun i => κ' u (y i)) → AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  IwahoriHeckeIdentityData v (2 * Rank.r) a eK h h' e →
  (∀ i, ∀ u ∈ (h i).coeff.support ∪ (h' i).coeff.support, ∀ a b, c' * ((h i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E' ∧
    c' * ((h' i).coeff u : Ql p) * W u a b ∈ LocalLiftingRing.OE E') →
  (∀ y, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev y.1.1 (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup y.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk y.1.1 (2 * Rank.r) y.2)) (s y)) →
  (∀ i, AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ c (a.op (cfT (2 * Rank.r) i))) (z i)) →
  AutomorphicCohomology.OpV (Λ := LocalLiftingRing.OE E') W 𝓜 ev v (scQ (c' ^ 2) (a.op (offDiagonalThetaProduct (2 * Rank.r) (Ideal.absNorm v.asIdeal) ^ e))) ξ →
  ApH K x → (∀ o, ‖x (algebraMap (LocalLiftingRing.OE E') T o) - o‖ ≤ ‖(p : Ql p)‖ ^ K) →
  (∀ b : T, (∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (AutomorphicCohomology.middleDegree E), b • y = 0) → ‖x (g * b)‖ ≤ ‖(p : Ql p)‖ ^ K) →
  ∃ (m : ℕ) (P : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (P j) ∧ UnitaryTraceFormula.SphIn (P j) ∧ (∀ w ∉ S, ((P j).loc w).Sph) ∧ ((P j).loc v).Sph ∧ ∀ y, ‖scaledHeckeEigenvalues ι S v c (P j) y‖ ≤ 1) ∧
    ∀ Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * Rank.r) S ⊕ ℕ) (Ol p), (∀ j, MvPolynomial.aeval (scaledHeckeEigenvalues ι S v c (P j)) Q = 0) →
      ‖x g * x ξ * MvPolynomial.aeval (fun y => x (s y)) (WeightedShifting.gen p (2 * Rank.r) S ℓ) ^ N₁ *
        MvPolynomial.aeval (Sum.elim (fun y => x (s y)) fun i => x (z i)) Q‖ ≤ ‖(p : Ql p)‖ ^ K
def IwahoriGaloisDeterminantOf : Prop := AutomorphicCohomology.MaximalLevelStatement → IwahoriGaloisDeterminant
end T
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi piQ diamondElementPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
instance instAlgR {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ) : Algebra A (𝒬.R J n) := (𝒬.o J n).toAlgebra
def KillsCohomologyAtLevel {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
    (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n j : ℕ) (g : R n) : Prop := ∀ a : FiniteCoefficientModule A P.Δ,
  (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ x : ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j, (C g : MvPolynomial σ (R n)) • x = 0
namespace T
def ForallGLData (Φ : ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q h : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (𝒬 : GlobalLevelData Λ m (GLa L m)) (Jl : LvJ L m) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (O A 𝒢 σ : Type) [CommRing O] [CommRing A]
    [Algebra O A] [Group 𝒢] (J : Ideal A) (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m),
    CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c → HeckeMonoidDatum (GLq L m) 𝒢 σ → (GLa L m →* 𝒢) → Prop) : Prop :=
  ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q h : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (𝒬 : GlobalLevelData Λ m (GLa L m)) (Jl : LvJ L m) (S : Finset (Pl L)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (O A 𝒢 σ : Type) [CommRing O] [CommRing A]
    [Algebra O A] [Group 𝒢] (J : Ideal A) (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)
    (P : HeckeMonoidDatum (GLq L m) 𝒢 σ) (jp : GLa L m →* 𝒢), 0 < m → GeneralLinearGlobalData 𝒬 Jl ix → IsHyperspecialOutsideLevel l Jl S → GeneralLinearAtP l jp Jl P → (∀ a, η a ∈ J) → (l : A) ∈ J →
    Φ L m l q h U Λ 𝒬 Jl S ix O A 𝒢 σ J η c Pk P jp
def GeneralLinearCohomologyBounds : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  let D := Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1
  FinAll (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ FinAll Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all (bdG L m) D ∧ FinAll Pk.𝒟 P (bdG L m) IntegralDuality.InvariantDownwardFamily.emp D ∧
  ∀ (Y : Type) [MulAction (GLq L m) Y] [Nonempty Y], FinAll (Y := Y) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ CohomologyVanishesAbove (Y := Y) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D
def KernelCharacterBounds : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (r : ℕ) (ν₀ : Lˣ →* Multiplicative (Fin r → ℤ))
  (ν : GLq L m →* Multiplicative (Fin r → ℤ)), (∀ γ, ν γ = ν₀ (Matrix.GeneralLinearGroup.det γ)) →
  (ν₀.comp (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L))).range.FiniteIndex →
  FinAll (Y := GLLines L m) (Pk.𝒟.sub ν.ker) (P.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)
def NuEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m : ℕ), 0 < m →
  ∃ (ν₀ : Lˣ →* Multiplicative (Fin (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) → ℤ)) (ν : GLq L m →* Multiplicative (Fin (Fintype.card (AutomorphicRepresentationsGL.CP L) - 1) → ℤ)),
    (∀ γ, ν γ = ν₀ (Matrix.GeneralLinearGroup.det γ)) ∧ Function.Surjective ν ∧
    (ν₀.comp (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L))).range.FiniteIndex
def CentralElementsAction : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (n : ℕ) (γ : Lˣ) (lst : List (𝒬.I n))
  (a b : Fin q → ℤ), (∀ i ∈ lst, (ix n i).2.1 = m) →
  rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) γ) * ((lst.map fun i => localToAdelicGL (ix n i).1
      (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m m else (UnitaryTraceFormula.tk (ix n i).1 m m)⁻¹)).prod *
    (𝒬.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (Λ.π n i ^ a i * Λ.u n i ^ b i) Finset.univ))⁻¹ ∈ (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) →
  ∃ c₀ : 𝒬.WeylInvariantLevelRing J n, InvariantRing.val _ _ c₀ = (lst.map (𝒬.op J n)).prod * (∏ z, 𝒬.t J n z ^ a z.1 * 𝒬.δ J n z ^ b z.1 : (𝒬.R J n)ˣ) ∧
    ∀ X (v : ((Pk.𝒟.F n).obj X).V), c₀ • ((Pk.𝒟.F n).obj X).ρ (Matrix.GeneralLinearGroup.scalar (Fin m) γ) v = v
def BdAnn : Prop := ∀ m q D : ℕ, ∃ N : ℕ, ForallGLData fun L _ _ m' l q' h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => m' = m → q' = q →
  Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1 ≤ D → ∀ (E : Cf l) [Algebra (OE E) A] (Sn : ℕ → Finset (Pl L)) (e : ∀ n, WeightedShifting.IxG m' (Sn n) → 𝒬.I n),
  FiniteDimensional ℚ_[l] E → (∀ n x, ix n (e n x) = (x.1.1, x.2.1.val, x.2.2)) → (∀ n, S ⊆ Sn n ∧ ∀ i, Λ.w n i ∈ Sn n) →
  ∀ a : FiniteCoefficientModule A P.Δ, ∃ (k₀ : ℕ) (mm₀ : Pl L → ℕ), ∀ n, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∀ k ≥ k₀, ∀ mm : Pl L → ℕ,
    (∀ w ∈ S, mm₀ w ≤ mm w) → (∀ i, 1 ≤ mm (Λ.w n i)) → ∀ (Ac : (WeightedShifting.hyperspecialAwayLevel l m' (Sn n)).Act (WeightedShifting.HeckeRingGLAwayS l m' (Sn n))), WeightedShifting.IsSphG l Ac →
    ∀ t : MvPolynomial (WeightedShifting.IxG m' (Sn n)) (OE E), (∀ s : Finset ℕ, s.Nonempty → (∀ j ∈ s, 0 < j ∧ j < m') → ∀ j ≤ D,
      t.map (WeightedShifting.integersInclusion E) ∈ Module.annihilator (WeightedShifting.HeckeRingGLAwayS l m' (Sn n)) (WeightedShifting.HeckeCohomologyGL l Ac (WeightedShifting.cong m' (Sn n) mm ⊓ AutomorphicCohomology.standardParabolic L m' s) k j)) →
    ∀ j (x : ComplexCohomology (cyC (bdG L m') IntegralDuality.InvariantDownwardFamily.emp (indRep P (Pk.𝒟.F n) a)) j),
      (C ((Fintype.card (NormFunctor.WQ q' m') : 𝒬.WeylInvariantLevelRing J n) * 𝒬.tW J n (eval₂ (C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) A)))
        (fun x => X (e n x)) t) ^ N) : MvPolynomial σ (𝒬.WeylInvariantLevelRing J n)) • x = 0
def ForallUnitaryData (Φ : ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q h : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (S S₀ : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ) (O A 𝒢 σ : Type) [CommRing O]
    [CommRing A] [Algebra O A] [Group 𝒢] (J : Ideal A) (η : Fin h → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O q (2 * Rank.r)),
    CochainPackage 𝒬 J (UUq L) (AdelicUnitaryBiSet (hU l S Jt)) η c → HeckeMonoidDatum (UUq L) 𝒢 σ → (UUa L →* 𝒢) → Prop) : Prop :=
  ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q h : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
    (S S₀ : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (ix : ∀ n, 𝒬.I n → Pl L × ℕ) (O A 𝒢 σ : Type) [CommRing O]
    [CommRing A] [Algebra O A] [Group 𝒢] (J : Ideal A) (η : Fin h → A) (c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O q (2 * Rank.r))
    (Pk : CochainPackage 𝒬 J (UUq L) (AdelicUnitaryBiSet (hU l S Jt)) η c) (P : HeckeMonoidDatum (UUq L) 𝒢 σ) (jp : UUa L →* 𝒢), 0 < Rank.r → UnitaryLift.Unr L → UnitaryGlobalData 𝒬 ix →
    (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l → AutomorphicCohomology.LevelShape l S₀ S Jt → UnitaryDataAtPrime l jp Jt P → (∀ a, η a ∈ J) → (l : A) ∈ J →
    Φ L l q h U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ J η c Pk P jp
def UnitaryCohomologyBounds : Prop := ForallUnitaryData fun {_} L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  let D := 2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)
  FinAll (Y := UnitaryLines L) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D ∧ FinAll Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all (bdU L) D ∧
    QuotientCohomologyVanishesAbove Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all (bdU L) D (𝒬.δ J) (𝒬.P J η c)
def LevelIsInducedModule : Prop := ForallUnitaryData fun {_} L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∃ sp : 𝒢 →* UUa L,
  (∀ y, jp (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) ∧ ∀ n, ∃ Jn : AutomorphicCohomology.LocalLevelFamily L, (∀ w, (∀ i, w ≠ Λ.w n i) → Jn w = Jt w) ∧
    (∀ i, Jn (Λ.w n i) = NormFunctor.IwahoriPowerSubgroup (Λ.w n i) (2 * Rank.r) (l ^ n)) ∧
    (∀ Sn : Finset (Pl L), (∀ w, w ∈ Sn ↔ w ∈ S ∨ ∃ i, w = Λ.w n i ∨ w = cP (Λ.w n i)) → AutomorphicCohomology.LevelShape l S₀ Sn Jn) ∧
    ∀ a : FiniteCoefficientModule A P.Δ, (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ → ∃ (κ : Representation A (unitaryProductLevel₂ Jn) a.X) (ev : _),
      AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jn) κ (indRep P (Pk.𝒞.F n) a) ev ∧ (∀ (k : unitaryProductLevel₂ Jn) (hk : jp k.1 ∈ P.Δ), κ k = a.act ⟨_, hk⟩) ∧
      (∀ k : unitaryProductLevel₂ Jn, jp k.1 ∈ P.K) ∧
      (∀ i, AutomorphicCohomology.KerOp (Λ := A) (indRep P (Pk.𝒞.F n) a) ev (C (𝒬.op J n i)) ((𝒬.X n i).map fun x => Finsupp.single ((sp (jp x.1))⁻¹ * x.1) 1).sum) ∧
      ∀ Z β, IsKer P (Pk.𝒞.F n) a Z β → ∀ x g, ev (β.hom x) g = Z.sum fun y φ => φ (ev x (g * sp y))
def UnitaryCohomologyVanishing : Prop := ∀ r₀ d q : ℕ, ∃ N₁ N : ℕ, ForallUnitaryData fun {_} L _ _ l q' h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
  Rank.r = r₀ → q' = q → Fintype.card (AutomorphicRepresentationsGL.CP L) = d → MiddleDegreeVanishing.HasImagQuadraticSplitAtTwo L → UnitaryTraceFormula.IsLargeCMField L (2 * Rank.r) → ∃ bad : ℕ → Finset ℕ, ∀ (ℓ : ℕ → ℕ) (g : ∀ n, 𝒬.T J n),
    (∀ n, (ℓ n).Prime ∧ ℓ n ∉ bad n ∧ MiddleDegreeVanishing.SplitsCompletelyIn L (ℓ n) ∧ IsGenU 𝒬 ix J n (ℓ n) (g n)) →
    (∀ n, ∀ j < AutomorphicCohomology.middleDegree L, KillsCohomologyAtLevel (Y := UnitaryLines L) Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (algebraMap (𝒬.T J n) (𝒬.R J n) (g n ^ N₁))) ∧
    let b := fun n => (Fintype.card (NormFunctor.WQ q' (2 * Rank.r)) : 𝒬.WeylInvariantLevelRing J n) * 𝒬.tW J n (g n ^ N)
    (∀ j < AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology (Y := UnitaryLines L) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j b) ∧ ∀ j > AutomorphicCohomology.middleDegree L, KillsAllFiniteCohomology Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all (bdU L) j b
def IntSh : Prop := ∀ (A Γ 𝒢 σ Y ι W κ : Type) [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] [Fintype ι] [Group W] [Fintype W] [Fintype κ]
  (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)] (𝒞 ℰ : PrimeToPFunctor A Γ U R)
  (𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W) (M : ℕ → ℕ) (δ : ∀ n, ι → (R n)ˣ) Pl s i (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (n q : ℕ) (g : InvariantRing (R n) W)
  (a : FiniteCoefficientModule A P.Δ) (t : κ → InvariantRing (R n) W) (Z : κ → 𝒢 →₀ Module.End A a.X) (βC : κ → (indRep P (𝒞.F n) a ⟶ indRep P (𝒞.F n) a))
  (βD : κ → (indRep P (𝒟.F n) a ⟶ indRep P (𝒟.F n) a)), IsElim 𝒞 ℰ M δ Pl → IsNorm ℰ 𝒟 s i →
  (𝒞.I ^ 𝒞.κ n • ⊤ : Submodule A a.X) = ⊥ → (∀ j < q, KillsCohomologyAtLevel (Y := Y) 𝒞 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp n j (InvariantRing.val _ W g)) →
  (∀ k, IsCommutingHeckeKernel P a (Z k) ∧ IsKer P (𝒞.F n) a (Z k) (βC k) ∧ IsKer P (𝒟.F n) a (Z k) (βD k)) →
  KillsInteriorClasses 𝒮 q (∑ k, (C (InvariantRing.val _ W (t k)) : MvPolynomial σ (R n)) • βC k) →
  KillsInteriorClasses 𝒮 q (∑ k, (C ((Fintype.card W : InvariantRing (R n) W) * g ^ (q + 1) ^ Fintype.card ι * t k) : MvPolynomial σ (InvariantRing (R n) W)) • βD k)
end T
end Classicality
end
end
