import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.BocksteinCupProduct
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ConnectingMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.WeightAnnihilation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
section
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AlphaTopFactorLift
open SubrepresentationProjection SubrepresentationShortExact FiltrationQuotientMaps GradedPieceAnnihilation DoubleProductPolynomial

theorem alphaTopF (h1 : SemilinearLongExactAnnihilation) (h2 : WtKill) {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q)
  (R s n : ℕ) (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (φ : Γ →* Γ) (t : Fin R → Λ) (c : Λ → T)
  (W : Rep T Γ) (V : Rep T Γ) (κ : V ⟶ W) (u : V.V →ₗ[T] V.V) (uW : W.V →ₗ[T] W.V) (F : ℕ → Submodule T V.V) (e : ℕ → T)
  (hπ : Function.Surjective π) (hφ : ∀ γ, π (φ γ) = π γ) (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
  (ht : ∀ γ i, y (φ γ) i = t i * y γ i) (hM : HasMonomialCohomologyBasis Λ π.ker y) (hcV : Via c V.V) (hu : IsSemi V φ u) (huW : IsSemi W φ uW)
  (hκs : Function.Surjective κ.hom) (hκu : ∀ v, κ.hom (u v) = uW (κ.hom v)) (hF0 : F 0 = ⊥)
  (hFs : F s = LinearMap.ker κ.hom.toLinearMap) (hmono : Monotone F)
  (hst : ∀ i γ, ∀ v ∈ F i, V.ρ γ v ∈ F i) (hue : ∀ i, ∀ v ∈ F (i + 1), u v - e (i + 1) • v ∈ F i)
  (hN : ∀ i, ∀ γ ∈ π.ker, ∀ v ∈ F (i + 1), V.ρ γ v - v ∈ F i)
  (x : groupCohomology W n) (hx : Pure W φ uW n (e 0) x) :
    ∃ z : groupCohomology V n, groupCohomology.map (MonoidHom.id Γ) κ n z =
      (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
        (fun I : Finset (Fin R) => I.card ≤ n + 1), (e 0 - e i * c (∏ j ∈ I, t j))) • x := by
  have hSt : ∀ i, ∀ γ, ∀ v ∈ F i, V.ρ γ v ∈ F i := fun i γ v hv => hst i γ v hv
  have huF : ∀ i, ∀ v ∈ F i, u v ∈ F i := uMem u F e hmono (fun v hv => by
    rw [hF0] at hv ⊢
    rw [(Submodule.mem_bot T).1 hv, map_zero]
    exact Submodule.zero_mem _) hue
  have sF := fun k => restrict_semiequivariant φ u hu (F k) (hSt k) (huF k)
  have claim : ∀ i, ∀ z : groupCohomology (stableSubmoduleRep₃ V (F i) (hSt i)) (n + 1),
      Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1))
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) z = 0 := by
    intro i
    induction i with
    | zero =>
      intro z
      rw [cohBot V (hSt 0) hF0 (n + 1) z, map_zero]
    | succ i ih =>
      intro z
      have hle : F i ≤ F (i + 1) := hmono (Nat.le_succ i)
      have sE := smul_id_semiequivariant π φ hφ (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)) (e (i + 1))
      have hX := subquotient_shortExact π hπ V (hSt i) (hSt (i + 1)) (hN i) hle
      have hg : ∀ v, (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom ((u.restrict (huF (i + 1))) v) =
          (e (i + 1) • LinearMap.id : (pc π hπ V (hSt i) (hSt (i + 1)) (hN i)).V →ₗ[T] _)
            ((proj π hπ V (hSt i) (hSt (i + 1)) (hN i)).hom v) := fun v => by
        show (low V (F i) (F (i + 1))).mkQ (u.restrict (huF (i + 1)) v) =
          e (i + 1) • (low V (F i) (F (i + 1))).mkQ v
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hue i v.1 v.2
      have hnatg : ∀ q, map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)
          (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1) q) = EigenvectorPolynomialAction.op _ φ _ sE (n + 1)
          (map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1) q) := fun q => EigenvectorPolynomialAction.induced_operators_naturality (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) φ
        (u.restrict (huF (i + 1))) (e (i + 1) • LinearMap.id) hg (n + 1) _ _
        (EigenvectorPolynomialAction.opInd _ φ _ (sF (i + 1)) (n + 1)) (EigenvectorPolynomialAction.opInd _ φ _ sE (n + 1)) q
      have hw0 : map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)
          (Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) (pP R e c t (i + 1) (n + 1)) z) = 0 :=
        (natPoly (map (MonoidHom.id Γ) (proj π hπ V (hSt i) (hSt (i + 1)) (hN i)) (n + 1)).hom
          (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) (EigenvectorPolynomialAction.op _ φ _ sE (n + 1)) hnatg _ z).trans
          (pieceKill h2 π R (n + 1) (n + 1) le_rfl y A φ t c _ (e (i + 1)) hπ hφ hy ht hM
            (via_subquotient c V (F i) (F (i + 1)) hcV) _)
      obtain ⟨a, ha⟩ := exact2 hX (n + 1) _ hw0
      have hnati : ∀ q, map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1)
          (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1) q) = EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)
          (map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1) q) := fun q => EigenvectorPolynomialAction.induced_operators_naturality (incl V (hSt i) (hSt (i + 1)) hle) φ (u.restrict (huF i))
        (u.restrict (huF (i + 1))) (fun v => rfl) (n + 1) _ _
        (EigenvectorPolynomialAction.opInd _ φ _ (sF i) (n + 1)) (EigenvectorPolynomialAction.opInd _ φ _ (sF (i + 1)) (n + 1)) q
      have h3 := natPoly (map (MonoidHom.id Γ) (incl V (hSt i) (hSt (i + 1)) hle) (n + 1)).hom
        (EigenvectorPolynomialAction.op _ φ _ (sF i) (n + 1)) (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1)) hnati
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) a
      rw [ih a, map_zero] at h3
      rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 i), map_mul, Module.End.mul_apply]
      exact (congrArg (fun q => Polynomial.aeval (EigenvectorPolynomialAction.op _ φ _ (sF (i + 1)) (n + 1))
        (∏ k ∈ Finset.Icc 1 i, pP R e c t k (n + 1)) q) ha.symm).trans h3.symm
  have hxe : EigenvectorPolynomialAction.op W φ uW huW n x = e 0 • x := hx _ (EigenvectorPolynomialAction.opInd W φ uW huW n)
  obtain ⟨y', hy'⟩ := (h1 T Γ (scT κ (hSt s) hFs) (kernel_shortExact_of_surjective κ (hSt s) hFs hκs) φ (u.restrict (huF s)) u uW
    (fun j => EigenvectorPolynomialAction.op _ φ _ (sF s) j) (fun j => EigenvectorPolynomialAction.op W φ uW huW j)
    (∏ k ∈ Finset.Icc 1 s, pP R e c t k (n + 1)) n (sF s) hu huW (fun v => rfl) hκu
    (fun j => EigenvectorPolynomialAction.opInd _ φ _ (sF s) j) (fun j => EigenvectorPolynomialAction.opInd W φ uW huW j)).2 (claim s) x
  have e3 : Polynomial.aeval (EigenvectorPolynomialAction.op W φ uW huW n) (∏ k ∈ Finset.Icc 1 s, pP R e c t k (n + 1)) x =
      (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
        (fun I : Finset (Fin R) => I.card ≤ n + 1), (e 0 - e i * c (∏ j ∈ I, t j))) • x := by
    rw [EigenvectorPolynomialAction.aevalEig _ _ _ hxe]
    congr 1
    exact eval_prod_prod_X_sub_C _ _ _ _
  exact ⟨y', hy'.trans e3⟩
end AlphaTopFactorLift
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (IsCoc IsCob)
open scoped Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AlphaTopLift
open WeightedDegreeShifting MatrixAnnihilation CoordinateSurjection ColumnFiltration TopDegreeCocycle FactorDivisibility

theorem lift (S Γ Q : Type) [CommRing S] [Group Γ] [Group Q] (π : Γ →* Q) (p k R Ra d dM s : ℕ) (hR : Ra < R)
    (y : Γ → Fin R → ZMod (p ^ k)) (A : Q →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : Γ) (uI : S)
    (V : Γ →* Matrix (Fin d) (Fin d) S) (WM WM' : Q →* Matrix (Fin dM) (Fin dM) S) (κ : Matrix (Fin dM) (Fin d) S)
    (e₀ : Sˣ) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k))
    (hp : p.Prime) (hk : 0 < k) (hπ : Function.Surjective π) (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x (a b : Fin R), (a.val < R - Ra ∨ b.val < R - Ra) → A x a b = if a = b then 1 else 0)
    (hM : HasMonomialCohomologyBasis (ZMod (p ^ k)) π.ker y) (hφ : ∀ γ, π (dd⁻¹ * γ * dd) = π γ)
    (hyφ : ∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a)
    (huI : uI * (1 + (p : S)) = 1) (hκ : ∀ γ, κ * V γ = WM' (π γ) * κ) (σ : Matrix (Fin d) (Fin dM) S)
    (hσ : κ * σ = 1) (hdd : κ * V dd = (e₀ : S) • κ)
    (hFil : IsStableFiltrationModPrimePow π p k V dd Fl (fun a => e₀ * (1 + (p : S)) ^ (s + 1 - a))) (hF0 : Fl 0 = ⊥)
    (hFs : ∀ v, v ∈ Fl s ↔ κ.map (algebraMap S (quotientByPow S p k)) *ᵥ v = 0)
    (hW : ∀ x v, wRep p k dM WM' x v = (A x).det.val • wRep p k dM WM x v) :
    ∃ (Fp : S) (z : groupCohomology (HomRepModPow π p k V WM) Ra),
      (∃ g : S, reductionModPow₂ S p k (g * Fp) = reductionModPow₂ S p k (tLoss uI (s + Ra) ^ (s * 2 ^ R))) ∧
      groupCohomology.map (MonoidHom.id Γ) (leftMulModPowRepHom π p k V WM WM' κ hκ) Ra z = Fp •
        groupCohomology.π _ Ra (cocyclesMk (A := WeightHomRepModPrimePow π p k WM WM') (om0 S π p k R Ra hR.le y A dM)
          (isCoc_om0 determinantCochainIsCocycle_holds₂ π p k R Ra (pow_pos hp.pos k) hR.le y A WM WM' hy hA hW)) := by
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hc := isCoc_om0 determinantCochainIsCocycle_holds₂ π p k R Ra hpk hR.le y A WM WM' hy hA hW
  have hx := TopCocyclePullback.om0_pure determinantCochainIsCocycle_holds₂ π p k R Ra hp hpk hR.le y A WM WM' dd uI (e₀ : S) huI hφ hA hyφ hc
  have he0 : eW (e₀ : S) uI p s Ra 0 = (e₀ : S) * uI ^ Ra := if_pos rfl
  rw [← he0] at hx
  obtain ⟨z, hz⟩ := AlphaTopFactorLift.alphaTopF semilinearLongExactAnnihilation_holds wtKill_holds π R s Ra y A (conjByInvHom dd) (tW p k R Ra)
    (cV S p k) (WeightHomRepModPrimePow π p k WM WM') (HomRepModPow π p k V WM) (leftMulModPowRepHom π p k V WM WM' κ hκ)
    (uV p k V dd) ((e₀ : S) • LinearMap.id) (fun a => columnsInSubmodule p k dM (Fl a)) (eW (e₀ : S) uI p s Ra)
    hπ (fun γ => hφ γ) hy (fun γ i => hyφ γ i) hM (via_cV_of_pow_smul_eq_zero p k hp hk (fun X => matKill p k X))
    (isSemi_conjByInvHom_uV π p k V WM dd hφ) (isSemi_conjByInvHom_smul_id π p k WM WM' dd (e₀ : S) hφ)
    (fun Y => ⟨σ.map (reductionModPow₂ S p k) * Y, kapSurj π p k V WM WM' κ hκ σ hσ Y⟩)
    (leftMulModPowRepHom_uV π p k V WM WM' κ hκ dd (e₀ : S) hdd) (columnsInSubmodule_bot p k dM (Fl 0) hF0)
    (columnsInSubmodule_eq_ker π p k V WM WM' κ hκ (Fl s) hFs) (columnsInSubmodule_mono p k dM Fl hFil.mono)
    (fun i γ X hX => columnsInSubmodule_stable π p k V WM (Fl i) (hFil.stab i) γ X hX)
    (fun i X hX => by
      have he : eW (e₀ : S) uI p s Ra (i + 1) = (e₀ : S) * (1 + (p : S)) ^ (s + 1 - (i + 1)) :=
        if_neg (Nat.succ_ne_zero i)
      rw [he]
      exact uV_sub_smul_mem_columnsInSubmodule p k V dd _ (Fl i) (Fl (i + 1)) (hFil.wt i) X hX)
    (fun i γ hγ X hX => rho_sub_self_mem_columnsInSubmodule π p k V WM (Fl i) (Fl (i + 1)) γ hγ (hFil.triv i γ hγ) X hX)
    _ hx
  exact ⟨_, z, ProductDivisibilityCorrection.fprod_div p k R Ra s hp hpk hR.le e₀ uI huI, hz⟩
end AlphaTopLift

theorem topLift_holds : WeightedDegreeShifting.TopLift := by
  intro S Γ Q _ _ _ π p k R Ra d dM s hR y A dd uI V WM WM' κ e₀ Fl hp hk hπ hy hA hM hφ hyφ huI hκ hσ hdd hFil hF0
    hFs hW
  obtain ⟨σ, hσ⟩ := hσ
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hc := TopDegreeCocycle.isCoc_om0 determinantCochainIsCocycle_holds₂ π p k R Ra hpk hR.le y A WM WM' hy hA hW
  obtain ⟨Fp, z, ⟨g, hg⟩, hz⟩ := AlphaTopLift.lift S Γ Q π p k R Ra d dM s hR y A dd uI V WM WM' κ e₀ Fl hp hk hπ hy
    hA hM hφ hyφ huI hκ σ hσ hdd hFil hF0 hFs hW
  obtain ⟨zc, rfl⟩ := EigenvectorPolynomialAction.piSurj _ Ra z
  obtain ⟨z', hz'γ, hmap⟩ := EigenvectorPolynomialAction.mapInd (CoordinateSurjection.leftMulModPowRepHom π p k V WM WM' κ hκ) Ra zc
  have hmap' : groupCohomology.map (MonoidHom.id Γ) (CoordinateSurjection.leftMulModPowRepHom π p k V WM WM' κ hκ) Ra
      (groupCohomology.π _ Ra zc) = groupCohomology.π _ Ra z' := hmap
  have h0 : groupCohomology.π _ Ra (z' - Fp • cocyclesMk (A := CoordinateSurjection.WeightHomRepModPrimePow π p k WM WM')
      (TopDegreeCocycle.om0 S π p k R Ra hR.le y A dM) hc) = 0 := by
    rw [map_sub, map_smul, ← hmap', hz, sub_self]
  have hcob := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff _ Ra _).1 h0
  have hfun : iCocycles _ Ra (z' - Fp • cocyclesMk (A := CoordinateSurjection.WeightHomRepModPrimePow π p k WM WM')
      (TopDegreeCocycle.om0 S π p k R Ra hR.le y A dM) hc) = fun γ =>
      (CoordinateSurjection.leftMulModPowRepHom π p k V WM WM' κ hκ).hom (iCocycles _ Ra zc γ) - Fp • TopDegreeCocycle.om0 S π p k R Ra hR.le y A dM γ := by
    rw [map_sub, map_smul, iCocycles_mk _ hc]
    funext γ
    rw [Pi.sub_apply, Pi.smul_apply, hz'γ γ]
    rfl
  rw [hfun] at hcob
  obtain ⟨ω₁, hω₁, hκω⟩ := ProductDivisibilityCorrection.corr (CoordinateSurjection.leftMulModPowRepHom π p k V WM WM' κ hκ) Ra _ (ArithmeticGroupCohomology.CocyclesAsFunctions.d_hom_iCocycles_eq_zero _ Ra zc) _ hcob
    (fun Y => σ.map (MatrixAnnihilation.reductionModPow₂ S p k) * Y) (fun Y => CoordinateSurjection.kapSurj π p k V WM WM' κ hκ σ hσ Y)
  refine ⟨g • ω₁, ?_, fun γ => ?_⟩
  · show (inhomogeneousCochains.d _ Ra).hom (g • ω₁) = 0
    rw [map_smul, show (inhomogeneousCochains.d _ Ra).hom ω₁ = 0 from hω₁, smul_zero]
  · have h1 := hκω γ
    rw [CoordinateSurjection.leftMulModPowRepHom_apply] at h1
    rw [Pi.smul_apply, Matrix.mul_smul, h1, smul_smul, TopDegreeCocycle.om0, ← algebraMap_smul (quotientByPow S p k) (g * Fp)]
    rw [show algebraMap S (quotientByPow S p k) (g * Fp) = MatrixAnnihilation.reductionModPow₂ S p k (g * Fp) from rfl, hg, smul_smul]
end WeightedShifting
end
end
section
open CategoryTheory
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace WeightedShiftAlgebraValues
section loss

def nA (p a : ℕ) : ℕ := (1 + p) ^ a - 1

def integerFactorProduct (p n : ℕ) : ℕ := ∏ a ∈ Finset.Icc 1 n, nA p a

theorem one_sub_pow {S : Type} [CommRing S] {uI : S} {p : ℕ} (hu : uI * (1 + (p : S)) = 1) (a : ℕ) :
    1 - uI ^ a = uI ^ a * ((nA p a : ℕ) : S) := by
  have h1 : 1 ≤ (1 + p) ^ a := Nat.one_le_pow _ _ (by omega)
  rw [nA, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_add, Nat.cast_one, mul_sub, ← mul_pow, hu, one_pow, mul_one]

theorem tLoss_eq {S : Type} [CommRing S] {uI : S} {p : ℕ} (hu : uI * (1 + (p : S)) = 1) (n : ℕ) :
    tLoss uI n = (∏ a ∈ Finset.Icc 1 n, uI ^ a) * ((integerFactorProduct p n : ℕ) : S) := by
  rw [tLoss, integerFactorProduct, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => one_sub_pow hu a

theorem wInv {S : Type} [CommRing S] {uI : S} {p : ℕ} (hu : uI * (1 + (p : S)) = 1) (n : ℕ) :
    (∏ a ∈ Finset.Icc 1 n, (1 + (p : S)) ^ a) * (∏ a ∈ Finset.Icc 1 n, uI ^ a) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun a _ => by rw [← mul_pow, mul_comm, hu, one_pow]

theorem integerFactor_pos (p a : ℕ) (hp : 0 < p) (ha : 1 ≤ a) : 0 < nA p a := by
  unfold nA
  have : 1 + p ≤ (1 + p) ^ a := Nat.le_self_pow (by omega) _
  omega

theorem integerFactorProduct_pos (p n : ℕ) (hp : 0 < p) : 0 < integerFactorProduct p n :=
  Finset.prod_pos fun a ha => integerFactor_pos p a hp (Finset.mem_Icc.1 ha).1

theorem fac_dvd {S : Type} [CommRing S] (e₀ : Sˣ) (uI : S) (n a : ℕ) (ha : a ∈ Finset.Icc 1 n) :
    (e₀ : S) * (1 - uI ^ a) ∣ tLoss uI n :=
  Units.mul_left_dvd.2 (Finset.dvd_prod_of_mem (fun b => 1 - uI ^ b) ha)

theorem prod_dvd_pow {S ι : Type} [CommRing S] (X : Finset ι) (f : ι → S) (G : S) (h : ∀ x ∈ X, f x ∣ G) (N : ℕ)
    (hN : X.card ≤ N) : ∏ x ∈ X, f x ∣ G ^ N :=
  calc ∏ x ∈ X, f x ∣ ∏ x ∈ X, G := Finset.prod_dvd_prod_of_dvd _ _ h
    _ = G ^ X.card := Finset.prod_const G
    _ ∣ G ^ N := pow_dvd_pow G hN

theorem kill_cop {V : Type} [AddCommGroup V] {m N : ℕ} (hc : Nat.Coprime m N) (y : V) (h1 : m • y = 0)
    (h2 : N • y = 0) : y = 0 := by
  have h : ((1 : ℕ) : ℤ) = m * Nat.gcdA m N + N * Nat.gcdB m N := by
    rw [← hc.gcd_eq_one]; exact Nat.gcd_eq_gcd_ab m N
  calc y = ((1 : ℕ) : ℤ) • y := by rw [Nat.cast_one, one_smul]
    _ = 0 := by
      rw [h, add_smul, mul_comm (m : ℤ), mul_comm (N : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, h1, h2,
        smul_zero, smul_zero, add_zero]

theorem kill_pow {V : Type} [AddCommGroup V] {p k : ℕ} (hp : p.Prime) (Nt : ℕ) (hN : Nt ≠ 0)
    (hk : ∀ y : V, (p ^ k) • y = 0) (y : V) (h : Nt • y = 0) : (p ^ (Nt.factorization p)) • y = 0 := by
  apply kill_cop (m := ordCompl[p] Nt) (N := p ^ k)
  · exact (Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp hN)).symm
  · rw [smul_smul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]; exact h
  · rw [smul_comm, hk, smul_zero]


end loss
section scalars

section scal
variable {S T V : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup V] [Module S V] [Module T V]
  [IsScalarTower S T V] {p k : ℕ} {uI : S}

theorem nsmul_mod' {n : ℕ} (h : ∀ v : V, n • v = 0) (m : ℕ) (v : V) : (m % n) • v = m • v := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [add_nsmul, mul_nsmul', h, add_zero]

theorem isUnit_one_add_prime (hk : 0 < k) : IsUnit (1 + (p : ZMod (p ^ k))) := by
  have h : IsNilpotent (p : ZMod (p ^ k)) := ⟨k, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  exact h.isUnit_one_add

theorem u_smul (hu : uI * (1 + (p : S)) = 1) (hk : 0 < k) (hp1 : 1 < p ^ k) (hV : ∀ v : V, (p ^ k) • v = 0)
    (m : ℕ) (v : V) : ((((1 + p : ZMod (p ^ k)))⁻¹ ^ m).val) • v = uI ^ m • v := by
  have : NeZero (p ^ k) := ⟨by omega⟩
  set c := (((1 + p : ZMod (p ^ k)))⁻¹ ^ m)
  have hc : (((1 + p) ^ m * c.val : ℕ) : ZMod (p ^ k)) = ((1 : ℕ) : ZMod (p ^ k)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_add, Nat.cast_one, show c = ((1 + p : ZMod (p ^ k)))⁻¹ ^ m from rfl, ← mul_pow,
      ZMod.mul_inv_of_unit _ (isUnit_one_add_prime hk), one_pow]
  have hN : ((1 + p) ^ m * c.val) • v = v := by
    rw [← nsmul_mod' hV, (ZMod.natCast_eq_natCast_iff' _ 1 _).1 hc, nsmul_mod' hV, one_nsmul]
  calc c.val • v = (uI ^ m * (1 + (p : S)) ^ m) • c.val • v := by rw [← mul_pow, hu, one_pow, one_smul]
    _ = uI ^ m • ((((1 + p) ^ m : ℕ) : S) • c.val • v) := by rw [mul_smul]; push_cast; rfl
    _ = uI ^ m • v := by rw [Nat.cast_smul_eq_nsmul, smul_smul, hN]

variable (T) in
def cU (p k : ℕ) (uI : S) (c : ZMod (p ^ k)) : T :=
  if h : ∃ m, c = ((1 + p : ZMod (p ^ k)))⁻¹ ^ m then algebraMap S T (uI ^ Nat.find h) else ((c.val : ℕ) : T)

theorem cU_smul_eq_val_smul (hu : uI * (1 + (p : S)) = 1) (hk : 0 < k) (hp1 : 1 < p ^ k) (hV : ∀ v : V, (p ^ k) • v = 0)
    (c : ZMod (p ^ k)) (v : V) : cU T p k uI c • v = ((c.val : ℕ) : T) • v := by
  unfold cU
  split_ifs with h
  · rw [algebraMap_smul, Nat.cast_smul_eq_nsmul T, ← u_smul hu hk hp1 hV, ← Nat.find_spec h]
  · rfl

theorem via_cU (hu : uI * (1 + (p : S)) = 1) (hk : 0 < k) (hp1 : 1 < p ^ k) (hV : ∀ v : V, (p ^ k) • v = 0)
    (hvia : Via (fun c : ZMod (p ^ k) => ((c.val : ℕ) : T)) V) : Via (cU T p k uI) V := by
  have hs := fun c v => cU_smul_eq_val_smul (T := T) hu hk hp1 hV c v
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩
  · rw [hs]; exact hvia.1 x
  · rw [hs, hs, hs]; exact (hvia.2 a b x).1
  · rw [hs, hs, hs]; exact (hvia.2 a b x).2

theorem exists_cU_inv_pow_eq_algebraMap (N : ℕ) : ∃ m ≤ N, cU T p k uI (((1 + p : ZMod (p ^ k)))⁻¹ ^ N) = algebraMap S T (uI ^ m) := by
  have h : ∃ m, ((1 + p : ZMod (p ^ k)))⁻¹ ^ N = ((1 + p : ZMod (p ^ k)))⁻¹ ^ m := ⟨N, rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h rfl, ?_⟩
  unfold cU
  rw [dif_pos h]

end scal

theorem prod_t {Λ : Type} [CommRing Λ] (R Ra : ℕ) (u : Λ) (I : Finset (Fin R)) :
    ∏ j ∈ I, (if R - Ra ≤ j.val then u else 1) = u ^ (I.filter fun j : Fin R => R - Ra ≤ j.val).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem card_last (R Ra : ℕ) (I : Finset (Fin R)) : (I.filter fun j : Fin R => R - Ra ≤ j.val).card ≤ Ra := by
  calc _ = ((I.filter fun j : Fin R => R - Ra ≤ j.val).map Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.Ico (R - Ra) R).card := Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply] at hx
        obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hj, j.2⟩)
    _ ≤ Ra := by rw [Nat.card_Ico]; omega

section fn
variable {S T 𝒢 Γ : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}

theorem alg_val (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) {N : Type} [AddCommGroup N] [Module S N] (s : S) (f : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) :
    ArithmeticGroupCohomology.Fn.val (algebraMap S T s • f) g = s • f.val g := by
  rw [algebraMap_smul]; rfl

theorem via_cU_coefW (a : (ArithmeticGroupCohomology.Level.triv S K).Act T) (ι : Γ →* 𝒢) {p k d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S)
    (hp : p.Prime) (hk : 0 < k) {uI : S} (hu : uI * (1 + (p : S)) = 1) :
    Via (cU T p k uI) (coefficientModule a (wRep p k d W) ι).V :=
  via_cU (V := ArithmeticGroupCohomology.Fn a (Fin d → quotientByPow S p k)) hu hk (Nat.one_lt_pow hk.ne' hp.one_lt) (BocksteinCupClass.kill a)
    (BocksteinCupClass.via a ι W hp hk)

end fn

end scalars
end WeightedShiftAlgebraValues
end WeightedShifting
end
end
section
open CategoryTheory
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open scoped Classical Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace WeightedShiftAnnihilator
open WeightedShiftAlgebraValues
section maps

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐} {p k d dM : ℕ}

def cj (dd : ΓP) : ΓP →* ΓP where
  toFun γ := dd⁻¹ * γ * dd
  map_one' := by group
  map_mul' a b := by group

def matrixToLinModPow (p k : ℕ) (ι₀ : Matrix (Fin d) (Fin dM) S) : (Fin dM → quotientByPow S p k) →ₗ[S] (Fin d → quotientByPow S p k) :=
  (Matrix.toLin' (ι₀.map (algebraMap S (quotientByPow S p k)))).restrictScalars S

theorem matrixToLinModPow_apply (ι₀ : Matrix (Fin d) (Fin dM) S) (x : Fin dM → quotientByPow S p k) :
    matrixToLinModPow p k ι₀ x = ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ x := rfl

theorem wRep_apply' (W : ΓP →* Matrix (Fin d) (Fin d) S) (γ : ΓP) (x : Fin d → quotientByPow S p k) :
    wRep p k d W γ x = (W γ).map (algebraMap S (quotientByPow S p k)) *ᵥ x := rfl

theorem matrixToLinModPow_equivariant (π : ΓP →* ΓM) (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)
    (ι₀ : Matrix (Fin d) (Fin dM) S) (h : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) (γ : ΓP) (x : Fin dM → quotientByPow S p k) :
    matrixToLinModPow p k ι₀ (((wRep p k dM WM).comp π) γ x) = wRep p k d V γ (matrixToLinModPow p k ι₀ x) := by
  show matrixToLinModPow p k ι₀ (wRep p k dM WM (π γ) x) = _
  rw [matrixToLinModPow_apply, matrixToLinModPow_apply, wRep_apply', wRep_apply', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    ← Matrix.map_mul, h]

def InducedCoefficientMap (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (ι₀ : Matrix (Fin d) (Fin dM) S) (h : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) :
    Rep.res π (coefficientModule aM (wRep p k dM WM) ιM) ⟶ coefficientModule aM (wRep p k d V) (ιM.comp π) :=
  ReductionKernelSection₂.fnHom aM (ιM.comp π) ((wRep p k dM WM).comp π) (wRep p k d V) (matrixToLinModPow p k ι₀) (matrixToLinModPow_equivariant π V WM ι₀ h)

theorem intertwinerMap_val (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (ι₀ : Matrix (Fin d) (Fin dM) S) (h : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ))
    (f : ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) (g : 𝔐) :
    ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) ((InducedCoefficientMap aM ιM π WM V ι₀ h).hom f) g = matrixToLinModPow p k ι₀ (f.val g) := rfl

def uV (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (V : ΓP →* Matrix (Fin d) (Fin d) S) (dd : ΓP) :
    ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k) →ₗ[T] ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k) :=
  ReductionKernelSection₂.fnLin aM (wRep p k d V dd)

theorem transl_in {N : Type} [AddCommGroup N] [Module S N] (P : Submodule S N) (x : MonoidAlgebra S 𝔐) (f : 𝔐 → N)
    (hf : ∀ g, f g ∈ P) (g : 𝔐) : ArithmeticGroupCohomology.transl N x f g ∈ P := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply]; exact P.add_mem hx hy
  | single h c => rw [ArithmeticGroupCohomology.transl_single]; exact P.smul_mem c (hf _)

def FlF (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)) (i : ℕ) :
    Submodule T (ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k)) where
  carrier := {f | ∀ g, f.val g ∈ Fl i}
  add_mem' {f f'} hf hf' g := (Fl i).add_mem (hf g) (hf' g)
  zero_mem' g := (Fl i).zero_mem
  smul_mem' t f hf g := by
    show ArithmeticGroupCohomology.Fn.val (t • f) g ∈ Fl i
    rw [ArithmeticGroupCohomology.Fn.smul_val]; exact transl_in (Fl i) _ _ hf g

theorem mem_FlF (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k)) (i : ℕ)
    (f : ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k)) : f ∈ FlF aM Fl i ↔ ∀ g, f.val g ∈ Fl i := Iff.rfl


end maps
section divisor

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐}

variable (T) in
def fac (p k R Ra : ℕ) (uI : S) (e₀ : Sˣ) (i : ℕ) (I : Finset (Fin R)) : T :=
  algebraMap S T ((e₀ : S) * uI ^ 0) - algebraMap S T ((e₀ : S) * uI ^ i) *
    cU T p k uI (∏ j ∈ I, (if R - Ra ≤ j.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1))

theorem prod_fac_nL_pow {p k R Ra s n : ℕ} (uI : S) (e₀ : Sˣ) (hu : uI * (1 + (p : S)) = 1) :
    ∃ dT : T, dT * (∏ i ∈ Finset.Icc 1 s, ∏ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
      (fun I : Finset (Fin R) => I.card ≤ n), fac T p k R Ra uI e₀ i I) = ((integerFactorProduct p (s + Ra) : ℕ) : T) ^ (s * 2 ^ R) := by
  have hfac : ∀ i ∈ Finset.Icc 1 s, ∀ I ∈ (Finset.univ : Finset (Finset (Fin R))).filter
      (fun I : Finset (Fin R) => I.card ≤ n), fac T p k R Ra uI e₀ i I ∣ algebraMap S T (tLoss uI (s + Ra)) := by
    intro i hi I _
    unfold fac
    rw [prod_t]
    obtain ⟨m, hm, hc⟩ := exists_cU_inv_pow_eq_algebraMap (T := T) (p := p) (k := k) (uI := uI) (I.filter fun j : Fin R => R - Ra ≤ j.val).card
    rw [hc]
    have hmR := card_last R Ra I
    have hmem : i + m ∈ Finset.Icc 1 (s + Ra) := by simp only [Finset.mem_Icc] at hi ⊢; omega
    have he : algebraMap S T ((e₀ : S) * uI ^ 0) - algebraMap S T ((e₀ : S) * uI ^ i) * algebraMap S T (uI ^ m) =
        algebraMap S T ((e₀ : S) * (1 - uI ^ (i + m))) := by
      rw [← map_mul, ← map_sub]; congr 1; ring
    rw [he]
    exact map_dvd (algebraMap S T) (fac_dvd e₀ uI (s + Ra) (i + m) hmem)
  have hcard : ((Finset.univ : Finset (Finset (Fin R))).filter (fun I : Finset (Fin R) => I.card ≤ n)).card ≤ 2 ^ R := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin R))).card := Finset.card_filter_le _ _
      _ = 2 ^ R := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hin := fun i hi => prod_dvd_pow _ _ _ (hfac i hi) _ hcard
  obtain ⟨d0, hd0⟩ := prod_dvd_pow (Finset.Icc 1 s) _ _ hin s (by rw [Nat.card_Icc]; omega)
  refine ⟨algebraMap S T ((∏ a ∈ Finset.Icc 1 (s + Ra), (1 + (p : S)) ^ a) ^ (s * 2 ^ R)) * d0, ?_⟩
  rw [mul_assoc, mul_comm d0, ← hd0, ← pow_mul, mul_comm (2 ^ R) s, ← map_pow (algebraMap S T) (tLoss uI (s + Ra)),
    ← map_mul, tLoss_eq hu, mul_pow, ← mul_assoc, ← mul_pow, wInv hu, one_pow, one_mul, map_pow, map_natCast]


end divisor
section alpha

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐}

theorem killX (hAI : AlphaInj) {p k R Ra s n d dM : ℕ} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (ιM : ΓM →* 𝔐)
    (π : ΓP →* ΓM) (y : ΓP → Fin R → ZMod (p ^ k)) (A : ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (dd : ΓP)
    (uI : S) (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)
    (ι₀ : Matrix (Fin d) (Fin dM) S) (e₀ : Sˣ) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k))
    (hp : p.Prime) (hk : 0 < k) (hu : uI * (1 + (p : S)) = 1) (hπ : Function.Surjective π)
    (hcrs : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) (descentField1 : ∀ γ, π (dd⁻¹ * γ * dd) = π γ)
    (hscl : ∀ γ a, y (dd⁻¹ * γ * dd) a = (if R - Ra ≤ a.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * y γ a)
    (hMB : HasMonomialCohomologyBasis (ZMod (p ^ k)) π.ker y) (hι : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ))
    (hσ : ∃ σ : Matrix (Fin dM) (Fin d) S, σ * ι₀ = 1) (hdd : V dd * ι₀ = (e₀ : S) • ι₀)
    (hFil : IsStableFiltrationModPrimePow π p k V dd Fl (fun a => e₀ * uI ^ a))
    (hF0 : ∀ v, v ∈ Fl 0 ↔ ∃ v', v = ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ v') (hFs : Fl s = ⊤)
    (X : groupCohomology (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) n)
    (hX : Pure (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) (cj dd) (algebraMap S T e₀ • LinearMap.id) n
      (algebraMap S T e₀) X)
    (h0 : groupCohomology.map (MonoidHom.id ΓP) (InducedCoefficientMap aM ιM π WM V ι₀ hι) n X = 0) :
    (((integerFactorProduct p (s + Ra) : ℕ) : T) ^ (s * 2 ^ R)) • X = 0 := by
  obtain ⟨σ, hσ1⟩ := hσ
  have hsig : ∀ v : Fin dM → quotientByPow S p k,
      σ.map (algebraMap S (quotientByPow S p k)) *ᵥ (ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hσ1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  obtain ⟨dT, hdT⟩ := prod_fac_nL_pow (T := T) (p := p) (k := k) (R := R) (Ra := Ra) (s := s) (n := n) uI e₀ hu
  refine hAI T (ZMod (p ^ k)) ΓP ΓM π R s n (integerFactorProduct p (s + Ra)) (s * 2 ^ R) y A (cj dd)
    (fun j => if R - Ra ≤ j.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) (cU T p k uI)
    (coefficientModule aM (wRep p k dM WM) ιM) (coefficientModule aM (wRep p k d V) (ιM.comp π)) (InducedCoefficientMap aM ιM π WM V ι₀ hι) (uV aM V dd)
    (FlF aM Fl) (fun i => algebraMap S T ((e₀ : S) * uI ^ i)) dT hπ (fun γ => descentField1 γ) hcrs (fun γ i => hscl γ i) hMB
    (via_cU_coefW aM ιM WM hp hk hu) (via_cU_coefW aM (ιM.comp π) V hp hk hu) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdT X ?_ h0
  · intro γ f
    refine ArithmeticGroupCohomology.Fn.ext (a := aM) (N := Fin d → quotientByPow S p k) fun g => ?_
    show wRep p k d V dd (wRep p k d V (dd⁻¹ * γ * dd) (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f ((ιM (π (dd⁻¹ * γ * dd)))⁻¹ * g))) =
      wRep p k d V γ (wRep p k d V dd (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f ((ιM (π γ))⁻¹ * g)))
    rw [descentField1 γ, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      show dd * (dd⁻¹ * γ * dd) = γ * dd by group]
  · intro f f' hff
    refine ArithmeticGroupCohomology.Fn.ext (a := aM) (N := Fin dM → quotientByPow S p k) fun g => ?_
    have h1 : ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin dM → quotientByPow S p k) f g =
        ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin dM → quotientByPow S p k) f' g :=
      congrArg (fun F => ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) F g) hff
    rw [← hsig (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin dM → quotientByPow S p k) f g), h1, hsig]
  · ext f
    rw [LinearMap.mem_range, mem_FlF]
    constructor
    · intro hf
      refine ⟨(ReductionKernelSection₂.fnC aM (fun v => σ.map (algebraMap S (quotientByPow S p k)) *ᵥ v) f :
        ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)), ?_⟩
      refine ArithmeticGroupCohomology.Fn.ext (a := aM) (N := Fin d → quotientByPow S p k) fun g => ?_
      show matrixToLinModPow p k ι₀ (σ.map (algebraMap S (quotientByPow S p k)) *ᵥ ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f g) = ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f g
      obtain ⟨v', hv'⟩ := (hF0 _).1 (hf g)
      rw [hv', matrixToLinModPow_apply, hsig]
    · rintro ⟨f', rfl⟩ g
      exact (hF0 _).2 ⟨ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin dM → quotientByPow S p k) f' g, rfl⟩
  · refine (Submodule.eq_top_iff'.2 fun f g => ?_)
    rw [hFs]; exact Submodule.mem_top
  · exact fun a b hab f hf g => hFil.mono hab (hf g)
  · exact fun i γ f hf g => hFil.stab i γ _ (hf _)
  · intro i f hf g
    show wRep p k d V dd (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f g) -
      ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) (algebraMap S T ((e₀ : S) * uI ^ (i + 1)) • (f : ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k))) g ∈ Fl i
    rw [alg_val aM]
    exact hFil.wt i _ (hf g)
  · intro i γ hγ f hf g
    show wRep p k d V γ (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f ((ιM (π γ))⁻¹ * g)) - ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) f g ∈ Fl i
    rw [MonoidHom.mem_ker.1 hγ, map_one, inv_one, one_mul]
    exact hFil.triv i γ (MonoidHom.mem_ker.1 hγ) _ (hf g)
  · intro f
    refine ArithmeticGroupCohomology.Fn.ext (a := aM) (N := Fin d → quotientByPow S p k) fun g => ?_
    show wRep p k d V dd (matrixToLinModPow p k ι₀ (ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin dM → quotientByPow S p k) f g)) = ArithmeticGroupCohomology.Fn.val (a := aM) (N := Fin d → quotientByPow S p k) (algebraMap S T ((e₀ : S) * uI ^ 0) •
      ((InducedCoefficientMap aM ιM π WM V ι₀ hι).hom f : ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k))) g
    rw [alg_val aM, pow_zero, mul_one, intertwinerMap_val, wRep_apply', matrixToLinModPow_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, hdd]
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply,
      Algebra.smul_def, Finset.mul_sum, mul_assoc]
  · simpa only [pow_zero, mul_one] using hX


end alpha
end WeightedShiftAnnihilator
end WeightedShifting
end
end
section
open CategoryTheory
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open scoped Classical Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupProductCoordinates
open WeightedShiftAnnihilator
section Lemmas₂

section fil
variable {S : Type} [CommRing S] {N : Type} [AddCommGroup N] [Module S N]

def shF (Fl : ℕ → Submodule S N) : ℕ → Submodule S N
  | 0 => ⊥
  | n + 1 => Fl n

theorem shF_mono (Fl : ℕ → Submodule S N) (h : Monotone Fl) : Monotone (shF Fl) :=
  monotone_nat_of_le_succ fun n => by
    cases n with
    | zero => exact bot_le
    | succ n => exact h (Nat.le_succ n)

theorem shF_stable {Γ : Type} [Group Γ] (ρ : Representation S Γ N) (Fl : ℕ → Submodule S N)
    (h : ∀ a γ, ∀ v ∈ Fl a, ρ γ v ∈ Fl a) : ∀ i γ, ∀ v ∈ shF Fl i, ρ γ v ∈ shF Fl i := by
  intro i γ v hv
  cases i with
  | zero =>
    rw [show shF Fl 0 = ⊥ from rfl, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  | succ i => exact h i γ v hv
end fil

theorem shF_ker_trivial_on_graded {S ΓP ΓM : Type} [CommRing S] [Group ΓP] [Group ΓM] {p k d dM : ℕ} (π : ΓP →* ΓM)
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (ι₀ : Matrix (Fin d) (Fin dM) S)
    (hι : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) (Fl : ℕ → Submodule S (Fin d → quotientByPow S p k))
    (hF0 : ∀ v, v ∈ Fl 0 ↔ ∃ v', v = ι₀.map (algebraMap S (quotientByPow S p k)) *ᵥ v')
    (h : ∀ a γ, π γ = 1 → ∀ v ∈ Fl (a + 1), wRep p k d V γ v - v ∈ Fl a) :
    ∀ i γ, π γ = 1 → ∀ v ∈ shF Fl (i + 1), wRep p k d V γ v - v ∈ shF Fl i := by
  intro i γ hγ v hv
  cases i with
  | zero =>
    obtain ⟨v', rfl⟩ := (hF0 v).1 hv
    rw [show shF Fl 0 = ⊥ from rfl, Submodule.mem_bot, ← matrixToLinModPow_apply, ← matrixToLinModPow_equivariant π V WM ι₀ hι γ v']
    show matrixToLinModPow p k ι₀ (wRep p k dM WM (π γ) v') - matrixToLinModPow p k ι₀ v' = 0
    rw [hγ, map_one, Module.End.one_apply, sub_self]
  | succ i => exact h i γ hγ v hv

theorem headProd_map {Γ Γ' : Type} [Group Γ] [Group Γ'] (φ : Γ →* Γ') {n : ℕ} (γ : Fin n → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd (fun i => φ (γ i)) j = φ (ArithmeticGroupCohomology.headProd γ j) := by
  simp only [ArithmeticGroupCohomology.headProd]
  rw [show List.ofFn (fun i => φ (γ i)) = (List.ofFn γ).map φ by rw [List.map_ofFn]; rfl, ← List.map_take,
    map_list_prod]

theorem pureCup {T Γ Q Λ : Type} [CommRing T] [Group Γ] [Group Q] [CommRing Λ] (π : Γ →* Q) (M : Rep.{0} T Q)
    (φ : Γ →* Γ) (hφ : ∀ γ, π (φ γ) = π γ) (c : Λ → T) {b q : ℕ} (ω : (Fin b → Γ) → Λ)
    (hω : ∀ γ, ω (fun j => φ (γ j)) = ω γ) (e : T) (z : groupCohomology.cocycles M q)
    (zF : groupCohomology.cocycles (Rep.res π M) (b + q))
    (hzF : ∀ γ, (groupCohomology.iCocycles (Rep.res π M) (b + q) zF : (Fin (b + q) → Γ) → M.V) γ =
      scalarMulAddHom c M.V (ω fun j => γ (Fin.castAdd q j)) (M.ρ (π (ArithmeticGroupCohomology.headProd γ b))
        ((groupCohomology.iCocycles M q z : (Fin q → Q) → M.V) fun i => π (γ (Fin.natAdd b i))))) :
    Pure (Rep.res π M) φ (e • LinearMap.id) (b + q) e (groupCohomology.π _ _ zF) := by
  intro β hβ
  obtain ⟨z', hz', hb⟩ := hβ zF
  rw [hb, ← map_smul]
  congr 1
  apply EigenvectorPolynomialAction.iInj
  funext γ
  rw [hz', map_smul]
  show e • (groupCohomology.iCocycles (Rep.res π M) (b + q) zF : (Fin (b + q) → Γ) → M.V) (fun i => φ (γ i)) =
    e • (groupCohomology.iCocycles (Rep.res π M) (b + q) zF : (Fin (b + q) → Γ) → M.V) γ
  rw [hzF, hzF, headProd_map, hφ]
  simp only [hω, hφ]

theorem cohKill {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) (N : ℕ) (h : ∀ v : M.V, N • v = 0) (n : ℕ)
    (y : groupCohomology M n) : N • y = 0 := by
  obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj M n y
  have hz : N • z = 0 := EigenvectorPolynomialAction.iInj M n (by
    rw [map_nsmul, map_zero]
    funext γ
    show N • _ = (0 : M.V)
    exact h _)
  rw [← map_nsmul, hz, map_zero]

theorem coordHom {Γ Q Λ : Type} [Group Γ] [Group Q] [CommRing Λ] {R b : ℕ} (π : Γ →* Q) (y : Γ → Fin R → Λ)
    (A : Q →* Matrix (Fin R) (Fin R) Λ) (e : Fin b → Fin R) (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x c j, A x (e c) j = if e c = j then 1 else 0) (g h : Γ) :
    (fun γ c => y γ (e c)) (g * h) = (fun γ c => y γ (e c)) g + (fun γ c => y γ (e c)) h := by
  funext c
  simp only [hy, Pi.add_apply, Matrix.mulVec, dotProduct, hA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]


end Lemmas₂
section cochains
open groupCohomology MonomialCocycleBilinear

variable {S T ΓP ΓM 𝔓 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔓] [Group 𝔐]
  {KM : Subgroup 𝔐} {KP : Subgroup 𝔓}

theorem cupEq {p k d dM R b' q : ℕ} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (a' : (ArithmeticGroupCohomology.Level.triv S KP).Act T)
    (ιM : ΓM →* 𝔐) (ιP : ΓP →* 𝔓) (π : ΓP →* ΓM) (y : ΓP → Fin R → ZMod (p ^ k)) (eF : Fin (b' + 1) → Fin R)
    (eP : Fin b' → Fin R) (h0 : 0 < R) (heF0 : eF 0 = ⟨0, h0⟩) (heFs : ∀ j, eF j.succ = eP j)
    (lam : ΓP →* Multiplicative (ZMod (p ^ k))) (hlam : ∀ γ, Multiplicative.toAdd (lam γ) = y γ ⟨0, h0⟩)
    (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S) (ι₀ : Matrix (Fin d) (Fin dM) S)
    (hι : ∀ γ, V γ * ι₀ = ι₀ * WM (π γ)) (hp : p.Prime) (hk : 0 < k)
    (u : coefficientModule aM (wRep p k d V) (ιM.comp π) ⟶ coefficientModule a' (wRep p k d V) ιP)
    (eN : groupCohomology (coefficientModule aM (wRep p k d V) (ιM.comp π)) (b' + q) ≃ₗ[T]
      groupCohomology (coefficientModule a' (wRep p k d V) ιP) (b' + q))
    (heN : ArithmeticGroupCohomology.Induces (MonoidHom.id ΓP) (coefficientModule aM (wRep p k d V) (ιM.comp π)) (coefficientModule a' (wRep p k d V) ιP)
      u.hom.toLinearMap.toAddMonoidHom (b' + q) eN.toLinearMap.toAddMonoidHom)
    (eN' : groupCohomology (coefficientModule aM (wRep p k d V) (ιM.comp π)) (b' + 1 + q) ≃ₗ[T]
      groupCohomology (coefficientModule a' (wRep p k d V) ιP) (b' + 1 + q))
    (heN' : ArithmeticGroupCohomology.Induces (MonoidHom.id ΓP) (coefficientModule aM (wRep p k d V) (ιM.comp π)) (coefficientModule a' (wRep p k d V) ιP)
      u.hom.toLinearMap.toAddMonoidHom (b' + 1 + q) eN'.toLinearMap.toAddMonoidHom)
    (α1 : groupCohomology (coefficientModule aM (wRep p k dM WM) ιM) q →ₗ[T]
      groupCohomology (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) (b' + q))
    (hα1 : IsCupProductAlong π (coefficientModule aM (wRep p k dM WM) ιM) (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) b' q
      (fun γ => scalarMulAddHom (zmodValCast T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM).V (mono y eP γ)) α1.toAddMonoidHom)
    (αF : groupCohomology (coefficientModule aM (wRep p k dM WM) ιM) q →ₗ[T]
      groupCohomology (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) (b' + 1 + q))
    (hαF : IsCupProductAlong π (coefficientModule aM (wRep p k dM WM) ιM) (Rep.res π (coefficientModule aM (wRep p k dM WM) ιM)) (b' + 1) q
      (fun γ => scalarMulAddHom (zmodValCast T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM).V (mono y eF γ)) αF.toAddMonoidHom)
    (lc : groupCohomology (coefficientModule a' (wRep p k d V) ιP) (b' + q) →+
      groupCohomology (coefficientModule a' (wRep p k d V) ιP) (1 + (b' + q)))
    (hlc : IsCupProductAlong (MonoidHom.id ΓP) (coefficientModule a' (wRep p k d V) ιP) (coefficientModule a' (wRep p k d V) ιP) 1 (b' + q)
      (lamCupV _ p k lam) lc)
    (x0 : groupCohomology (coefficientModule aM (wRep p k dM WM) ιM) q)
    (h : lc (eN (groupCohomology.map (MonoidHom.id ΓP) (InducedCoefficientMap aM ιM π WM V ι₀ hι) (b' + q) (α1 x0))) = 0) :
    groupCohomology.map (MonoidHom.id ΓP) (InducedCoefficientMap aM ιM π WM V ι₀ hι) (b' + 1 + q) (αF x0) = 0 := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have : NeZero (p ^ k) := ⟨by omega⟩
  have vT : Via (zmodValCast T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM).V := via h1 (BocksteinCupClass.kill aM)
  obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj _ q x0
  obtain ⟨z1, hz1, hα1z⟩ := hα1 z
  obtain ⟨z2, hz2, hJz1⟩ := EigenvectorPolynomialAction.mapInd (InducedCoefficientMap aM ιM π WM V ι₀ hι) (b' + q) z1
  obtain ⟨z3, hz3, heNz2⟩ := heN z2
  obtain ⟨z4, hz4, hlcz3⟩ := hlc z3
  obtain ⟨zF, hzF, hαFz⟩ := hαF z
  obtain ⟨z2', hz2', hJzF⟩ := EigenvectorPolynomialAction.mapInd (InducedCoefficientMap aM ιM π WM V ι₀ hι) (b' + 1 + q) zF
  obtain ⟨z6, hz6, heNz2'⟩ := heN' z2'
  apply eN'.injective
  rw [map_zero]
  have e1 : αF (groupCohomology.π _ q z) = groupCohomology.π _ _ zF := hαFz
  have e2 : α1 (groupCohomology.π _ q z) = groupCohomology.π _ _ z1 := hα1z
  rw [e1]
  erw [hJzF, heNz2']
  have h5 : (1 : T) • groupCohomology.π _ _ z4 = 0 := by
    rw [one_smul, ← hlcz3]
    rw [e2] at h
    erw [hJz1, heNz2] at h
    exact h
  have h6 := shift (coefficientModule a' (wRep p k d V) ιP) (show 1 + (b' + q) = b' + 1 + q by omega) 1 z4 z6 (fun γ => ?_) h5
  · rwa [one_smul] at h6
  refine Eq.trans (hz6 γ) (Eq.trans ?_ (hz4 _).symm)
  erw [hz2', hzF, hz3, hz2, hz1]
  have hu2 : ∀ (g : ΓP) w, AutomorphicCohomology.coefficientRepresentation a' (wRep p k d V) ιP g (u.hom.toLinearMap w) =
      u.hom.toLinearMap (AutomorphicCohomology.coefficientRepresentation aM (wRep p k d V) (ιM.comp π) g w) := fun g w => (Rep.hom_comm_apply u g w).symm
  have hJ2 : ∀ (g : ΓP) w, AutomorphicCohomology.coefficientRepresentation aM (wRep p k d V) (ιM.comp π) g ((InducedCoefficientMap aM ιM π WM V ι₀ hι).hom.toLinearMap w) =
      (InducedCoefficientMap aM ιM π WM V ι₀ hι).hom.toLinearMap (AutomorphicCohomology.coefficientRepresentation aM (wRep p k dM WM) ιM (π g) w) :=
    fun g w => (Rep.hom_comm_apply (InducedCoefficientMap aM ιM π WM V ι₀ hι) g w).symm
  simp only [MonoidHom.id_apply, LinearMap.toAddMonoidHom_coe, scalarMulAddHom, DistribSMul.toAddMonoidHom_apply, lamCupV,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply]
  have hh : b' + 1 + q = b' + q + 1 := by omega
  have hh' : 1 + (b' + q) = b' + q + 1 := by omega
  rw [hu2, hJ2, ← map_nsmul, ← map_nsmul, headProd_split hh γ b', headProd_split hh' _ 0, headProd_zero, mul_one,
    mono_succ y eF, heF0, show (fun j => eF j.succ) = eP from funext heFs, (vT.2 _ _ _).2, map_mul, map_mul,
    Module.End.mul_apply, map_smul, hlam, ← Nat.cast_smul_eq_nsmul T]
  simp only [map_smul]
  have hC : 1 + (b' + q) = b' + 1 + q := by omega
  have a1 : γ (Fin.cast hC (Fin.castAdd (b' + q) 0)) = γ (Fin.castAdd q 0) := congrArg γ (Fin.ext (by simp))
  have a2 : γ (Fin.cast hC (Fin.cast hh'.symm 0)) = γ (Fin.cast hh.symm 0) := congrArg γ (Fin.ext (by simp))
  have a3 : (fun j : Fin b' => γ (Fin.cast hC (Fin.natAdd 1 (Fin.castAdd q j)))) = fun j => γ (Fin.castAdd q j.succ) :=
    funext fun j => congrArg γ (Fin.ext (by simp; omega))
  have a4 : (fun i : Fin (b' + q) => γ (Fin.cast hC (Fin.natAdd 1 i))) = fun i => γ (Fin.cast hh.symm i.succ) :=
    funext fun i => congrArg γ (Fin.ext (by simp; omega))
  have a5 : (fun i : Fin q => π (γ (Fin.cast hC (Fin.natAdd 1 (Fin.natAdd b' i))))) =
      fun i => π (γ (Fin.natAdd (b' + 1) i)) :=
    funext fun i => congrArg (fun t => π (γ t)) (Fin.ext (by simp; omega))
  rw [a1, a2, a3, a4, a5]
  rfl


end cochains
end CupProductCoordinates
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open AutomorphicCohomology (coefficientModule coefficientCohomology)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

open MonomialCocycleBilinear WeightedShiftAlgebraValues WeightedShiftAnnihilator CupProductCoordinates in
theorem interiorDegreeShiftSubmodule_of (hW : InteriorDegreeShiftWeighted) (hAI : AlphaInj) (hCL : CupInjL) (hCV : WeightedShifting.UnipotentCoefficientComparison) (hRes : ResSec) (hAlt : AltCoh)
    (hN1 : IntegralDuality.InteriorMapNaturality) (hN3 : IntegralDuality.InteriorCupNaturality) : InteriorDegreeShiftSubmodule := by
  intro S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM _ _ _ _ _ _ _ _ _ _ _ _ i π ιu ιP ιM j pr K au o aM p k R Ra D d y A lam dd uI
    Wu ρA 𝒜P 𝒜M m gS gL Q hWD hVA hmφ hS hL dM s WM ι₀ e₀ Fl hι hσ hdd hFil hF0 hFs q hq1 hq2 x hx
  subst hmφ
  obtain ⟨b', rfl⟩ : ∃ b', D = b' + q + 1 := ⟨D - q - 1, by omega⟩
  have hp := hWD.prime
  have hk := hWD.pos
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have : NeZero (p ^ k) := ⟨by omega⟩
  have hpk : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hRa := hWD.lt
  have hR0 : 0 < R := by omega
  have hHasMonomialCohomologyBasis : HasMonomialCohomologyBasis (ZMod (p ^ k)) m.φ.ker y := hAlt ΓP (ZMod (p ^ k)) p k R m.φ.ker y hp hpk hWD.par.hasLatticeOfIndexPrimeTo₂
  obtain ⟨a', ha'o, -⟩ := hRes S T ΓP 𝔊 𝔓 K au j ιP o hWD.inj.2 hWD.opU
  have viaS : Via (zmodValCast S (p ^ k)) (Fin d → quotientByPow S p k) := via h1 (fun v => funext fun r => kill_quot S p k (v r))
  obtain ⟨u, -, hu⟩ := hCV S T (ZMod (p ^ k)) ΓP ΓM 𝔓 𝔐 (Fin d → quotientByPow S p k) ιP ιM m.φ pr (K.comap j) p k R (s + 1) y
    (zmodValCast S (p ^ k)) a' aM (wRep p k d (Wu.comp i)) (shF Fl) hp hpk viaS hWD.par (fun t => by rw [ha'o]; exact hWD.opM t)
    rfl hFs (shF_mono Fl hFil.mono) (shF_stable _ Fl hFil.stab) (shF_ker_trivial_on_graded m.φ (Wu.comp i) WM ι₀ hι Fl hF0 hFil.triv)
  have vT : Via (zmodValCast T (p ^ k)) (coefficientModule aM (wRep p k dM WM) ιM).V := via h1 (BocksteinCupClass.kill aM)
  let eF : Fin (b' + 1) → Fin R := fun c => ⟨c, by omega⟩
  let eP : Fin b' → Fin R := fun c => ⟨c + 1, by omega⟩
  have hblk : ∀ (n : ℕ) (e : Fin n → Fin R), (∀ c, (e c).val < R - Ra) → ∀ x a b,
      (a ∈ Set.range e ∨ b ∈ Set.range e) → A x a b = if a = b then 1 else 0 := by
    intro n e he x a b hab
    apply hWD.blk
    rcases hab with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl (he c)
    · exact Or.inr (he c)
  obtain ⟨αF, hαFi, hαFC⟩ := hCL T (ZMod (p ^ k)) ΓP ΓM m.φ R (b' + 1) q y A eF (zmodValCast T (p ^ k))
    (coefficientModule aM (wRep p k dM WM) ιM) hWD.par.surj.1 (fun c c' h => h) hWD.crossedHomMul
    (hblk _ eF fun c => by have := c.isLt; show c.val < R - Ra; omega) hHasMonomialCohomologyBasis vT
  obtain ⟨α1, -, hα1C⟩ := hCL T (ZMod (p ^ k)) ΓP ΓM m.φ R b' q y A eP (zmodValCast T (p ^ k))
    (coefficientModule aM (wRep p k dM WM) ιM) hWD.par.surj.1
    (fun c c' h => by simp only [eP, Fin.mk_lt_mk]; exact Nat.add_lt_add_right h 1) hWD.crossedHomMul
    (hblk _ eP fun c => by have := c.isLt; show c.val + 1 < R - Ra; omega) hHasMonomialCohomologyBasis vT
  obtain ⟨eN, heN⟩ := hu (b' + q)
  obtain ⟨eN', heN'⟩ := hu (b' + 1 + q)
  obtain ⟨lc, hlc⟩ := BocksteinCupClass.alpha_ex a' ιP hp hk (Wu.comp i) (lam.comp i) (b' + q)
  let J := InducedCoefficientMap (p := p) (k := k) aM ιM m.φ WM (Wu.comp i) ι₀ hι
  let α : coefficientCohomology aM (wRep p k dM WM) ιM q →ₗ[T] coefficientCohomology a' (wRep p k d (Wu.comp i)) ιP (b' + q) :=
    eN.toLinearMap ∘ₗ (groupCohomology.map (MonoidHom.id ΓP) J (b' + q)).hom ∘ₗ α1
  obtain ⟨Nt, hNt⟩ : ∃ Nt, Nt = R.factorial ^ (2 * (b' + q + 1) + 1) * integerFactorProduct p (s + Ra) ^ (s * 2 ^ R) := ⟨_, rfl⟩
  have hNt0 : Nt ≠ 0 := by
    rw [hNt]; exact (Nat.mul_pos (pow_pos (Nat.factorial_pos R) _) (pow_pos (integerFactorProduct_pos p _ hp.pos) _)).ne'
  have hω : ∀ γ : Fin (b' + 1) → ΓP, mono y eF (fun c => cj dd (γ c)) = mono y eF γ := by
    intro γ
    unfold mono
    refine Finset.prod_congr rfl fun c _ => ?_
    show y (dd⁻¹ * γ c * dd) (eF c) = _
    rw [hWD.scale₃, if_neg (by have := c.isLt; show ¬ (R - Ra ≤ c.val); omega), one_mul]
  have hinj : ∀ x0, lc (α x0) = 0 → ((p : T) ^ (Nt.factorization p)) • x0 = 0 := by
    intro x0 hx0
    have hJ0 := cupEq aM a' ιM ιP m.φ y eF eP hR0 (Fin.ext (by simp [eF])) (fun c => rfl) (lam.comp i)
      (fun γ => hWD.lam0 γ) (Wu.comp i) WM ι₀ hι hp hk u eN heN eN' heN' α1 hα1C αF hαFC lc hlc x0 hx0
    obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj _ q x0
    obtain ⟨zF, hzF, hαFz⟩ := hαFC z
    have eF1 : αF (groupCohomology.π _ q z) = groupCohomology.π _ _ zF := hαFz
    rw [eF1] at hJ0
    have hP := pureCup m.φ (coefficientModule aM (wRep p k dM WM) ιM) (cj dd) (fun γ => hWD.cen γ) (zmodValCast T (p ^ k)) (mono y eF)
      hω (algebraMap S T e₀) z zF hzF
    have hK := killX hAI aM ιM m.φ y A dd uI (Wu.comp i) WM ι₀ e₀ Fl hp hk hWD.unit hWD.par.surj.1 hWD.crossedHomMul hWD.cen
      hWD.scale₃ hHasMonomialCohomologyBasis hι hσ hdd hFil hF0 hFs _ hP hJ0
    have hK2 : αF ((((integerFactorProduct p (s + Ra) : ℕ) : T) ^ (s * 2 ^ R)) • groupCohomology.π _ q z) = 0 := by
      rw [map_smul, eF1, hK]
    have hK3 := hαFi _ hK2
    rw [show 2 * (b' + 1 + q) + 1 = 2 * (b' + q + 1) + 1 by ring, smul_smul] at hK3
    have hK4 : Nt • groupCohomology.π _ q z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul T, hNt]
      push_cast at hK3 ⊢
      exact hK3
    have hK5 := kill_pow hp Nt hNt0 (cohKill _ (p ^ k) (fun v => BocksteinCupClass.kill aM v) q) _ hK4
    rw [← Nat.cast_smul_eq_nsmul T] at hK5
    push_cast at hK5
    exact hK5
  have hαI : ∀ x1 ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q,
      α x1 ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule a' (wRep p k d (Wu.comp i)) ιP) (b' + q) := by
    intro x1 hx1
    obtain ⟨z, rfl⟩ := EigenvectorPolynomialAction.piSurj _ q x1
    obtain ⟨z1, hz1, he1⟩ := hα1C z
    have hA' : ∀ x c j', A x (eP c) j' = if eP c = j' then 1 else 0 := fun x c j' =>
      hWD.blk x _ _ (Or.inl (by have := c.isLt; show c.val + 1 < R - Ra; omega))
    have hI1 : groupCohomology.π _ _ z1 ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res m.φ (coefficientModule aM (wRep p k dM WM) ιM)) (b' + q) :=
      hN3 ΓM ΓP YM YP T T (ZMod (p ^ k)) 𝒜M 𝒜P (coefficientModule aM (wRep p k dM WM) ιM)
        (Rep.res m.φ (coefficientModule aM (wRep p k dM WM) ιM)) (Rep.trivial (ZMod (p ^ k)) ΓP (ZMod (p ^ k))) m (bil vT) b' q
        (mono y eP) z z1 (fun γ w v => by
          show zmodValCast T (p ^ k) w • (coefficientModule aM (wRep p k dM WM) ιM).ρ (m.φ γ) v =
            (coefficientModule aM (wRep p k dM WM) ιM).ρ (m.φ γ) (zmodValCast T (p ^ k) w • v)
          rw [map_smul])
        (isCoc_trivial_mono (fun γ c => y γ (eP c)) (coordHom m.φ y A eP hWD.crossedHomMul hA') id) hz1 hx1
    have hI2 := hN1 ΓP ΓP YP YP T T 𝒜P 𝒜P (Rep.res m.φ (coefficientModule aM (wRep p k dM WM) ιM)) _
      (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
      J.hom.toLinearMap.toAddMonoidHom (b' + q) _ (fun γ v => Rep.hom_comm_apply J γ v) (EigenvectorPolynomialAction.mapInd J (b' + q)) _ hI1
    have hI3 := hN1 ΓP ΓP YP YP T T 𝒜P 𝒜P _ _
      (IntegralDuality.Mor.ofLe (𝒜 := 𝒜P) (ℬ := IntegralDuality.InvariantDownwardFamily.emp) (𝒜' := 𝒜P) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ h => h) fun _ _ h => h)
      u.hom.toLinearMap.toAddMonoidHom (b' + q) eN.toLinearMap.toAddMonoidHom (fun γ v => Rep.hom_comm_apply u γ v)
      heN _ hI2
    have e1 : α1 (groupCohomology.π _ q z) = groupCohomology.π _ _ z1 := he1
    show eN ((groupCohomology.map (MonoidHom.id ΓP) J (b' + q)).hom (α1 (groupCohomology.π _ q z))) ∈ _
    rw [e1]
    exact hI3
  have hmain := hW S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM i ιu ιP ιM j K ((K.comap j).map pr) au o a' aM p k d dM (b' + q + 1) q
    (Nt.factorization p) Wu WM lam ρA 𝒜P 𝒜M gS gL Q α lc hp hk hWD.ne (by omega) hWD.inj.1 hWD.inj.2 hWD.cmp hWD.opU
    (fun t => by rw [ha'o, sub_self]; exact Submodule.zero_mem _) hVA hlc hinj hαI
    (fun 𝒜 z hz h => by subst h; exact hS z hz) hL x hx
  obtain ⟨mm, hmm⟩ : ∃ mm, p ^ (Nt.factorization p) * mm = Nt := ⟨_, Nat.ordProj_mul_ordCompl_eq_self Nt p⟩
  have hN : ((p ^ (Nt.factorization p) * mm : ℕ) : T) =
      ((R.factorial ^ (2 * (b' + q + 1) + 1) * integerFactorProduct p (s + Ra) ^ (s * 2 ^ R) : ℕ) : T) := by rw [hmm, hNt]
  push_cast at hN
  have hsc : algebraMap S T (2 * (R.factorial : S) ^ (2 * (b' + q + 1) + 1) * tLoss uI (s + Ra) ^ (s * 2 ^ R)) *
      (gS * gL * Q) = (algebraMap S T (∏ a ∈ Finset.Icc 1 (s + Ra), uI ^ a) ^ (s * 2 ^ R) * (mm : T)) *
      ((2 : T) * gS * gL * Q * (p : T) ^ (Nt.factorization p)) := by
    rw [tLoss_eq hWD.unit]
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    linear_combination (-(2 * (gS * gL * Q) * algebraMap S T (∏ a ∈ Finset.Icc 1 (s + Ra), uI ^ a) ^ (s * 2 ^ R))) * hN
  rw [hsc, mul_smul, hmain, smul_zero]

end WeightedShifting

end
end
section
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open ArithmeticGroupCohomology.LerayHirschCup (dG)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BilinearCupProduct₂
open WeightedDegreeShifting BilinearCupProduct CoordinateCupCocycleModPow

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (p k : ℕ) {d dM : ℕ}
  (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)

def cupInflation {n q : ℕ} (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) : (Fin (n + q) → ΓP) → ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k) :=
  bilinearCup (restrictScalarsRep (S := S) ((coefficientRepresentation aM (wRep p k dM WM) ιM).comp π)) (bil aM p k d dM) Ω (fun δ => z fun i => π (δ i))

theorem cupInflation_apply {n q : ℕ} (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) (γ : Fin (n + q) → ΓP) :
    cupInflation aM π ιM p k WM Ω z γ = bil aM p k d dM (Ω fun j => γ (Fin.castAdd q j))
      (coefficientRepresentation aM (wRep p k dM WM) ιM (π (headProd γ n)) (z fun i => π (γ (Fin.natAdd n i)))) := rfl

def cupLin {n q : ℕ} (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)) :
    ((Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) →ₗ[T] ((Fin (n + q) → ΓP) → ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k)) where
  toFun z := cupInflation aM π ιM p k WM Ω z
  map_add' z w := funext fun γ => by simp only [cupInflation_apply, Pi.add_apply, map_add]
  map_smul' t z := funext fun γ => by
    simp only [cupInflation_apply, Pi.smul_apply, RingHom.id_apply, map_smul, bil_smul_right]

theorem dG_eq_dG_resS {G N : Type} [Group G] [AddCommGroup N] [Module T N] [Module S N] [IsScalarTower S T N]
    (ρ : Representation T G N) (n : ℕ) (f : (Fin n → G) → N) : dG ρ n f = dG (restrictScalarsRep (S := S) ρ) n f :=
  (CoboundaryScalarChange.coboundary_congr₂ (T := T) (restrictScalarsRep (S := S) ρ) ρ (fun _ _ => rfl) n f).symm

theorem dG_resS_inflation {q : ℕ} (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) :
    dG (restrictScalarsRep (S := S) ((coefficientRepresentation aM (wRep p k dM WM) ιM).comp π)) q (fun δ => z fun i => π (δ i)) =
      fun δ => dG (coefficientRepresentation aM (wRep p k dM WM) ιM) q z fun i => π (δ i) := by
  funext δ
  rw [dG_eq_dG_resS (S := S) (coefficientRepresentation aM (wRep p k dM WM) ιM)]
  exact dG_inflation π (restrictScalarsRep (S := S) (coefficientRepresentation aM (wRep p k dM WM) ιM)) q z δ

theorem isCoc_cup2 {n q : ℕ} (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (hΩ : IsCoc (Rep.of (hRep π p k V WM)) n Ω) (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k))
    (hz : IsCoc (coefficientModule aM (wRep p k dM WM) ιM) q z) :
    IsCoc (coefficientModule aM (wRep p k d V) (ιM.comp π)) (n + q) (cupInflation aM π ιM p k WM Ω z) := by
  have hΩ' : ∀ g, dG (hRep π p k V WM) n Ω g = 0 := fun g => congrFun hΩ g
  have hz' : dG (coefficientRepresentation aM (wRep p k dM WM) ιM) q z = 0 := hz
  show dG (coefficientRepresentation aM (wRep p k d V) (ιM.comp π)) (n + q) _ = 0
  rw [dG_eq_dG_resS (S := S)]
  funext γ
  rw [cupInflation, dG_bilinearCup (bil_eqv aM π ιM p k V WM) Ω hΩ' _ γ, dG_resS_inflation, hz']
  simp [bilinearCup]

theorem isCob_cupInflation {n q : ℕ} (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k))
    (hΩ : IsCoc (Rep.of (hRep π p k V WM)) n Ω) (z : (Fin q → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k))
    (hz : IsCob (coefficientModule aM (wRep p k dM WM) ιM) q z) :
    IsCob (coefficientModule aM (wRep p k d V) (ιM.comp π)) (n + q) (cupInflation aM π ιM p k WM Ω z) := by
  have hΩ' : ∀ g, dG (hRep π p k V WM) n Ω g = 0 := fun g => congrFun hΩ g
  cases q with
  | zero =>
    have e : z = 0 := hz
    subst e
    have e2 : cupInflation aM π ιM p k WM Ω (0 : (Fin 0 → ΓM) → ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k)) = 0 :=
      funext fun γ => by simp [cupInflation_apply]
    rw [e2]
    exact CupProductInjectivity.cob_zero _ _
  | succ q =>
    obtain ⟨β, hβ⟩ := hz
    refine ⟨((-1 : S) ^ n) • cupInflation aM π ιM p k WM Ω β, ?_⟩
    have hβ' : dG (coefficientRepresentation aM (wRep p k dM WM) ιM) q β = z := hβ
    show dG (coefficientRepresentation aM (wRep p k d V) (ιM.comp π)) (n + q) (((-1 : S) ^ n) • cupInflation aM π ιM p k WM Ω β) = _
    rw [dG_eq_dG_resS (S := S)]
    funext γ
    rw [ArithmeticGroupCohomology.LerayHirschCup.cochain_differential_smul, Pi.smul_apply, cupInflation, dG_bilinearCup (bil_eqv aM π ιM p k V WM) Ω hΩ' _ γ, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, dG_resS_inflation, hβ']
    rfl

end BilinearCupProduct₂
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
open ArithmeticGroupCohomology (headProd IsCoc IsCob)
open AutomorphicCohomology (coefficientModule coefficientRepresentation)
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BilinearAlphaExistence
open WeightedDegreeShifting CoordinateCupCocycleModPow BilinearCupProduct₂

variable {S T ΓP ΓM 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔐]
  {KM : Subgroup 𝔐} (aM : (ArithmeticGroupCohomology.Level.triv S KM).Act T) (π : ΓP →* ΓM) (ιM : ΓM →* 𝔐) (p k : ℕ) {d dM : ℕ}
  (V : ΓP →* Matrix (Fin d) (Fin d) S) (WM : ΓM →* Matrix (Fin dM) (Fin dM) S)

def biadditivePairing : Matrix (Fin d) (Fin dM) (quotientByPow S p k) →+ ArithmeticGroupCohomology.Fn aM (Fin dM → quotientByPow S p k) →+ ArithmeticGroupCohomology.Fn aM (Fin d → quotientByPow S p k) :=
  AddMonoidHom.mk' (fun X => (bil aM p k d dM X).toAddMonoidHom) (fun X Y => by ext f; simp)

theorem alpha0_ex (hN3 : IntegralDuality.InteriorCupNaturality) {YP YM : Type} [MulAction ΓP YP] [MulAction ΓM YM] (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP)
    (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM) (m : IntegralDuality.Mor 𝒜P IntegralDuality.InvariantDownwardFamily.emp 𝒜M IntegralDuality.InvariantDownwardFamily.emp) (hm : m.φ = π) {n q : ℕ}
    (Ω : (Fin n → ΓP) → Matrix (Fin d) (Fin dM) (quotientByPow S p k)) (hΩ : IsCoc (Rep.of (hRep π p k V WM)) n Ω) :
    ∃ α₀ : groupCohomology (coefficientModule aM (wRep p k dM WM) ιM) q →ₗ[T]
        groupCohomology (coefficientModule aM (wRep p k d V) (ιM.comp π)) (n + q),
      (∀ z : cocycles (coefficientModule aM (wRep p k dM WM) ιM) q, ∃ z' : cocycles (coefficientModule aM (wRep p k d V) (ιM.comp π)) (n + q),
        iCocycles _ (n + q) z' = cupInflation aM π ιM p k WM Ω (iCocycles _ q z) ∧ α₀ ((groupCohomology.π _ q).hom z) =
          (groupCohomology.π _ (n + q)).hom z') ∧
      ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (wRep p k dM WM) ιM) q,
        α₀ x ∈ IntegralDuality.InteriorCohomology 𝒜P (coefficientModule aM (wRep p k d V) (ιM.comp π)) (n + q) := by
  obtain ⟨α₀, hα, -⟩ := CocycleClassDescent.exists_desc (M' := coefficientModule aM (wRep p k dM WM) ιM)
    (M := coefficientModule aM (wRep p k d V) (ιM.comp π)) (q := q) (n := n + q) (cupLin aM π ιM p k WM (q := q) Ω)
    (fun z hz => by exact isCoc_cup2 aM π ιM p k V WM Ω hΩ z hz)
    (fun z hz => by exact isCob_cupInflation aM π ιM p k V WM Ω hΩ z hz)
  refine ⟨α₀, hα, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj _ q x
  obtain ⟨z', hz', hαz⟩ := hα z
  rw [hαz]
  subst hm
  exact hN3 ΓM ΓP YM YP T T S 𝒜M 𝒜P (coefficientModule aM (wRep p k dM WM) ιM) (coefficientModule aM (wRep p k d V) (ιM.comp m.φ))
    (Rep.of (hRep m.φ p k V WM)) m (biadditivePairing aM p k) n q Ω z z'
    (fun γ w v => bil_eqv aM m.φ ιM p k V WM γ w v) hΩ (fun γ => congrFun hz' γ) hx

end BilinearAlphaExistence
end WeightedShifting
end
end
