import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂
open _root_.Crystallinity
def TrivialCondition {l N : ℕ} [Fact l.Prime] (H : Subgroup G) (r : Rep N (Ol l)) : Prop := True
def Rmf : Prop := ∀ (l N : ℕ) [Fact l.Prime] (H : Subgroup G) (r : Rep N (Ol l)), IsHom H r →
  (Irr H (red r) → TrivialCondition H r) ∧
  (∀ (ν : G → (Ol l)ˣ) (r' : Rep N (Ol l)), IsTw H ν r r' → (TrivialCondition H r ↔ TrivialCondition H r')) ∧
  (∀ H' ≤ H, (∀ g ∈ H, ∃ g' ∈ H', red r g' = red r g) → TrivialCondition H r → TrivialCondition H' r) ∧
  ∀ c : Fin (N + 1) → Rep 1 (Ol l), (∀ i, IsHom H (c i)) → (∀ i j, i ≠ j → ∃ g ∈ H, red (c i) g ≠ red (c j) g) → TrivialCondition H r →
    ∃ i, ∀ R : Rep (N + 1) (Ol l), (∀ g ∈ H, (R g).val =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (r g).val 0 0 (c i g).val)) → TrivialCondition H R
def CrystallineLimitMultFree : Prop := ∀ (l : ℕ) [Fact l.Prime] (N b : ℕ) (k : Fld) [NumberField k] (P : Ideal Zb) (r : Rep N (Ol l)),
  P.IsMaximal → (l : Zb) ∈ P → 0 < N → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → TrivialCondition (Gal k) r →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep N (Ol l)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ (TrivialCondition (Gal k) (ρ j) → TameTaylorWilesSystems.Box N b k P (ρ j))) ∧ ∀ Q : MvPolynomial D (Ol l),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (l : Ol l) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → TameTaylorWilesSystems.Box N b k P r
def CrI : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) (l : AlgebraicWeight₂ (A0 k n)) (S : Set (Pl k))
  (r r' : Rep (n + 1) (Ol p)) (μ : AutomorphicRepresentationsGL.Hecke k) (R : Finset (Pl k)) (ν : G → (Ol p)ˣ), Even M → 0 < n → n ≤ M →
  IsLargeBaseField k E₀ (M + 1) p → Coh l.a P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → TrivialCondition (Gal k) r → IsSplittingCharacter μ →
  UnrOff μ R → AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
  IsTw (Gal k) (ν ^ (M - n)) r r' → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → w ∉ R → cP w ∉ R → (P.loc w).Sph →
    UnitarySimilitudeShimura.SplitE E₀ w → Free ι w →
    (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) → TameTaylorWilesSystems.Box (n + 1) M k v.P r'
def CrystallineLimitImplication : Prop := SpectralInputs → Up → Down → ConjugatePlaceComponent → GaloisRepresentationsOfCuspForms → GaloisAlgebraicCharacter → ExistsCharactersOfWeight → EvG → FsK → FsE → CrystallineOfSupercuspidalPlace → Rmf → CrystallineLimitMultFree → CrI
def CrystallineOverBaseField : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (M n : ℕ) (P : Cusp k (Fin (n + 1))) a (S : Set (Pl k))
  (r : Rep (n + 1) (Ol p)), Even M → 0 < n → IsLargeBaseField k E₀ (M + 1) p → Coh a P → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) → SphIn P →
  S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → TrivialCondition (Gal k) r → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p →
    (P.loc w).Sph → UnitarySimilitudeShimura.SplitE E₀ w → Free ι w → IsCrystallineInWeightRange ι a v.P r
def CrystallineOverBaseFieldOf : Prop := SpectralInputs → CharactersUnramifiedAtPlaces → ExistsHeckeCharacter → Rmf → CrI → CrystallineOverBaseField
def CrW : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) a (r : Rep (n + 1) (Ol p)), 0 < n →
  P.IsRegularAlgebraicConjSelfDual → P.Wt a → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) → TrivialCondition (Gal k) r →
  (∀ᶠ w in cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (P.loc w)))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (P.loc w).Sph → IsCrystallineInWeightRange ι a v.P r
def CrystallineTowerImplication : Prop := QuadraticStepExistence → PlaceSplittingProperties → ConjugateSelfDualPolarisation → PlaceOfEmbeddingExists → Rmf → CrystallineOverBaseField → CrW
end FramedDeformation.CrystallineBox.CrystallineLimit₂
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {N : ℕ}

theorem limG (hCG : CrystallineLimitMultFree) (hB : UnitarySimilitudeShimura.Base k E₀) {b : ℕ} (hN : 0 < N) (S₁ : Finset (Pl k)) {R₀ : Set (Pl k)} (fR : R₀.Finite)
    (hR : (S₁ : Set (Pl k)) ⊆ R₀) {lam₁ : Pl k → Multiset ℂ} {a : Ix N S₁ → Ol p} (hE : IsEv ι lam₁ a) {r' : Rep N (Ol p)}
    {t₁ : G → Ol p} {θ : G → (Ol p)ˣ} (hθ : IsRep (Gal k) (r1 θ)) (h₁ : TrAt ι E₀ R₀ N lam₁ t₁)
    (hr : IsRep (Gal k) r') (sr : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r')) (mr : TrivialCondition (Gal k) r')
    (ht : ∀ g ∈ Gal k, (r' g).val.trace = (θ g : Ol p) * t₁ g) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hm : ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (lam' : J → Pl k → Multiset ℂ) (c : J → Ix N S₁ → Ol p) (ρ : J → Rep N (Ol p)),
      (∀ j, IsEv ι (lam' j) (c j) ∧ IsRep (Gal k) (ρ j) ∧
        (TrivialCondition (Gal k) (TensorProductLifting.tw (ρ j) θ) → TameTaylorWilesSystems.Box N b k v.P (TensorProductLifting.tw (ρ j) θ)) ∧
        ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ u → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P (ρ j) (NormalizedHeckePolynomial N u (lam' j u))) ∧
      ∀ Q, (∀ j, MvPolynomial.eval (c j) Q = 0) → (p : Ol p) ^ m ∣ MvPolynomial.eval a Q) :
    TameTaylorWilesSystems.Box N b k v.P r' := by
  refine hCG p N b k v.P r' v.max ((UnitarySimilitudeShimura.Cg.nat_over v _).1 hw) hN hr sr mr fun m => ?_
  obtain ⟨J, fJ, lam', c, ρ, h1, h2⟩ := hm m
  refine ⟨J, fJ, fun j => TensorProductLifting.tw (ρ j) θ, InverseFrobeniusElements E₀ R₀, inverseFrobeniusElements_subset_gal, HeckePolynomialLimits.dens hB fR, fun j => ⟨rep_tw (h1 j).2.1 hθ, (h1 j).2.2.1⟩,
    fun Q hQ => ?_⟩
  have t := cong (ι := ι) hN hR (fun g => (θ g : Ol p)) hE h₁
    (t' := fun j g => (ρ j g).val.trace) (fun j => ⟨(h1 j).1, tr_at hN hR (h1 j).1 (h1 j).2.2.2⟩) h2 Q
    (fun j => by simpa only [tr_tw] using hQ j)
  have e : (fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (r' g).val.trace) = fun g : InverseFrobeniusElements (k := k) E₀ R₀ => (θ g : Ol p) * t₁ g :=
    funext fun g => ht g (inverseFrobeniusElements_subset_gal g.2)
  rw [e]
  exact t
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem box_one (I : SpectralInputs) (hU : Up) (hFE : FsE) (hGC : GaloisRepresentationsOfCuspForms) (hCG : CrystallineLimitMultFree) (hRm : Rmf) (hBl : IsLargeBaseField k E₀ (n + 1 + 1) p)
    {L : AlgebraicWeight₂ (A0 k (n + 1))} (DL : DefiniteUnitaryForms₂ L) {l' : AlgebraicWeight₂ (A0 k n)} {μ χ : Hecke k} {R : Finset (Pl k)} {u : Pl k}
    (he : ∀ Pi : Cusp k (Fin (n + 1)), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (χ.cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)))
    {S₁ : Finset (Pl k)} {w₀ : Pl k} (h0 : w₀ ∈ ovP k p) (hR : UnrOff μ R) (uS : u ∉ S₁) (hu : cP u ≠ u)
    (ovS : ∀ x ∈ ovP k p, x ∈ S₁) {S : Set (Pl k)} (fS : S.Finite) {ν : G → (Ol p)ˣ}
    (hν : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν))
    {c : Rep 1 (Ol p)} (hc : IsRep (Gal k) c)
    (fc : ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ χ (n + 1)).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ χ (n + 1)).loc w (SymplecticTransfer.unif w) : ℂ)))
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (wR : w ∉ R)
    (cwR : cP w ∉ R) (wu : w ≠ u) (wcu : w ≠ cP u) (χw : (χ.cusp.loc w).Sph) (χcw : (χ.cusp.loc (cP w)).Sph)
    (w₀w : w₀ ≠ w) (w₀c : w₀ ≠ cP w)
    {Pi : Cusp k (Fin (n + 1))} (hPi : Coh l'.a Pi) (sPi : SphIn Pi) (ns : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph)
    (cd : ∀ x ∉ S₁, cP x ≠ x → (AutomorphicTensorProduct.sat (Pi.loc x)).card = n + 1) {rj : Rep (n + 1) (Ol p)}
    (hrj : AtS ι E₀ (ovP k p ∪ {x | ¬ (Pi.loc x).Sph}) (fun x => AutomorphicTensorProduct.sat (Pi.loc x)) rj)
    (clS : ∀ x ∈ S₁, cP x ∈ S₁) (Pw : (Pi.loc w).Sph) (Pcw : (Pi.loc (cP w)).Sph) {m M : ℕ}
    (ih : ∀ (P3 : Cusp k (Fin (n + 1 + 1))) (S' : Set (Pl k)) (r r' : Rep (n + 1 + 1) (Ol p)), Coh L.a P3 → SphIn P3 → S'.Finite →
      AtS ι E₀ S' (fun w => AutomorphicTensorProduct.sat (P3.loc w)) r → TrivialCondition (Gal k) r →
      AtS ι E₀ S' (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ m) r r' → (P3.loc w).Sph → TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P r')
    (mD : TrivialCondition (Gal k) (directSumWithCharacter (TensorProductLifting.tw rj ν) c)) : TameTaylorWilesSystems.Box (n + 1) M k v.P (TensorProductLifting.tw rj (ν ^ (m + 1))) := by
  have hBl' := hBl
  obtain ⟨hB, hB3, hsp⟩ := hBl
  have hB2 : IsLargeCMField k (n + 1 + 1) := baseFieldCondition_pred hB3
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB2.1.1
  have c0 := hsp w₀ h0
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨Y, y1, y2, y3⟩ := he Pi hPi sPi (ns u uS hu)
  set B : Set (Pl k) := ↑S₁ ∪ ↑R ∪ {u} ∪ {x | ¬ (χ.cusp.loc x).Sph} with hBd
  have fB : B.Finite := ((S₁.finite_toSet.union R.finite_toSet).union (Set.finite_singleton u)).union
    (eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae χ.cusp))
  have fA := fB.union (fB.image (conjPlace k))
  let S₂ : Finset (Pl k) := fA.toFinset
  have mS : ∀ x, x ∈ S₂ ↔ x ∈ B ∪ conjPlace k '' B := fun x => by simp only [S₂, Set.Finite.mem_toFinset]
  have mem : ∀ {x}, x ∉ S₂ → x ∉ S₁ ∧ x ∉ R ∧ cP x ∉ R ∧ x ≠ u ∧ x ≠ cP u ∧ (χ.cusp.loc x).Sph := fun {x} h => by
    have a : x ∉ B := fun q => h ((mS x).2 (.inl q))
    have b : cP x ∉ B := fun q => h ((mS x).2 (.inr ⟨_, q, cc x⟩))
    simp only [hBd, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at a b
    refine ⟨a.1.1.1, a.1.1.2, b.1.1.2, a.1.2, fun e => b.1.2 (by rw [e, cc]), a.2⟩
  have sym : ∀ x ∈ S₂, cP x ∈ S₂ := fun x q₀ => by
    rcases (mS x).1 q₀ with q | ⟨y, q, rfl⟩
    · exact (mS _).2 (.inr ⟨x, q, rfl⟩)
    · refine (mS _).2 (.inl ?_)
      rw [show cP (conjPlace k y) = y from cc y]
      exact q
  have sub1 : ∀ x ∈ S₁, x ∈ S₂ := fun x q => (mS x).2 (.inl (.inl (.inl (.inl q))))
  have off := box_rep (l' := l') (A := S₂) DL y3 fun x hx hs => by
    have h := mem (show x ∉ S₂ by simpa using hx)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ns x h.1 hs, h.2.2.2.2.2⟩
  let T : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T ↔ x = w ∨ x = cP w := fun x => by simp [T]
  have hT : ∀ x ∈ T, ∃ ρ, IsSplitLocalComponent DL.q DL.M Y x ρ ∧ ρ.Sph := fun x hx => by
    rcases (mT x).1 hx with rfl | rfl
    · obtain ⟨ρ, a, b, -⟩ := y3 x hcw wR cwR wu wcu Pw χw
      exact ⟨ρ, a, b⟩
    · obtain ⟨ρ, a, b, -⟩ := y3 (cP w) hcw' cwR (by rw [cc]; exact wR) (fun e => wcu (by rw [← e, cc]))
        (fun e => wu (by rw [← cc w, e, cc])) Pcw χcw
      exact ⟨ρ, a, b⟩
  obtain ⟨a, ha, hm⟩ := hFE k p ι (n + 1) L L DL DL Y S₂ T _ w₀ unr (fun x hx => ⟨hsp x hx, sub1 x (ovS x hx)⟩) h0
    (fun e => ((mT _).1 e).elim w₀w w₀c) sym
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨hw, (mT _).2 (.inr rfl)⟩
      · exact ⟨conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (cc w))⟩)
    (fun _ _ _ _ => rfl) y1 y2 off hT
  let R₀ : Set (Pl k) := ↑S₂ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₂.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₂ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rν := hν.1
  have rm := rep_pow rν m
  have rm1 := rep_pow rν (m + 1)
  have rt : IsRep (Gal k) (TensorProductLifting.tw rj ν) := rep_tw hrj.1 rν
  have rt1 : IsRep (Gal k) (TensorProductLifting.tw rj (ν ^ (m + 1))) := rep_tw hrj.1 rm1
  have rc : IsRep (Gal k) (TensorProductLifting.tw c (ν ^ m)) := rep_tw hc rm
  have rD : IsRep (Gal k) (directSumWithCharacter (TensorProductLifting.tw rj ν) c) := isRep_directSumWithCharacter rt hc
  have rR := isRep_directSumWithCharacter rt1 rc
  have hT' := isTw_dsum_tw_pow rj c ν m (Gal k)
  have mR := ((hRm p (n + 1 + 1) (Gal k) _ rD.1).2.1 (ν ^ m) _ hT').1 mD
  have sR : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen (directSumWithCharacter (TensorProductLifting.tw rj (ν ^ (m + 1))) (TensorProductLifting.tw c (ν ^ m)))) :=
    semisimple_of_eq_blockWithScalar (R := gen (TensorProductLifting.tw rj (ν ^ (m + 1)))) (U := fun g => (gen (TensorProductLifting.tw c (ν ^ m)) g).val) (fun g _ => generic_directSumWithCharacter_val _ _ g)
      (semi_tw (tw_isTw rj _ _) hrj.2.1)
  refine Crystallinity.InterpolationAveraging.box_sub (c := TensorProductLifting.tw c (ν ^ m)) (rt1.mono inf_le_right) ?_
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos _) S₂ fR (fun x hx => .inl (.inl hx)) ha rm
    (t₁ := fun g => (TensorProductLifting.tw rj ν g).val.trace + (c g).val.trace) ?_ rR sR mR
    (fun g hg => by
      rw [hT' g hg, Matrix.trace_smul, smul_eq_mul, trace_directSum_add]) v hw fun m' => ?_
  · intro x v' φ hx hs hφ
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := mem o1
    have xs := split_ne hs
    have sp := ns x m1 xs
    have t1 := CrystallineDefiniteCongruences.tr_ev ι (Nat.succ_pos n) (cd x m1 xs) ((hrj.2.2 x v' (fun q => q.elim o3 (· sp)) hs).2 φ hφ)
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr] at t1
    have t2 := nu_val hν v' o2 hs hφ
    have t3 := tr1 (fc x v' o3 (tw_unr (hR x m2) ((sph_iff _ _).1 m6))) hφ
    rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr, tw_unif] at t3
    beta_reduce
    rw [cmb_eq_map_add_singleton μ χ x _ (satake_character_eq_singleton m6), ← heckeEigenvalue_twisted_sum, ← t1, ← t2, ← t3, tr_tw]
    show ι (((ν φ⁻¹ : Ol p) : Ql p) * (((rj φ⁻¹).val.trace : Ol p) : Ql p) + (((c φ⁻¹).val.trace : Ol p) : Ql p)) = _
    rw [map_add, map_mul]
  · obtain ⟨J, fJ, Y3, lam3, b3, h1, h2⟩ := hm m'
    have : ∀ j, ∃ ρ : Rep (n + 1 + 1) (Ol p), IsRep (Gal k) ρ ∧
        (TrivialCondition (Gal k) (TensorProductLifting.tw ρ (ν ^ m)) → TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P (TensorProductLifting.tw ρ (ν ^ m))) ∧
        ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1 + 1) x (lam3 j x)) := fun j => by
      obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, tT, e⟩ := h1 j
      obtain ⟨Pj, hc', hs, hl⟩ := (hU k (n + 1) hB2 L DL (Y3 j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
      have bc' : DL.IsUnitaryBaseChange₃ (Y3 j) Pj := ⟨hc', hs, hl⟩
      have sat : ∀ x ∉ S₂, cP x ≠ x → (Pj.loc x).Sph ∧ lam3 j x = AutomorphicTensorProduct.sat (Pj.loc x) := fun x a b =>
        spherical_and_eq_satake_of_split I DL i1 bc' o (by simpa using a) b
      have rc' : Pj.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
      obtain ⟨ρ, h3, -⟩ := hGC k p ι E₀ (n + 1 + 1) Pj (Nat.succ_pos _) hBl' rc' hs
      have Pjw : (Pj.loc w).Sph := by
        obtain ⟨ρ', a', b'⟩ := tT w ((mT _).2 (.inl rfl))
        exact (sat_eq I a'.1 (uniq I DL i1 hcw a' (hl w hcw)) b').1
      have fN : {x : Pl k | ¬ (Pj.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae Pj)
      refine ⟨ρ, h3.1, fun hM => ?_, fun x v' hx hsx => ?_⟩
      · have mρ := ((hRm p (n + 1 + 1) (Gal k) ρ h3.1.1).2.1 (ν ^ m) _ (tw_isTw ρ _ _)).2 hM
        refine ih Pj (S ∪ (ovP k p ∪ {x | ¬ (Pj.loc x).Sph})) ρ _ hc' hs (fS.union (finite_placesOver₄.union fN))
          (attached_of_split_congr h3 fun x hx _ => ⟨fun q => hx (.inr q), rfl⟩) mρ (attached_of_split_congr hν fun x hx _ => ⟨fun q => hx (.inl q), rfl⟩)
          (tw_isTw ρ _ _) Pjw
      · obtain ⟨o1, o2, o3⟩ := out hx
        obtain ⟨t1, t2⟩ := sat x o1 (split_ne hsx)
        rw [t2]
        exact h3.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
    choose ρ q1 q2 q3 using this
    exact ⟨J, fJ, lam3, b3, ρ, fun j => ⟨(h1 j).2.2.2.2.2, q1 j, q2 j, q3 j⟩, h2⟩
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem step (I : SpectralInputs) (hU : Up) (hDn : Down) (hL : ConjugatePlaceComponent) (hGC : GaloisRepresentationsOfCuspForms) (h11 : GaloisAlgebraicCharacter) (ex : ExistsCharactersOfWeight) (hE : EvG) (hFE : FsE)
    (hRm : Rmf) (hCG : CrystallineLimitMultFree) {M m : ℕ} (n0 : 0 < n) (hM : M = n + (m + 1)) (hBl : IsLargeBaseField k E₀ (M + 1) p)
    {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)} {r r' : Rep (n + 1) (Ol p)} {μ : Hecke k} {R : Finset (Pl k)}
    {ν : G → (Ol p)ˣ} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite) (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r)
    (mr : TrivialCondition (Gal k) r) (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R)
    (hν : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν))
    (ht : IsTw (Gal k) (ν ^ (m + 1)) r r') {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (wR : w ∉ R) (cwR : cP w ∉ R)
    (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M)
    (ih : ∀ (L : AlgebraicWeight₂ (A0 k (n + 1))) (P3 : Cusp k (Fin (n + 1 + 1))) (S' : Set (Pl k)) (r r' : Rep (n + 1 + 1) (Ol p)),
      Coh L.a P3 → SphIn P3 → S'.Finite → AtS ι E₀ S' (fun w => AutomorphicTensorProduct.sat (P3.loc w)) r → TrivialCondition (Gal k) r →
      AtS ι E₀ S' (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ m) r r' → (P3.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt L i (Fin.last (n + 1)) ∧ wt L i 0 + (n + 1 : ℕ) ≤ M) →
      TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P r') : TameTaylorWilesSystems.Box (n + 1) M k v.P r' := by
  obtain ⟨hB, hB2M, hsp⟩ := hBl
  have hBn2 : IsLargeCMField k (n + 1 + 1) := residualFieldCondition_of_le (by omega) hB2M
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hBn2
  have hBl3 : IsLargeBaseField k E₀ (n + 1 + 1) p := ⟨hB, residualFieldCondition_of_le (by omega) hB2M, hsp⟩
  have hBl2 : IsLargeBaseField k E₀ (n + 1) p := ⟨hB, hBn2, hsp⟩
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  have c0 := hsp w₀ h0
  obtain ⟨k₀, hk₀, hEv⟩ := hE n n0
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  let Iw : Set (AutomorphicRepresentationsGL.CP k) := {i | IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)}
  have h0I : i₀ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inl q)).1 rfl) fun q => (hfr _ (.inl q)).2 rfl
  have h1I : i₁ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inr q)).1 rfl) fun q => (hfr _ (.inr q)).2 rfl
  obtain ⟨f, pos, fa, fI, f0, f1, sg⟩ := ex_pos (n := n) (M := M) k₀ hk₀ (wt l) Iw i₀ i₁ h0I h1I (by omega)
    (fun i hi => ⟨l.anti _, (hwt i hi).1, (hwt i hi).2⟩) (UnitaryTraceFormula.centralSignProduct W μ (n + 1) 1) (sign_eq_one_or_neg_one W μ _ _)
  obtain ⟨L, hLw⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) f fa
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => sub (f i) {pos i}ᶜ (n + 1)) fun i => sub_anti (fa i) _
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i => sub (f i) {pos i} 1) fun i a b h =>
    le_of_eq (congrArg _ (Fin.ext (by have := a.2; have := b.2; omega)))
  obtain ⟨DL⟩ := ex_df I L
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨D⟩ := ex_df I l
  have ap0 : IsArithmeticProgressionAt k₀ (wt L) i₀ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f0 j⟩
  have ap1 : IsArithmeticProgressionAt k₀ (wt L) i₁ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f1 j⟩
  have h3 : 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP k) := by
    have := hB2M.2.1
    omega
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn1 l D P hc hs
  have hPcw : (P.loc (cP w)).Sph := by
    obtain ⟨ρ', a', -, b', -⟩ := loc_conj hL D rfl hcw (bc.2.2 w hcw)
    exact (sat_eq I a'.1 (uniq I D irr hcw' a' (bc.2.2 _ hcw')) (b'.2 hPw)).1
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  let T : Set (Pl k) := {x | ¬ (P.loc x).Sph} ∪ cP '' {x | ¬ (P.loc x).Sph} ∪ ovP k p
  have fT : T.Finite := (fN.union (fN.image _)).union finite_placesOver₄
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ T := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have ovS : ∀ x ∈ ovP k p, x ∈ S₁ := fun x q => (mS x).2 (.inr q)
  have clS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with (q | ⟨y, q, rfl⟩) | q
    · exact (mS _).2 (.inl (.inr ⟨x, q, rfl⟩))
    · refine (mS _).2 (.inl (.inl ?_))
      rw [cc]
      exact q
    · exact ovS _ (conjPlace_mem_placesOver₆ q)
  have nsP : ∀ x ∉ S₁, (P.loc x).Sph := fun x hx => by
    by_contra q
    exact hx ((mS x).2 (.inl (.inl q)))
  have off : D.Off Y S₁ fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hc =>
    ⟨P.loc x, bc.2.2 x hc, nsP x (by simpa using hx), rfl⟩
  let T₁ : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T₁ ↔ x = w ∨ x = cP w := fun x => by simp [T₁]
  obtain ⟨a, ha, hm⟩ := hFE k p ι n l l' D D' Y S₁ T₁ _ w₀ unr (fun x hx => ⟨hsp x hx, ovS x hx⟩) h0
    (fun e => ((mT _).1 e).elim w₀w w₀c) clS
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨hw, (mT _).2 (.inr rfl)⟩
      · exact ⟨conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (cc w))⟩)
    (fun i x hx hT => by
      have hi : i ∈ Iw := by
        rcases (mT x).1 hT with rfl | rfl
        · exact .inl hx
        · exact .inr hx
      rw [hl']
      exact (fI i hi).1.symm)
    irr sph off
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨_, bc.2.2 x hcw, hPw⟩
      · exact ⟨_, bc.2.2 _ hcw', hPcw⟩)
  have fU : ((S₁ : Set (Pl k)) ∪ ↑R ∪ cP '' (R : Set (Pl k)) ∪ {w, cP w}).Finite :=
    ((S₁.finite_toSet.union R.finite_toSet).union (R.finite_toSet.image _)).union (by simp)
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fU).nonempty
  have hu : cP u ≠ u := hu
  have uS : u ∉ S₁ := fun q => hu' (.inl (.inl (.inl q)))
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inr q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inr ⟨_, q, cc u⟩))
  have wu : w ≠ u := fun q => hu' (.inr (by simp [q]))
  have wcu : w ≠ cP u := fun q => hu' (.inr (by simp [q, cc]))
  obtain ⟨χ, κ, q, hq, mq, κq, κ1, hT⟩ := ex k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a (max p (n + 2)) fun τ i => by
    rw [l₁.cj, Subsingleton.elim i.rev i]
  have pq : p < q := lt_of_le_of_lt (le_max_left _ _) mq
  have nq : n + 2 < q := lt_of_le_of_lt (le_max_right _ _) mq
  have ty : ∀ i : Fin (n + 1 + 1), ∃ c : Rep 1 (Ol p), IsRep (Gal k) c ∧ ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
      LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ (χ.mul (κ.pow (i : ℕ))) (n + 1)).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ (χ.mul (κ.pow (i : ℕ))) (n + 1)).loc w (SymplecticTransfer.unif w) : ℂ)) := fun i => by
    obtain ⟨b₁, b₂, t1⟩ := exists_hasInfinityType_twist hμ (hasInfinityType_of_weight (hT i).1.2.2) (n + 1)
    exact char_rep h11 ι t1
  choose cs hcs fcs using ty
  have sep0 : ∀ i j : Fin (n + 1 + 1), (i : ℕ) < j → ∃ g ∈ Gal k, red (cs i) g ≠ red (cs j) g := fun i j hij =>
    res_sep I hB hq pq κq κ1 hR l₁.cj hij (by have := j.2; omega) (hT i).1 (hT j).1 (hcs i) (hcs j) (fcs i) (fcs j)
  have sep : ∀ i j : Fin (n + 1 + 1), i ≠ j → ∃ g ∈ Gal k, red (cs i) g ≠ red (cs j) g := fun i j hij => by
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : (i : ℕ) ≠ j) with c | c
    · exact sep0 i j c
    · obtain ⟨g, hg, e⟩ := sep0 j i c
      exact ⟨g, hg, e.symm⟩
  have he : ∀ (i : Fin (n + 1 + 1)) (Pi : Cusp k (Fin (n + 1))), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → ((χ.mul (κ.pow (i : ℕ))).cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat ((χ.mul (κ.pow (i : ℕ))).cusp.loc w)) :=
    fun i Pi e s su => hEv k hBn2 h3 l' l₁ L DL i₀ i₁ pos W ne ap0 ap1 (fun i => by rw [hl', hLw]) (fun i => by rw [hl₁, hLw]) Pi _ e s
      (hT i).1 (hT i).2.1 μ R hμ hR sg u hu uR cuR su ((hT i).2.2 u (by simp))
  let R₀ : Set (Pl k) := ↑S₁ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₁ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rm1 := rep_pow hν.1 (m + 1)
  have mr' := ((hRm p (n + 1) (Gal k) r hat.1.1).2.1 _ _ ht).1 mr
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha rm1
    (tr_at (Nat.succ_pos n) (fun x hx => .inl (.inl hx)) ha fun x v' hx hs => hat.2.2 x v' (out hx).2.1 hs)
    (rep_of hat.1 rm1 ht) (semi_tw ht hat.2.1) mr' (fun g hg => by rw [tw_eq ht hg, tr_tw]) v hw fun m' => ?_
  obtain ⟨J, fJ, Y', lam', b, hj, hq'⟩ := hm m'
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧
      (TrivialCondition (Gal k) (TensorProductLifting.tw ρ (ν ^ (m + 1))) → TameTaylorWilesSystems.Box (n + 1) M k v.P (TensorProductLifting.tw ρ (ν ^ (m + 1)))) ∧
      ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1) x (lam' j x)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, tT, e⟩ := hj j
    obtain ⟨Pi, hc', hs', hl⟩ := (hU k n hBn1 l' D' (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    have bc' : D'.IsUnitaryBaseChange₃ (Y' j) Pi := ⟨hc', hs', hl⟩
    have sat : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph ∧ lam' j x = AutomorphicTensorProduct.sat (Pi.loc x) := fun x a b =>
      spherical_and_eq_satake_of_split I D' i1 bc' o (by simpa using a) b
    have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
    obtain ⟨rj, hrj, -⟩ := hGC k p ι E₀ (n + 1) Pi (Nat.succ_pos n) hBl2 rc hs'
    have Piw : (Pi.loc w).Sph := by
      obtain ⟨ρ', a', b'⟩ := tT w ((mT _).2 (.inl rfl))
      exact (sat_eq I a'.1 (uniq I D' i1 hcw a' (hl w hcw)) b').1
    have Picw : (Pi.loc (cP w)).Sph := by
      obtain ⟨ρ', a', b'⟩ := tT _ ((mT _).2 (.inr rfl))
      exact (sat_eq I a'.1 (uniq I D' i1 hcw' a' (hl _ hcw')) b').1
    have rt : IsRep (Gal k) (TensorProductLifting.tw rj ν) := rep_tw hrj.1 hν.1
    refine ⟨rj, hrj.1, fun hI' => ?_, fun x v' hx hsx => ?_⟩
    · have mt := ((hRm p (n + 1) (Gal k) (TensorProductLifting.tw rj ν) rt.1).2.1 (ν ^ m) _ (tw_tw rj ν m _)).2 hI'
      obtain ⟨i, hi⟩ := (hRm p (n + 1) (Gal k) (TensorProductLifting.tw rj ν) rt.1).2.2.2 cs (fun i => (hcs i).1) sep mt
      have mD := hi (directSumWithCharacter (TensorProductLifting.tw rj ν) (cs i)) fun g _ => rfl
      exact box_one I hU hFE hGC hCG hRm hBl3 DL (he i) h0 hR uS hu ovS fS hν (hcs i) (fcs i) v hw hspw wR cwR wu wcu
        ((hT i).2.2 w (by simp)) ((hT i).2.2 (cP w) (by simp)) w₀w w₀c hc' hs' (fun x a b => (sat x a b).1)
        (fun x a b => by rw [← (sat x a b).2]; exact (e (⟨x, a, b⟩, 0)).1) hrj clS Piw Picw
        (fun P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 => ih L P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 fun i hi => by
          rw [hLw]
          exact (fI i hi).2) mD
    · obtain ⟨o1, o2, o3⟩ := out hx
      obtain ⟨t1, t2⟩ := sat x o1 (split_ne hsx)
      rw [t2]
      exact hrj.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2.2, q1 j, q2 j, q3 j⟩, hq'⟩
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem base (I : SpectralInputs) (hU : Up) (hDn : Down) (hL : ConjugatePlaceComponent) (hF : FsK) (hG : CrystallineOfSupercuspidalPlace) (hRm : Rmf) (hCG : CrystallineLimitMultFree)
    (ev : Even n) (n0 : 0 < n) (hBl : IsLargeBaseField k E₀ (n + 1) p) {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)}
    {r r' : Rep (n + 1) (Ol p)} {ν : G → (Ol p)ˣ} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite)
    (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) (mr : TrivialCondition (Gal k) r) (hν : IsRep (Gal k) (r1 ν))
    (ht : IsTw (Gal k) (ν ^ 0) r r') {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ n) : TameTaylorWilesSystems.Box (n + 1) n k v.P r' := by
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  have c0 := hsp w₀ h0
  obtain ⟨l3, D3, l30⟩ := ResidualFieldFrobenius.exD I k n
  obtain ⟨D⟩ := ex_df I l
  have hz : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → wt l i = 0 := fun i hi => by
    obtain ⟨h1, h2⟩ := hwt i hi
    funext j
    have a1 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.le_last j)
    have a2 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.zero_le j)
    have e1 : wt l i j = l.a (AutomorphicRepresentationsGL.coE i) j := rfl
    have e2 : wt l i (Fin.last n) = l.a (AutomorphicRepresentationsGL.coE i) (Fin.last n) := rfl
    have e3 : wt l i 0 = l.a (AutomorphicRepresentationsGL.coE i) 0 := rfl
    show wt l i j = 0
    omega
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn1 l D P hc hs
  have hPcw : (P.loc (cP w)).Sph := by
    obtain ⟨ρ', a', -, b', -⟩ := loc_conj hL D rfl hcw (bc.2.2 w hcw)
    exact (sat_eq I a'.1 (uniq I D irr hcw' a' (bc.2.2 _ hcw')) (b'.2 hPw)).1
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  let T : Set (Pl k) := {x | ¬ (P.loc x).Sph} ∪ cP '' {x | ¬ (P.loc x).Sph} ∪ (ovP k p \ {w, cP w})
  have fT : T.Finite := (fN.union (fN.image _)).union (finite_placesOver₄.subset Set.diff_subset)
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ T := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have ovS : ∀ x ∈ ovP k p, x ≠ w → x ≠ cP w → x ∈ S₁ := fun x q a b => (mS x).2 (.inr ⟨q, by simp [a, b]⟩)
  have clS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with (q | ⟨y, q, rfl⟩) | ⟨q, e⟩
    · exact (mS _).2 (.inl (.inr ⟨x, q, rfl⟩))
    · refine (mS _).2 (.inl (.inl ?_))
      rw [cc]
      exact q
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
      exact ovS _ (conjPlace_mem_placesOver₆ q) (fun c => e.2 (by rw [← c, cc])) fun c => e.1 (by rw [← cc x, c, cc])
  have nsP : ∀ x ∉ S₁, (P.loc x).Sph := fun x hx => by
    by_contra q
    exact hx ((mS x).2 (.inl (.inl q)))
  have wS : w ∉ S₁ := fun q₀ => by
    rcases (mS w).1 q₀ with (q | ⟨y, q, e⟩) | ⟨-, q⟩
    · exact q hPw
    · obtain rfl : y = cP w := by rw [← e, cc]
      exact q hPcw
    · exact q (by simp)
  have off : D.Off Y S₁ fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hc =>
    ⟨P.loc x, bc.2.2 x hc, nsP x (by simpa using hx), rfl⟩
  have cond : ∀ i, (wt l i = 0 ∧ wt l3 i = 0) ∨ ∀ x, IsPlaceOfEmbedding ι i x → x ∈ S₁ := fun i => by
    by_cases h : IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)
    · refine .inl ⟨hz i h, ?_⟩
      show l3.a _ = 0
      rw [l30]
      rfl
    · refine .inr fun x hx => ovS x (mem_placesOver_of_isPlaceOfEmbedding hx) (fun e => h (.inl (e ▸ hx))) fun e => h (.inr (e ▸ hx))
  obtain ⟨a, ha, hm⟩ := hF k p ι n l l3 D D3 Y S₁ _ w₀ unr hsp h0 (ovS w₀ h0 w₀w w₀c) clS cond irr sph off
  let R₀ : Set (Pl k) := ↑S₁ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₁ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rm := rep_pow hν 0
  have mr' := ((hRm p (n + 1) (Gal k) r hat.1.1).2.1 _ _ ht).1 mr
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha rm
    (tr_at (Nat.succ_pos n) (fun x hx => .inl (.inl hx)) ha fun x v' hx hs => hat.2.2 x v' (out hx).2.1 hs)
    (rep_of hat.1 rm ht) (semi_tw ht hat.2.1) mr' (fun g hg => by rw [tw_eq ht hg, tr_tw]) v hw fun m' => ?_
  obtain ⟨J, fJ, Y', lam', b, hj, hq'⟩ := hm m'
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧ TameTaylorWilesSystems.Box (n + 1) n k v.P ρ ∧
      ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1) x (lam' j x)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, e⟩ := hj j
    obtain ⟨Pj, hc', hs', hl⟩ := (hU k n hBn1 l3 D3 (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    rw [l30] at hc'
    have sc : AutomorphicRepresentationsGL.SC (Pj.loc w₀) := AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV k w₀) s₀ (uniq I D3 i1 c0 a₀ (hl w₀ c0))
    obtain ⟨ρ, h3, h4⟩ := hG k p ι E₀ n Pj w₀ hB unr ev n0 hc' hs' c0 sc
    have sat : ∀ x, x ∉ (S₁ : Set (Pl k)) → cP x ≠ x → (Pj.loc x).Sph ∧ AutomorphicTensorProduct.sat (Pj.loc x) = lam' j x := fun x hx hc'' => by
      obtain ⟨ρ', a', b', e'⟩ := o x hx hc''
      obtain ⟨s', e''⟩ := sat_eq I a'.1 (uniq I D3 i1 hc'' a' (hl x hc'')) b'
      exact ⟨s', e''.trans e'⟩
    refine ⟨ρ, h3.1, CrystallineDefiniteCongruences.box_of (h4 w v hw hspw (sat w (fun q => wS (Finset.mem_coe.1 q)) hcw).1), fun x v' hx hsx => ?_⟩
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨t1, t2⟩ := sat x (fun q => o1 (Finset.mem_coe.1 q)) (split_ne hsx)
    rw [← t2]
    exact h3.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2, q1 j, fun _ => by rw [tw_one]; exact q2 j, q3 j⟩, hq'⟩
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
open _root_.Crystallinity _root_.Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits _root_.Crystallinity.CrystallineTwistLimits
theorem cRI : CrystallineLimitImplication := by
  intro I hU hDn hL hGC h11 ex hE hF hFE hG hRm hCG k _ _ p _ ι E₀ M n P l S r r' μ R ν ev n0 nM hBl hc hs fS hat mr hμ hR hν ht
    w v hw wR cwR hPw hspw hfree hwt
  have key : ∀ (d n : ℕ) (l : AlgebraicWeight₂ (A0 k n)) (P : Cusp k (Fin (n + 1))) (S : Set (Pl k)) (r r' : Rep (n + 1) (Ol p)), M = n + d →
      0 < n → Coh l.a P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → TrivialCondition (Gal k) r →
      AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ d) r r' → (P.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) → TameTaylorWilesSystems.Box (n + 1) M k v.P r' := by
    intro d
    induction d with
    | zero =>
      intro n l P S r r' e n0 hc hs fS hat mr hν ht hPw hwt
      obtain rfl : M = n := by omega
      exact base I hU hDn hL hF hG hRm hCG ev n0 hBl hc hs fS hat mr hν.1 ht v hw hPw hspw hfree hwt
    | succ m ih =>
      intro n l P S r r' e n0 hc hs fS hat mr hν ht hPw hwt
      exact step I hU hDn hL hGC h11 ex hE hFE hRm hCG n0 e hBl hc hs fS hat mr hμ hR hν ht v hw wR cwR hPw hspw hfree hwt
        fun L P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
          ih (n + 1) L P3 S' r r' (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact key (M - n) n l P S r r' (by omega) n0 hc hs fS hat mr hν ht hPw hwt
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineLimitInduction
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
lemma trivialCondition_of_disjoint_extension (hR : Rmf) {N : ℕ} {F K' Y : Fld} {R : Rep N (Ol p)} (hH : IsHom (Gal F) R) (le : F ≤ K') (FY : F ≤ Y)
    (hi : TrivialCondition (Gal F) R) (d : LinearlyDisjointFromGalois F K' Y) (hY : ∀ g ∈ Gal Y, red R g = 1) : TrivialCondition (Gal K') R := by
  refine (hR p N (Gal F) R hH).2.2.1 (Gal K') (Gal_anti le) (fun g hg => ?_) hi
  obtain ⟨h, hh, hx⟩ := d g hg
  refine ⟨h, hh, ?_⟩
  have := hH.red h (Gal_anti le hh) (h⁻¹ * g) (Gal_anti FY hx)
  rw [mul_inv_cancel_left, hY _ hx, mul_one] at this
  exact this.symm
structure TowerLevelData {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Q : Ideal Zb) (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  rc : Pi.IsRegularAlgebraicConjSelfDual
  wt : Pi.Wt a
  rep : IsRep (Gal k) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  rm : TrivialCondition (Gal k) r
  fr : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
  sq : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem TowerLevelData.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a} (S : TowerLevelData ι n r T Q Pi a)
    (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.fr w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem exists_towerLevelData_step_spherical (hL : PlaceSplittingProperties) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : TowerLevelData ι n r T Q Pi a) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TowerLevelData ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := bcw q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss,
    trivialCondition_of_disjoint_extension hR S.rep.1 h kX S.rm q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
theorem exists_real_quadratic_step {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : TowerLevelData ι n r T Q Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerLevelData ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerLevelData_step_spherical hL hR hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
end
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem last (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {k₀ k₁ K E₀ : Fld} [NumberField k₀]
    [NumberField K] [IsCMField K] (h0 : k₀ ≤ k₁) (h1 : k₁ ≤ K) (hE : E₀ ≤ k₀) {M : ℕ} {Pi : Cusp K (Fin (n + 1))}
    {a : (K →+* ℂ) → Fin (n + 1) → ℤ} (S : TowerLevelData ι n r T Q Pi a) (hG : Gd K E₀ (M + 1) p) (hS : SphIn Pi)
    (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) (deg : 2 * (M + 1) + 8 ≤ Module.finrank ℚ K)
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (sa : SplitAt Q k₀ K) {σ₁ σ₂ : G} (s1 : σ₁ ∈ Gal k₀) (n1 : σ₁ ∉ Gal k₁)
    (s2 : σ₂ ∈ Gal k₁) (n2 : σ₂ ∉ Gal K) (ev : Even M) (pos : 0 < n)
    (bd : ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) : IsCrystallineInWeightRange ι a Q r := by
  have bl : IsLargeBaseField K E₀ (M + 1) p := hL.1 K E₀ (M + 1) p Fact.out hG rq deg
  have coh : Coh a Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.rc, S.rc.2, S.wt⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.rep, S.ss, fun w v hw hE => (S.fr w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have hs : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), (p : Zb) ∈ v'.P → UnitarySimilitudeShimura.SplitE E₀ u := fun u v' h =>
    (hL.2.1 K E₀ u v' hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v'.P v'.max h)
  have wS := hs w v (hv ▸ hp)
  have wo : w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w v p).2 (hv ▸ hp)
  have := hC K p ι E₀ M n Pi a _ r ev pos bl coh bd hS fS' at' S.rm w v wo (S.sq w v hv) wS
    (free_of_two_real_steps hL hP h0 h1 hE hQ sa s1 n1 s2 n2 hp ι v hv hs)
  exact hv ▸ this
theorem cl (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hQF : QuadraticStepExistence) (hR : Rmf) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld} {M : ℕ}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even M) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      TowerLevelData ι n r T Q Pi a → Gd k E₀ (M + 1) p → SphIn Pi → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) →
      2 * (M + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → IsCrystallineInWeightRange ι a Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁, σ₁, s1, n1⟩ := exists_real_quadratic_step hL hQF hR hT S hG hS hQ hp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂, σ₂, s2, n2⟩ := exists_real_quadratic_step hL hQF hR hT S₁ G₁ t₁ hQ hp
    have sa : SplitAt Q k k₂ := fun g hg => sa₂ ⟨hg.1, sa₁ hg⟩
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := last hL hP hC hT h h' hG.le S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp sa s1 n1 s2 n2 ev pos (fun τ => bd _)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa₁) (box_down h' (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h' sa₂) this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa, -⟩ := exists_real_quadratic_step hL hQF hR hT S hG hS hQ hp
    have := ih k' Pi' _ S' G' s' (fun τ => bd _) (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa) this
end
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
namespace FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
open _root_.Crystallinity _root_.Crystallinity.CrystallineTowerWeights _root_.Crystallinity.ResidualFieldFrobenius
theorem crystallineTowerImplication_holds : CrystallineTowerImplication := by
  intro hQF hL hCS hP hR hC k _ _ p _ ι n Pi a r pos rc wt rep ss rm fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerLevelData ι n r T v.P Pi a := by
    refine ⟨rc, wt, rep, ss, rm, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨M, ev, bd⟩ : ∃ M : ℕ, Even M ∧ ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M := by
    obtain ⟨C, hC'⟩ := (Set.finite_range fun τ : k →+* ℂ => a τ 0 - a τ (Fin.last n) + n).bddAbove
    refine ⟨2 * C.toNat, even_two_mul _, fun τ => ?_⟩
    have : a τ 0 - a τ (Fin.last n) + n ≤ C := hC' (Set.mem_range_self τ)
    push_cast
    omega
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerLevelData_step_spherical hL hR hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (M + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * (M + 1) + 8 < 2 ^ (2 * (M + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (M + 1) + 8) ≤ 2 ^ (2 * (M + 1) + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact box_down hle (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)
    (cl hL hP hQF hR hC hT1 v.max hpv ev pos (2 * (M + 1) + 8) k' Pi' _ S' gd sph (fun τ => bd _) hd)
end FramedDeformation.CrystallineBox.CrystallineLimit₂.CrystallineTowerWeights
end
end
