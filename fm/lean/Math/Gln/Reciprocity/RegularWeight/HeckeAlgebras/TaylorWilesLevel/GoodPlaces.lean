import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.Approximation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GramDeterminantReducible
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.TaylorWilesPlaceGoodOfSplit

theorem goodPlace_of_split {F L : Fld} [NumberField L] (T : Finset (Ideal Zb)) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}
    (hov : TameTaylorWilesSystems.Ov w P) (hout : PolarisedDeformation.GreenbergWilesCohomology.Out F T P) (hle : F ≤ L) (hs : AutomorphyLiftingStatement.loc F P ≤ Gal L) :
    TameTaylorWilesSystems.Gd F T w := by
  intro P' h'
  obtain ⟨g, hg, rfl⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hov h'
  have hgF : g ∈ Gal F := Gal_anti hle hg
  refine ⟨?_, ?_⟩
  · intro P'' hT hsm
    obtain ⟨h, hh, e⟩ := hsm
    refine hout P'' hT ⟨g⁻¹ * h, mul_mem (inv_mem hgF) hh, ?_⟩
    rw [mul_smul, ← e, inv_smul_smul]
  · intro x hx
    have hxF : x ∈ Gal F := hx.2
    have hxD : x • g • P = g • P := hx.1
    have hy : g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc F P := by
      have hz : g⁻¹ * x * g ∈ Gal F := mul_mem (mul_mem (inv_mem hgF) hxF) hgF
      refine Subgroup.mem_inf.2 ⟨?_, hz⟩
      show (g⁻¹ * x * g) • P = P
      rw [mul_smul, mul_smul, hxD, inv_smul_smul]
    have h1 := hs hy
    have : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    rw [this]
    exact mul_mem (mul_mem hg h1) (inv_mem hg)

end FramedDeformation.TaylorWilesPlaceGoodOfSplit
end
end
section
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison WeilDeligneTheory
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

noncomputable section
namespace FramedDeformation.TaylorWilesPlaceValuation

lemma val_ne {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {a : TameTaylorWilesSystems.Fv w} {z : ℤ} (h : Valued.v a = WithZero.exp z) :
    a ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact WithZero.exp_ne_zero h.symm

end FramedDeformation.TaylorWilesPlaceValuation

namespace FramedDeformation.IwahoriEigenformStatements
open FramedDeformation.PlaceInertiaFrobeniusLemmas FramedDeformation.TaylorWilesPlaceGoodOfSplit FramedDeformation.TaylorWilesPlaceValuation

theorem place_holds : T.Place := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy i
  obtain ⟨hD, -, -, -, -, hQ, -⟩ := hy
  have hP : (Q.P i).IsMaximal := hQ.max i
  have hF : FiniteDimensional ℚ D.F := hD.cm.tr.1
  have hov : TameTaylorWilesSystems.Ov (taylorWilesPlace (D := D) Q i) (Q.P i) := liesOver_epsilon_place hP
  have hsplit := hQ.split i
  have hsL : AutomorphyLiftingStatement.loc D.F (Q.P i) ≤ Gal D.L := fun g hg => (hsplit hg).1
  obtain ⟨hφL, hqq⟩ := frob_up hD.cm.le hsL (hQ.frob i)
  have hτI : Q.τ i ∈ LocalInertiaGroup D.L (Q.P i) := ⟨(hQ.tame i).1.1, hD.cm.unr _ hP (hQ.tame i).1⟩
  have vφ := unif_rc ClassFieldsTheory.classFieldTheory_of_reciprocity hov hφL
  have vτ := unit_rc ClassFieldsTheory.classFieldTheory_of_reciprocity hov hτI
  have eφ : ((pQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) =
      TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.φ i)⁻¹ := by
    unfold pQ; rw [dif_neg (val_ne vφ), Units.val_mk0]
  have eτ : ((uQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) =
      TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.τ i) := by
    unfold uQ; rw [dif_neg (val_ne (z := 0) (by rw [vτ, WithZero.exp_zero])), Units.val_mk0]
  have hφD : Q.φ i ∈ AutomorphyLiftingStatement.loc D.F (Q.P i) := frob_loc (hQ.frob i)
  refine ⟨hov, goodPlace_of_split D.T hov (hQ.out i) hD.cm.le hsL, ?_, ?_, hτI, eτ.symm, eφ.symm, ?_⟩
  · congr 1
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hov.2]
    exact hqq
  · exact inv_mem (Subgroup.mem_inf.2 ⟨hφD.1, hφL.1⟩)
  · show Valued.v _ = _
    rw [eφ]; exact vφ

end FramedDeformation.IwahoriEigenformStatements

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.BaseLevelHeckeStatements
open FramedDeformation.DefiniteUnitaryForms
namespace T
def SphComm : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : ℕ)
  (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M)
  (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (k k' : ℕ), TameTaylorWilesSystems.Unif ϖ → ∀ f ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.Kx v a) 1,
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k))
      (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k')) f) =
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k'))
      (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS a k)) f)
def HeckeOperatorGlobalEqLocal : Prop := ∀ (F L : Fld) [NumberField L] (T : Finset (Ideal Zb)) (a : ℕ) (Γ : Type) [Group Γ]
  (U : Subgroup Γ) (Fc : TameTaylorWilesSystems.Fac F L T a Γ U) (Δ : Subgroup Γ) (A ι : Type) [CommRing A] [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι A), TameTaylorWilesSystems.RepOn U τ → (∀ w, TameTaylorWilesSystems.Gd F T w → ∀ g h, τ (g * Fc.i w h) = τ g) →
  ∀ w, TameTaylorWilesSystems.Gd F T w → ∀ (d : TameTaylorWilesSystems.Gv w a), ∀ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ,
    TameTaylorWilesSystems.hk U U τ (Fc.i w d) f = TameTaylorWilesSystems.hkR (Fc.tr w A ι) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 d f
def EigComm : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (Fc : TameTaylorWilesSystems.Fac F L T m Γ U) (E : Cf l) (ι : Type) [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)) (ι₁ : Ql l ≃+* ℂ) (S : DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) (w w' : TameTaylorWilesSystems.Pl L)
  (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (g : TameTaylorWilesSystems.Gv w' m), TameTaylorWilesSystems.Gd F T w → TameTaylorWilesSystems.Gd F T w' → TameTaylorWilesSystems.Unif ϖ → ∀ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ,
    TameTaylorWilesSystems.hkR (Fc.tr w (OE E) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1))
      (TameTaylorWilesSystems.hkR (Fc.tr w' (OE E) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g f) =
    TameTaylorWilesSystems.hkR (Fc.tr w' (OE E) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g
      (TameTaylorWilesSystems.hkR (Fc.tr w (OE E) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1)) f)
def TaylorWilesPlacesGoodApart : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (q : ℕ)
  (Q : TaylorWilesPrimes q) (n : ℕ), D.Ok → Q.Ok l n D.F D.L D.T →
  ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i) ∧ ∀ j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j)
end T
end FramedDeformation.BaseLevelHeckeStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial

noncomputable section
namespace FramedDeformation.BaseLevelHeckeProof
open FramedDeformation.DefiniteUnitaryForms

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def lop (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (k : ℕ) :
    Module.End (OE E) (𝒜.Γ → 𝒜.ι₀ → OE E) :=
  TameTaylorWilesSystems.hkR (𝒜.Fc.tr w (OE E) (𝒜.ι₀)) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m k))

theorem chosenUniformizer_isUniformizer₂ (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (w : TameTaylorWilesSystems.Pl D.L) : TameTaylorWilesSystems.Unif (uf 𝒜 w) :=
  Classical.choose_spec (𝒜.uni w)

theorem heckeT_eq_localOp (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (k : ℕ)
    {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) : opT 𝒜 w k f = lop 𝒜 w k f :=
  hT D.F D.L D.T m 𝒜.Γ 𝒜.U 𝒜.Fc 𝒜.Δ (OE E) (𝒜.ι₀) 𝒜.τ 𝒜.A.rep 𝒜.A.inv w hw _ f hf

theorem localOp_mem_baseForms (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (k : ℕ)
    {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) : lop 𝒜 w k f ∈ M0 𝒜 := by
  have := (TameTaylorWilesSystems.finIdx _ w m (fun _ => 0) (fun _ => 0) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m k))).1
  exact TameTaylorWilesSystems.TaylorWilesLevels.hkR_mem_Fm_of_good_place 𝒜.Fc 𝒜.Δ hw 𝒜.A.rep.1 (𝒜.A.inv w hw) (𝒜.Fc.iU w hw) (𝒜.Fc.pU w hw) _ hf

theorem iso_mem (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w)
    {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) :
    f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (OE E) (𝒜.ι₀)) (TameTaylorWilesSystems.Kx w m) 1 := by
  have e := TameTaylorWilesSystems.TaylorWilesLevels.algebraicForms_eq_inf_invariants (A := OE E) (ι := 𝒜.ι₀) 𝒜.Fc 𝒜.Δ hw 𝒜.A.rep.1 (𝒜.A.inv w hw)
    (𝒜.Fc.iU w hw) (𝒜.Fc.pU w hw)
  have hf' : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U 𝒜.τ := hf
  rw [e] at hf'
  exact hf'.2

theorem heckeT_mem_baseForms (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (k : ℕ)
    {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) : opT 𝒜 w k f ∈ M0 𝒜 := by
  rw [heckeT_eq_localOp hT 𝒜 hw k hf]; exact localOp_mem_baseForms 𝒜 hw k hf

theorem heckeT_comm_on_baseForms (hS : FramedDeformation.BaseLevelHeckeStatements.T.SphComm) (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (hE : FramedDeformation.BaseLevelHeckeStatements.T.EigComm) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
    {w w' : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (hw' : TameTaylorWilesSystems.Gd D.F D.T w') (k k' : ℕ)
    (hc : k = 1 ∨ k' = 1 ∨ w = w' ∨ TameTaylorWilesSystems.Apart D.F w w') {f : 𝒜.Γ → 𝒜.ι₀ → OE E} (hf : f ∈ M0 𝒜) :
    opT 𝒜 w k (opT 𝒜 w' k' f) = opT 𝒜 w' k' (opT 𝒜 w k f) := by
  rw [heckeT_eq_localOp hT 𝒜 hw' k' hf, heckeT_eq_localOp hT 𝒜 hw k (localOp_mem_baseForms 𝒜 hw' k' hf), heckeT_eq_localOp hT 𝒜 hw k hf,
    heckeT_eq_localOp hT 𝒜 hw' k' (localOp_mem_baseForms 𝒜 hw k hf)]
  rcases hc with rfl | rfl | rfl | hap
  · exact hE l m D.F D.L D.T 𝒜.Γ 𝒜.U 𝒜.Δ 𝒜.Fc E (𝒜.ι₀) 𝒜.τ ι 𝒜.A w w' (uf 𝒜 w) _ hw hw'
      (chosenUniformizer_isUniformizer₂ 𝒜 w) f hf
  · exact (hE l m D.F D.L D.T 𝒜.Γ 𝒜.U 𝒜.Δ 𝒜.Fc E (𝒜.ι₀) 𝒜.τ ι 𝒜.A w' w (uf 𝒜 w') _ hw' hw
      (chosenUniformizer_isUniformizer₂ 𝒜 w') f hf).symm
  · exact hS _ w m (OE E) _ (𝒜.Fc.tr w (OE E) (𝒜.ι₀)) (uf 𝒜 w) k k' (chosenUniformizer_isUniformizer₂ 𝒜 w) f
      (iso_mem 𝒜 hw hf)
  · have h1 := fun x => TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w' (OE E) (𝒜.ι₀)) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w') (TameTaylorWilesSystems.firstS m k')) (𝒜.Fc.tr w (OE E) (𝒜.ι₀) x)
      fun y => (TameTaylorWilesSystems.CommonEigenvectors.tr_comm 𝒜.Fc (OE E) (𝒜.ι₀) hw hw' hap x y).symm
    have h2 := TameTaylorWilesSystems.CommonEigenvectors.doubleCoset_hecke_comm_of_comm (𝒜.Fc.tr w (OE E) (𝒜.ι₀)) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m k)) _ fun x => (h1 x).symm
    exact LinearMap.congr_fun h2 f

def pk {q : ℕ} (Q : TaylorWilesPrimes q) : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m) → TameTaylorWilesSystems.Pl D.L × ℕ :=
  Sum.elim (fun i => (frobeniusPlace i.1, 1)) fun z => (taylorWilesPlace (D := D) Q z.1, z.2.val + 1)

theorem gd_pk_fst (hQ : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart) (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQo : Q.Ok l n D.F D.L D.T)
    (j : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m)) : TameTaylorWilesSystems.Gd D.F D.T (pk Q j).1 := by
  rcases j with i | z
  · obtain ⟨_, h, _⟩ := Classical.choose_spec i.1.2
    exact h.1
  · exact (hQ l E m D q Q n hD hQo z.1).1

theorem pk_snd_eq_one_or_eq_or_apart (hQ : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart) (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQo : Q.Ok l n D.F D.L D.T)
    (j j' : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m)) : (pk Q j).2 = 1 ∨ (pk Q j').2 = 1 ∨ (pk Q j).1 = (pk Q j').1 ∨
      TameTaylorWilesSystems.Apart D.F (pk Q j).1 (pk Q j').1 := by
  rcases j with i | z
  · exact Or.inl rfl
  rcases j' with i' | z'
  · exact Or.inr (Or.inl rfl)
  by_cases h : z.1 = z'.1
  · exact Or.inr (Or.inr (Or.inl (by simp [pk, h])))
  · exact Or.inr (Or.inr (Or.inr ((hQ l E m D q Q n hD hQo z.1).2 z'.1 h)))

def gn (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (hQ : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart) (hD : D.Ok) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} {Q : TaylorWilesPrimes q}
    {n : ℕ} (hQo : Q.Ok l n D.F D.L D.T) (j : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m)) : Module.End (OE E) (M0 𝒜) :=
  (opT 𝒜 (pk Q j).1 (pk Q j).2).restrict fun _ hf => heckeT_mem_baseForms hT 𝒜 (gd_pk_fst hQ hD hQo j) _ hf

section gen
variable (R : Type) {A J : Type} [CommRing R] [Ring A] [Algebra R A] (g : J → A)

abbrev sA : Subalgebra R A := Algebra.adjoin R (Set.range g)

theorem sA_comm (h : ∀ i j, g i * g j = g j * g i) : ∀ a b : sA R g, a * b = b * a := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin R (s := Set.range g) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact fun a b => this.is_comm.comm a b

abbrev sCR (h : ∀ i j, g i * g j = g j * g i) : CommRing (sA R g) :=
  { (sA R g).toRing with mul_comm := sA_comm R g h }

def sG (j : J) : sA R g := ⟨g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
end gen

theorem gn_mul_comm (hS : FramedDeformation.BaseLevelHeckeStatements.T.SphComm) (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (hE : FramedDeformation.BaseLevelHeckeStatements.T.EigComm) (hQ : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart) (hD : D.Ok)
    (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQo : Q.Ok l n D.F D.L D.T) (j j' : PlacesAwayFromTaylorWiles D Q ⊕ (Fin q × Fin m)) :
    gn hT hQ hD 𝒜 hQo j * gn hT hQ hD 𝒜 hQo j' = gn hT hQ hD 𝒜 hQo j' * gn hT hQ hD 𝒜 hQo j :=
  LinearMap.ext fun v => Subtype.ext <|
    heckeT_comm_on_baseForms hS hT hE 𝒜 (gd_pk_fst hQ hD hQo j) (gd_pk_fst hQ hD hQo j') _ _ (pk_snd_eq_one_or_eq_or_apart hQ hD hQo j j') v.2

theorem base (hS : FramedDeformation.BaseLevelHeckeStatements.T.SphComm) (hT : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal) (hE : FramedDeformation.BaseLevelHeckeStatements.T.EigComm) (hQ : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart) : T.BaseEx := by
  intro l _ E m D _ C iw ι wt R' q Q 𝒜 n hD hQo
  letI := sCR (OE E) (gn hT hQ hD 𝒜 hQo) (gn_mul_comm hS hT hE hQ hD 𝒜 hQo)
  exact ⟨{ 𝕋 := sA (OE E) (gn hT hQ hD 𝒜 hQo)
           act := (sA (OE E) (gn hT hQ hD 𝒜 hQo)).val
           e := eval₂Hom ((algebraMap (OE E) (sA (OE E) (gn hT hQ hD 𝒜 hQo))).comp MvPowerSeries.constantCoeff)
             (sG (OE E) (gn hT hQ hD 𝒜 hQo))
           eC := fun a => by simp
           eX := fun i v => by simp [sG, gn, pk]
           eE := fun z v => by simp [sG, gn, pk] }⟩

end FramedDeformation.BaseLevelHeckeProof
end
end
section

open scoped Classical
open IsDedekindDomain NumberField

namespace FramedDeformation.SphericalHeckeComm
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem sphericalHeckeOp_eq_doubleCosetOp (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M) (g : TameTaylorWilesSystems.Gv v a) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 g = FramedDeformation.DoubleCosetRepresentatives₄.DoubleCosetOperator₅ (TameTaylorWilesSystems.Kx v a) ρ g := by
  simp only [TameTaylorWilesSystems.hkR, Pi.one_apply, one_smul]; rfl

theorem inv_fix (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M) {f : M} (hf : f ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.Kx v a) 1) :
    ∀ k ∈ TameTaylorWilesSystems.Kx v a, ρ k f = f := by
  intro k hk
  have h1 := (Submodule.mem_iInf _).1 hf k
  have h2 := (Submodule.mem_iInf _).1 h1 hk
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
  simpa using h2

theorem maximalCompact_eq_parahoric_zero : TameTaylorWilesSystems.Kx v a = TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v fun _ => 0 := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _

theorem sph_comm (ρ : Representation A (TameTaylorWilesSystems.Gv v a) M) (g h : TameTaylorWilesSystems.Gv v a) {f : M}
    (hf : f ∈ TameTaylorWilesSystems.Iso ρ (TameTaylorWilesSystems.Kx v a) 1) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 g (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 h f) =
      TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 h (TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx v a) (TameTaylorWilesSystems.Kx v a) 1 g f) := by
  simp only [sphericalHeckeOp_eq_doubleCosetOp]
  have : Finite (TameTaylorWilesSystems.Kx v a ⧸ FramedDeformation.DoubleCosetRepresentatives₄.interConjSubgroupOf (TameTaylorWilesSystems.Kx v a) g) := TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ g
  have : Finite (TameTaylorWilesSystems.Kx v a ⧸ FramedDeformation.DoubleCosetRepresentatives₄.interConjSubgroupOf (TameTaylorWilesSystems.Kx v a) h) := TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ h
  have hK : ∀ k ∈ TameTaylorWilesSystems.Kx v a, FramedDeformation.DoubleCosetTranspose.trG k ∈ TameTaylorWilesSystems.Kx v a := by
    intro k hk; rw [maximalCompact_eq_parahoric_zero] at hk ⊢; exact FramedDeformation.DoubleCosetTranspose.glTranspose_mem hk
  have hD : ∀ x, FramedDeformation.DoubleCosetTranspose.trG x ∈ FramedDeformation.DoubleCosetRepresentatives₄.DoubleCosetSet₂ (TameTaylorWilesSystems.Kx v a) x := by
    intro x; rw [maximalCompact_eq_parahoric_zero]; exact FramedDeformation.DoubleCosetTranspose.glTranspose_mem_doubleCoset x
  exact FramedDeformation.AntiAutomorphismHeckeCommutation.heckeOperator_comm_of_fixed FramedDeformation.DoubleCosetTranspose.trG ρ FramedDeformation.DoubleCosetTranspose.glTranspose_mul FramedDeformation.DoubleCosetTranspose.glTranspose_glTranspose hK hD (inv_fix ρ hf)

end
end FramedDeformation.SphericalHeckeComm

theorem FramedDeformation.SphericalHeckeComm.sphComm_holds : FramedDeformation.BaseLevelHeckeStatements.T.SphComm := by
  intro K _ _ v a A M _ _ _ ρ ϖ k k' _ f hf
  exact FramedDeformation.SphericalHeckeComm.sph_comm ρ _ _ hf

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain

noncomputable section
namespace FramedDeformation.GlobalHeckeEqLocal

section
variable {Γ : Type} [Group Γ]
theorem mem_cap_iff₃ {V W : Subgroup Γ} {g : Γ} {x : V} : x ∈ TameTaylorWilesSystems.cap V W g ↔ g⁻¹ * x * g ∈ W := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa [mul_assoc] using hy, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
end

variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (Fc : TameTaylorWilesSystems.Fac F L T a Γ U) {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w)
include hw

theorem p_rest {u : Γ} : Fc.p w ((Fc.i w (Fc.p w u))⁻¹ * u) = 1 := by
  rw [map_mul, map_inv, Fc.pi w hw, inv_mul_cancel]

theorem i_mem {k : TameTaylorWilesSystems.Gv w a} (hk : k ∈ TameTaylorWilesSystems.Kx w a) : Fc.i w k ∈ U := Fc.iU w hw k hk

theorem i_cap (d k : TameTaylorWilesSystems.Gv w a) : (Fc.i w d)⁻¹ * Fc.i w k * Fc.i w d ∈ U ↔ d⁻¹ * k * d ∈ TameTaylorWilesSystems.Kx w a := by
  rw [← map_inv, ← map_mul, ← map_mul]
  refine ⟨fun h => ?_, fun h => Fc.iU w hw _ h⟩
  have := Fc.pU w hw _ h
  rwa [Fc.pi w hw] at this

theorem ker_cap {u : Γ} (hu : u ∈ U) (h1 : Fc.p w u = 1) (d : TameTaylorWilesSystems.Gv w a) :
    (Fc.i w d)⁻¹ * u * Fc.i w d ∈ U := by
  rw [mul_assoc, (Fc.cm w hw u d h1).eq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hu

section forms
variable {Δ : Subgroup Γ} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A}
  (hrep : TameTaylorWilesSystems.RepOn U τ) (hinv : ∀ g h, τ (g * Fc.i w h) = τ g) {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)
include hrep hinv hf

theorem f_inv {h : TameTaylorWilesSystems.Gv w a} (hh : h ∈ TameTaylorWilesSystems.Kx w a) (y : Γ) : f (y * Fc.i w h) = f y := by
  have e := hf.2 _ (Fc.iU w hw h hh) y
  have t : τ (Fc.i w h) = 1 := by rw [← one_mul (Fc.i w h), hinv, hrep.1]
  rwa [t, Matrix.one_mulVec] at e

theorem sh_eq {u : Γ} (hu : u ∈ U) (d : TameTaylorWilesSystems.Gv w a) :
    TameTaylorWilesSystems.sh τ u (Fc.i w d) f = Fc.tr w A ι (Fc.p w u * d) f := by
  have hu'' : (Fc.i w (Fc.p w u))⁻¹ * u ∈ U :=
    U.mul_mem (U.inv_mem (Fc.iU w hw _ (Fc.pU w hw u hu))) hu
  have hc : ∀ h, Commute ((Fc.i w (Fc.p w u))⁻¹ * u) (Fc.i w h) := fun h => Fc.cm w hw _ h (p_rest Fc hw)
  have hu_eq : u = Fc.i w (Fc.p w u) * ((Fc.i w (Fc.p w u))⁻¹ * u) := by group
  funext x
  show τ u *ᵥ f (x * u * Fc.i w d) = f (x * Fc.i w (Fc.p w u * d))
  have e1 : τ u = τ ((Fc.i w (Fc.p w u))⁻¹ * u) := by
    conv_lhs => rw [hu_eq, ← (hc (Fc.p w u)).eq]
    exact hinv _ _
  have e2 : x * u * Fc.i w d = (x * Fc.i w (Fc.p w u * d)) * ((Fc.i w (Fc.p w u))⁻¹ * u) := by
    have key : ∀ (k : TameTaylorWilesSystems.Gv w a) (v y : Γ), y = Fc.i w k * v → Commute v (Fc.i w d) →
        x * y * Fc.i w d = x * Fc.i w (k * d) * v := by
      rintro k v y rfl hv
      rw [map_mul]; simp only [mul_assoc]; rw [hv.eq]
    exact key _ _ _ hu_eq (hc d)
  rw [e1, e2]
  exact hf.2 _ hu'' _
end forms

section cosets
variable (d : TameTaylorWilesSystems.Gv w a)

def localToGlobalCosetMap₂ : TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) d → U ⧸ TameTaylorWilesSystems.cap U U (Fc.i w d) :=
  fun c => QuotientGroup.mk ⟨Fc.i w (c.out : TameTaylorWilesSystems.Gv w a), Fc.iU w hw _ c.out.2⟩

theorem rel (x y : TameTaylorWilesSystems.Kx w a) : ((⟨Fc.i w x, Fc.iU w hw _ x.2⟩ : U)⁻¹ * ⟨Fc.i w y, Fc.iU w hw _ y.2⟩ ∈
    TameTaylorWilesSystems.cap U U (Fc.i w d)) ↔ x⁻¹ * y ∈ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) d := by
  rw [mem_cap_iff₃, mem_cap_iff₃]
  have := i_cap Fc hw d ((x : TameTaylorWilesSystems.Gv w a)⁻¹ * y)
  simpa [map_mul, map_inv, mul_assoc] using this

theorem localToGlobalCosetMap_mk_spherical (x : TameTaylorWilesSystems.Kx w a) : localToGlobalCosetMap₂ Fc hw d (QuotientGroup.mk x) = QuotientGroup.mk ⟨Fc.i w x, Fc.iU w hw _ x.2⟩ :=
  QuotientGroup.eq.mpr ((rel Fc hw d _ _).mpr (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x))))

theorem localToGlobalCosetMap_bijective_spherical : Function.Bijective (localToGlobalCosetMap₂ Fc hw d) := by
  refine ⟨fun c1 c2 h => ?_, fun c' => ?_⟩
  · rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.mpr ((rel Fc hw d _ _).mp (QuotientGroup.eq.mp h))
  · induction c' using QuotientGroup.induction_on with
    | H u =>
      refine ⟨QuotientGroup.mk ⟨Fc.p w u, Fc.pU w hw _ u.2⟩, ?_⟩
      rw [localToGlobalCosetMap_mk_spherical]
      refine QuotientGroup.eq.mpr ?_
      rw [mem_cap_iff₃]
      have hu'' : (Fc.i w (Fc.p w u))⁻¹ * u ∈ U :=
        U.mul_mem (U.inv_mem (Fc.iU w hw _ (Fc.pU w hw u u.2))) u.2
      simpa using ker_cap Fc hw hu'' (p_rest Fc hw) d
end cosets

section main
variable {Δ : Subgroup Γ} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] {τ : Γ → Matrix ι ι A}
  (hrep : TameTaylorWilesSystems.RepOn U τ) (hinv : ∀ g h, τ (g * Fc.i w h) = τ g) {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ)
include hrep hinv hf

theorem tr_congr {d k : TameTaylorWilesSystems.Gv w a} {u : Γ} (h : (Fc.i w d)⁻¹ * ((Fc.i w k)⁻¹ * u) * Fc.i w d ∈ U) :
    Fc.tr w A ι (Fc.p w u * d) f = Fc.tr w A ι (k * d) f := by
  have hm := Fc.pU w hw _ h
  simp only [map_mul, map_inv, Fc.pi w hw] at hm
  funext x
  show f (x * Fc.i w (Fc.p w u * d)) = f (x * Fc.i w (k * d))
  have e : Fc.p w u * d = (k * d) * (d⁻¹ * (k⁻¹ * Fc.p w u) * d) := by group
  rw [e, map_mul, ← mul_assoc, f_inv Fc hw hrep hinv hf hm]

theorem hk_eq (d : TameTaylorWilesSystems.Gv w a) :
    TameTaylorWilesSystems.hk U U τ (Fc.i w d) f = TameTaylorWilesSystems.hkR (Fc.tr w A ι) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 d f := by
  have hfin : Finite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) d) :=
    (TameTaylorWilesSystems.finIdx _ w a (fun _ => 0) (fun _ => 0) d).1
  let e := Equiv.ofBijective _ (localToGlobalCosetMap_bijective_spherical Fc hw d)
  have := Fintype.ofFinite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) d)
  have : Finite (U ⧸ TameTaylorWilesSystems.cap U U (Fc.i w d)) := Finite.of_equiv _ e
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U (Fc.i w d))
  simp only [TameTaylorWilesSystems.hk, TameTaylorWilesSystems.hkR]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.one_apply, one_smul]
  rw [sh_eq Fc hw hrep hinv hf (e c).out.2 d]
  apply tr_congr Fc hw hrep hinv hf
  have h1 : (QuotientGroup.mk (e c).out : U ⧸ TameTaylorWilesSystems.cap U U (Fc.i w d)) =
      QuotientGroup.mk ⟨Fc.i w (c.out : TameTaylorWilesSystems.Gv w a), Fc.iU w hw _ c.out.2⟩ := QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1.symm
  rw [mem_cap_iff₃] at h2
  simpa [mul_assoc] using h2
end main
end FramedDeformation.GlobalHeckeEqLocal

theorem FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds : FramedDeformation.BaseLevelHeckeStatements.T.HeckeOperatorGlobalEqLocal := by
  intro F L _ T a Γ _ U Fc Δ A ι _ _ _ τ hrep hinv w hw d f hf
  exact FramedDeformation.GlobalHeckeEqLocal.hk_eq Fc hw hrep (hinv w hw) hf d
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.FormsSpanHeckeComm

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} {Fc : TameTaylorWilesSystems.Fac F L T m Γ U} {E : Cf l} {ι : Type} [Fintype ι]
  [DecidableEq ι] {τ : Γ → Matrix ι ι (OE E)} {ι₁ : Ql l ≃+* ℂ}

theorem pushforward_subtype_mem_forms {f : Γ → ι → OE E} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ) :
    TameTaylorWilesSystems.pf ((OE E).subtype) f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · funext i; simp [TameTaylorWilesSystems.pf, hf.1 δ hδ x]
  · have e := hf.2 u hu x
    funext i
    show ((τ u).map (OE E).subtype *ᵥ ((OE E).subtype ∘ f (x * u))) i = (OE E).subtype (f x i)
    rw [← RingHom.map_mulVec, e]

theorem span_forms₂ (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) :
    TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) ≤
      ⨆ x, S.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) := by
  have h := S.span ∅ (fun _ _ => 0) (fun _ _ _ => 1) ⟨fun w hw => absurd hw (Finset.notMem_empty w),
    fun w hw => absurd hw (Finset.notMem_empty w)⟩
  have e : Fc.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) ∅ (fun _ _ => 0) (fun _ _ _ => 1) =
      TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) := by
    simp [TameTaylorWilesSystems.Fac.S, TameTaylorWilesSystems.Fac.lev]
  rwa [e] at h

end
section
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} {Fc : TameTaylorWilesSystems.Fac F L T m Γ U} {E : Cf l} {ι : Type} [Fintype ι]
  [DecidableEq ι] {τ : Γ → Matrix ι ι (OE E)}

theorem finite_maximalCompact_quotient_cap (w : TameTaylorWilesSystems.Pl L) (g : TameTaylorWilesSystems.Gv w m) : Finite (TameTaylorWilesSystems.Kx w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) g) :=
  (TameTaylorWilesSystems.finIdx _ w m (fun _ => 0) (fun _ => 0) g).1

theorem tau_one (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) :
    (fun g => (τ g).map ((↑) : OE E → Ql l)) 1 = 1 := by
  show (τ 1).map _ = 1
  rw [S.rep.1]; simp

theorem tau_inv (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w) (g : Γ) (h : TameTaylorWilesSystems.Gv w m) :
    (fun g => (τ g).map ((↑) : OE E → Ql l)) (g * Fc.i w h) = (fun g => (τ g).map ((↑) : OE E → Ql l)) g := by
  show (τ (g * Fc.i w h)).map _ = (τ g).map _
  rw [S.inv w hw g h]

theorem forms_le_isotypic (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w) :
    TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) ≤ TameTaylorWilesSystems.Iso (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) 1 := by
  intro f hf
  rw [TameTaylorWilesSystems.TaylorWilesLevels.algebraicForms_eq_inf_invariants Fc Δ hw (tau_one S) (tau_inv S hw) (Fc.iU w hw) (Fc.pU w hw)] at hf
  exact hf.2

theorem hk_mem (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w) (g : TameTaylorWilesSystems.Gv w m)
    {f : Γ → ι → Ql l} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l))) :
    TameTaylorWilesSystems.hkR (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 g f ∈
      TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l)) := by
  have := finite_maximalCompact_quotient_cap w g
  exact TameTaylorWilesSystems.TaylorWilesLevels.hkR_mem_Fm_of_good_place Fc Δ hw (tau_one S) (tau_inv S hw) (Fc.iU w hw) (Fc.pU w hw) g hf

theorem comm_x (S : FramedDeformation.DefiniteUnitaryForms.DefiniteAutomorphicSystem (l := l) Fc Δ E τ ι₁) {w w' : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w)
    (hw' : TameTaylorWilesSystems.Gd F T w') (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (g : TameTaylorWilesSystems.Gv w' m) (hϖ : TameTaylorWilesSystems.Unif ϖ) (x : S.X) {f : Γ → ι → Ql l}
    (hf : f ∈ S.V x ⊓ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map ((↑) : OE E → Ql l))) :
    TameTaylorWilesSystems.hkR (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1))
      (TameTaylorWilesSystems.hkR (Fc.tr w' (Ql l) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g f) =
    TameTaylorWilesSystems.hkR (Fc.tr w' (Ql l) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g
      (TameTaylorWilesSystems.hkR (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1)) f) := by
  have := finite_maximalCompact_quotient_cap w' g
  have h1 : f ∈ S.V x ⊓ TameTaylorWilesSystems.Iso (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) 1 := ⟨hf.1, forms_le_isotypic S hw hf.2⟩
  have h2 : TameTaylorWilesSystems.hkR (Fc.tr w' (Ql l) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g f ∈
      S.V x ⊓ TameTaylorWilesSystems.Iso (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) 1 :=
    ⟨TameTaylorWilesSystems.HeckeOperatorCongruence.heckeOp_mem_invariantSubmodule _ 1 g (S.V x) (fun h y hy => S.stab x w' hw' h y hy) hf.1,
      forms_le_isotypic S hw (hk_mem S hw' g hf.2)⟩
  by_cases hne : S.V x ⊓ TameTaylorWilesSystems.Iso (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) 1 = ⊥
  · rw [hne] at h1
    rw [(Submodule.mem_bot _).1 h1]
    simp only [map_zero]
  · obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w
    have := hP.1
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P
    have hs := (S.sph x w P hw hP hne).2 ϖ φ hϖ hφ
    rw [hs _ h2, hs _ h1, map_smul]
end

end FramedDeformation.FormsSpanHeckeComm
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.EigenformHeckeComm
open FramedDeformation.DefiniteUnitaryForms

theorem eigComm_holds : FramedDeformation.BaseLevelHeckeStatements.T.EigComm := by
  intro l _ m F L _ T Γ _ U Δ Fc E ι _ _ τ ι₁ S w w' ϖ g hw hw' hϖ f hf
  have := FramedDeformation.FormsSpanHeckeComm.finite_maximalCompact_quotient_cap w' g
  have := FramedDeformation.FormsSpanHeckeComm.finite_maximalCompact_quotient_cap w (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1))
  apply TameTaylorWilesSystems.IntegralEigenvalues₂.mapCoeff_injective₂ (φ := (OE E).subtype) Subtype.val_injective
  rw [TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character, TameTaylorWilesSystems.HeckeOperatorCongruence.mapCoeff_heckeOperator_character]
  have e1 : ∀ (v : TameTaylorWilesSystems.Pl L), (fun h => (OE E).subtype ((1 : TameTaylorWilesSystems.Gv v m → OE E) h)) = 1 := fun v => by
    funext h; simp
  rw [e1 w, e1 w']
  have hmem := FramedDeformation.FormsSpanHeckeComm.span_forms₂ S (FramedDeformation.FormsSpanHeckeComm.pushforward_subtype_mem_forms hf)
  generalize TameTaylorWilesSystems.pf (⇑(OE E).subtype) f = F0 at hmem ⊢
  refine Submodule.iSup_induction _ (motive := fun F1 =>
    TameTaylorWilesSystems.hkR (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1))
      (TameTaylorWilesSystems.hkR (Fc.tr w' (Ql l) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g F1) =
    TameTaylorWilesSystems.hkR (Fc.tr w' (Ql l) ι) (TameTaylorWilesSystems.Kx w' m) (TameTaylorWilesSystems.Kx w' m) 1 g
      (TameTaylorWilesSystems.hkR (Fc.tr w (Ql l) ι) (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m 1)) F1)) hmem ?_ ?_ ?_
  · intro x y hy
    exact FramedDeformation.FormsSpanHeckeComm.comm_x S hw hw' ϖ g hϖ x hy
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]

end FramedDeformation.EigenformHeckeComm

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TaylorWilesDatumGood

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem exists_gal_smul_prime_of_liesOver {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := exists_gal_smul_prime_of_liesOver hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem apart_place_of_ne {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := exists_gal_smul_prime_of_liesOver hQ hP
  obtain ⟨g', hg', rfl⟩ := exists_gal_smul_prime_of_liesOver hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))
end
end FramedDeformation.TaylorWilesDatumGood

theorem FramedDeformation.TaylorWilesDatumGood.qGood_holds : FramedDeformation.BaseLevelHeckeStatements.T.TaylorWilesPlacesGoodApart := by
  intro l _ E m D _ q Q n hD hQ i
  exact ⟨FramedDeformation.TaylorWilesDatumGood.goodPlace_wQ hD hQ i, fun j hij => FramedDeformation.TaylorWilesDatumGood.apart_place_of_ne hD hQ hij⟩
end
end
section
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison WeilDeligneTheory
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements

noncomputable section
namespace FramedDeformation.LevelPlaceValuation

lemma val_ne {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {a : TameTaylorWilesSystems.Fv w} {z : ℤ} (h : Valued.v a = WithZero.exp z) :
    a ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact WithZero.exp_ne_zero h.symm

end FramedDeformation.LevelPlaceValuation

namespace FramedDeformation.LevelCoinductionStatements
open FramedDeformation.PlaceInertiaFrobeniusLemmas FramedDeformation.LocalGenericFactor FramedDeformation.LevelPlaceValuation

theorem twEx_holds : T.TwEx := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hDec i
  have hP : (Q.P i).IsMaximal := hQ.max i
  have hF : FiniteDimensional ℚ D.F := hD.cm.tr.1
  have hov : TameTaylorWilesSystems.Ov (taylorWilesPlace (D := D) Q i) (Q.P i) := liesOver_epsilon_place hP
  have hsplit := hQ.split i
  obtain ⟨hφL, hqq⟩ := frob_up hD.cm.le (fun g hg => (hsplit hg).1) (hQ.frob i)
  have hl : (l : Zb) ∉ Q.P i := hD.ell _ hP (hQ.out i)
  have hτI : Q.τ i ∈ LocalInertiaGroup D.L (Q.P i) := ⟨(hQ.tame i).1.1, hD.cm.unr _ hP (hQ.tame i).1⟩
  have vφ := unif_rc ClassFieldsTheory.classFieldTheory_of_reciprocity hov hφL
  have vτ := unit_rc ClassFieldsTheory.classFieldTheory_of_reciprocity hov hτI
  have eφ : ((pQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) =
      TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.φ i)⁻¹ := by
    unfold pQ; rw [dif_neg (val_ne vφ), Units.val_mk0]
  have eτ : ((uQ (D := D) Q i : (TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i))ˣ) : TameTaylorWilesSystems.Fv (taylorWilesPlace (D := D) Q i)) =
      TameTaylorWilesSystems.rc (taylorWilesPlace (D := D) Q i) (Q.P i) (Q.τ i) := by
    unfold uQ; rw [dif_neg (val_ne (z := 0) (by rw [vτ, WithZero.exp_zero])), Units.val_mk0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Valued.v _ = _
    rw [eφ]; exact vφ
  · have h1 := dvd_residueCard_sub_one_of_frobenius_mem (k := D.L) (N := l ^ (n + 2)) (pow_notMem hl (n + 2)) hφL
      (hsplit (frob_loc (hQ.frob i))).2
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← hov.2]
    exact dvd_trans (pow_dvd_pow l (by omega)) h1
  · rw [eτ]; exact vτ
  · intro y hy
    exact gen ClassFieldsTheory.classFieldTheory_of_reciprocity hov hD.cm.le (hD.cm.unr _ hP) (Fact.out : l.Prime).pos (hQ.tame i) _ eτ y hy

end FramedDeformation.LevelCoinductionStatements

end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.LevelHeckeStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def hkI (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) {A : Type} [CommRing A] (σ : OE E →+* A)
    (i : PlacesAwayFromTaylorWiles D Q) : Module.End A (𝒜.Γ → 𝒜.ι₀ → A) :=
  TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ)
    (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)))

namespace T
def HeckePreservesLevelForms : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (A : Type) [CommRing A] (σ : OE E →+* A) (i : PlacesAwayFromTaylorWiles D Q), ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ, hkI 𝒜 Q σ i f ∈ FormsOfLevelOverRing 𝒜 Q σ
def HeckeCommutesOnLevelForms : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (A : Type) [CommRing A] (σ : OE E →+* A) (i j : PlacesAwayFromTaylorWiles D Q), ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ,
    hkI 𝒜 Q σ i (hkI 𝒜 Q σ j f) = hkI 𝒜 Q σ j (hkI 𝒜 Q σ i f)
end T
end FramedDeformation.LevelHeckeStatements
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LevelPlacesApart

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem prime_conj_of_liesOver_taylorWilesPlace {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := prime_conj_of_liesOver_taylorWilesPlace hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem taylorWilesPlace_apart_of_ne {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := prime_conj_of_liesOver_taylorWilesPlace hQ hP
  obtain ⟨g', hg', rfl⟩ := prime_conj_of_liesOver_taylorWilesPlace hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))
end
end FramedDeformation.LevelPlacesApart

end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.LevelTranslationCommutation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem comm_finsum {M α : Type} [Semiring M] (a : M) (f : α → M) (h : ∀ x, Commute a (f x)) :
    Commute a (∑ᶠ x, f x) := by
  by_cases hs : (Function.support f).Finite
  · rw [finsum_eq_sum f hs]; exact Commute.sum_right _ _ _ fun x _ => h x
  · rw [finsum_of_infinite_support hs]; exact Commute.zero_right a

def trF {Γ ι A : Type} [Group Γ] [CommRing A] (y : Γ) : Module.End A (Γ → ι → A) where
  toFun f x := f (x * y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem commute_translate_shift {Γ ι A : Type} [Group Γ] [CommRing A] [Fintype ι] (τ : Γ → Matrix ι ι A) {y u g : Γ}
    (hu : Commute y u) (hg : Commute y g) : Commute (trF (ι := ι) (A := A) y) (TameTaylorWilesSystems.sh τ u g) := by
  refine LinearMap.ext fun f => funext fun x => ?_
  show TameTaylorWilesSystems.sh τ u g f (x * y) = τ u *ᵥ f (x * u * g * y)
  show τ u *ᵥ f (x * y * u * g) = τ u *ᵥ f (x * u * g * y)
  rw [mul_assoc x y u, hu.eq, ← mul_assoc, mul_assoc (x * u) y g, hg.eq, ← mul_assoc]

theorem commute_translate_hecke {Γ ι A : Type} [Group Γ] [CommRing A] [Fintype ι] (τ : Γ → Matrix ι ι A) (V : Subgroup Γ)
    {y g : Γ} (hu : ∀ u ∈ V, Commute y u) (hg : Commute y g) :
    Commute (trF (ι := ι) (A := A) y) (TameTaylorWilesSystems.hk V V τ g) :=
  comm_finsum _ _ fun c => commute_translate_shift τ (hu _ (c.out : V).2) hg

theorem goodPlace_plc {q : ℕ} {Q : TaylorWilesPrimes q} (i : PlacesAwayFromTaylorWiles D Q) : TameTaylorWilesSystems.Gd D.F D.T (frobeniusPlace i.1) := by
  obtain ⟨_, h, _⟩ := Classical.choose_spec i.1.2
  exact h.1

section
variable (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
include hD hQ

theorem goodPlace_wQ (k : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q k) := FramedDeformation.LevelPlacesApart.goodPlace_wQ hD hQ k

theorem wQ_comm_of_ne {k k' : Fin q} (h : k ≠ k') (x : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q k) m) (y : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q k') m) :
    Commute (𝒜.Fc.i _ x) (𝒜.Fc.i _ y) :=
  𝒜.Fc.cm _ (goodPlace_wQ hD hQ k') _ y
    (𝒜.Fc.po _ _ (goodPlace_wQ hD hQ k) (goodPlace_wQ hD hQ k') (FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h) x)

def prH : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m →* 𝒜.Γ :=
  MonoidHom.noncommPiCoprod (fun k => 𝒜.Fc.i (taylorWilesPlace (D := D) Q k)) fun _ _ h x y => wQ_comm_of_ne hD hQ 𝒜 h x y

theorem prH_eq (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : prH hD hQ 𝒜 g = prI 𝒜 Q g := by
  show Finset.univ.noncommProd (fun k => 𝒜.Fc.i (taylorWilesPlace (D := D) Q k) (g k))
    (fun _ _ _ _ h => wQ_comm_of_ne hD hQ 𝒜 h _ _) = _
  unfold Finset.noncommProd
  simp only [Fin.univ_val_map, Multiset.noncommProd_coe, prI]

theorem levelAuxMap_mul (g h : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : prI 𝒜 Q (g * h) = prI 𝒜 Q g * prI 𝒜 Q h := by
  rw [← prH_eq hD hQ, ← prH_eq hD hQ, ← prH_eq hD hQ, map_mul]

theorem levelAuxMap_one : prI 𝒜 Q (1 : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) = 1 := by
  rw [← prH_eq hD hQ, map_one]

theorem projector_commU (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) {u : 𝒜.Γ} (hu : u ∈ Ulv 𝒜 Q) : Commute (prI 𝒜 Q g) u := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  have h1 : 𝒜.Fc.p (taylorWilesPlace (D := D) Q k) u = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 hu.2 k)
  exact (𝒜.Fc.cm _ (goodPlace_wQ hD hQ k) u (g k) h1).symm

theorem heckePlace_apart_taylorWilesPlace (i : PlacesAwayFromTaylorWiles D Q) (k : Fin q) : TameTaylorWilesSystems.Apart D.F (frobeniusPlace i.1) (taylorWilesPlace (D := D) Q k) :=
  fun P P' o o' => TameTaylorWilesSystems.TaylorWilesLevels.apart_of hD.cm.le o (FramedDeformation.LevelPlacesApart.liesOver_wQ hQ k) (i.2 k P o) P P' o o'

theorem projector_commI (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (i : PlacesAwayFromTaylorWiles D Q) (d : TameTaylorWilesSystems.Gv (frobeniusPlace i.1) m) :
    Commute (prI 𝒜 Q g) (𝒜.Fc.i (frobeniusPlace i.1) d) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact (𝒜.Fc.cm _ (goodPlace_wQ hD hQ k) _ (g k)
    (𝒜.Fc.po _ _ (goodPlace_plc i) (goodPlace_wQ hD hQ k) (heckePlace_apart_taylorWilesPlace hD hQ i k) d)).symm
end

theorem translate_mem_forms_of_commute {Γ ι A : Type} [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι] {Δ V : Subgroup Γ}
    {τ : Γ → Matrix ι ι A} {y : Γ} (hc : ∀ u ∈ V, Commute y u) {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ) :
    trF y f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · show f (δ * x * y) = f (x * y)
    rw [mul_assoc, hf.1 δ hδ]
  · show τ u *ᵥ f (x * u * y) = f (x * y)
    rw [mul_assoc, ← (hc u hu).eq, ← mul_assoc]
    exact hf.2 u hu _
end FramedDeformation.LevelTranslationCommutation
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.LevelHeckeAlgebra
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements FramedDeformation.LevelTranslationCommutation

section gen
variable (R : Type) {A J : Type} [CommRing R] [Ring A] [Algebra R A] (g : J → A)

abbrev sA : Subalgebra R A := Algebra.adjoin R (Set.range g)

theorem sA_comm (h : ∀ i j, g i * g j = g j * g i) : ∀ a b : sA R g, a * b = b * a := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin R (s := Set.range g) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  exact fun a b => this.is_comm.comm a b

abbrev sCR (h : ∀ i j, g i * g j = g j * g i) : CommRing (sA R g) :=
  { (sA R g).toRing with mul_comm := sA_comm R g h }

def sG (j : J) : sA R g := ⟨g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
end gen

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}
  (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
  {A : Type} [CommRing A] (σ : OE E →+* A)

def gI (hM : ∀ i, ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ, hkI 𝒜 Q σ i f ∈ FormsOfLevelOverRing 𝒜 Q σ) (i : PlacesAwayFromTaylorWiles D Q) : Module.End A (FormsOfLevelOverRing 𝒜 Q σ) :=
  (hkI 𝒜 Q σ i).restrict (hM i)

def rE (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : Module.End A (FormsOfLevelOverRing 𝒜 Q σ) :=
  (trF (prI 𝒜 Q g)).restrict fun _ hf => translate_mem_forms_of_commute (fun _ hu => projector_commU hD hQ 𝒜 g hu) hf

def rR : Representation A (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (FormsOfLevelOverRing 𝒜 Q σ) where
  toFun := rE hD hQ 𝒜 σ
  map_one' := LinearMap.ext fun v => Subtype.ext <| funext fun x => by
    show (v : 𝒜.Γ → 𝒜.ι₀ → A) (x * prI 𝒜 Q 1) = (v : 𝒜.Γ → 𝒜.ι₀ → A) x
    rw [levelAuxMap_one hD hQ 𝒜, mul_one]
  map_mul' g h := LinearMap.ext fun v => Subtype.ext <| funext fun x => by
    show (v : 𝒜.Γ → 𝒜.ι₀ → A) (x * prI 𝒜 Q (g * h)) = (v : 𝒜.Γ → 𝒜.ι₀ → A) (x * prI 𝒜 Q g * prI 𝒜 Q h)
    rw [levelAuxMap_mul hD hQ 𝒜, mul_assoc]

theorem rE_gI (hM : ∀ i, ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ, hkI 𝒜 Q σ i f ∈ FormsOfLevelOverRing 𝒜 Q σ) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (i : PlacesAwayFromTaylorWiles D Q) :
    Commute (rE hD hQ 𝒜 σ g) (gI 𝒜 σ hM i) :=
  LinearMap.ext fun v => Subtype.ext <| LinearMap.congr_fun
    (commute_translate_hecke _ (Ulv 𝒜 Q) (fun _ hu => projector_commU hD hQ 𝒜 g hu) (projector_commI hD hQ 𝒜 g i _)).eq (v : 𝒜.Γ → 𝒜.ι₀ → A)

def nd (hM : ∀ i, ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ, hkI 𝒜 Q σ i f ∈ FormsOfLevelOverRing 𝒜 Q σ)
    (hC : ∀ i j, gI 𝒜 σ hM i * gI 𝒜 σ hM j = gI 𝒜 σ hM j * gI 𝒜 σ hM i) : HeckeTranslationModule 𝒜 Q A σ :=
  letI := sCR A (gI 𝒜 σ hM) hC
  { act := (sA A (gI 𝒜 σ hM)).val.comp (MvPolynomial.aeval (sG A (gI 𝒜 σ hM)))
    eX := fun i v => by simp [sG, gI, hkI]
    ρ := rR hD hQ 𝒜 σ
    eρ := fun g v x => rfl
    lin := fun g p v => by
      have hm : ((sA A (gI 𝒜 σ hM)).val.comp (MvPolynomial.aeval (sG A (gI 𝒜 σ hM))) p) ∈
          Subalgebra.centralizer A {rE hD hQ 𝒜 σ g} := by
        refine Algebra.adjoin_le ?_ (Subtype.prop _)
        rintro _ ⟨i, rfl⟩
        exact (Subalgebra.mem_centralizer_iff A).2 fun y hy => by
          rw [Set.mem_singleton_iff.1 hy]; exact (rE_gI hD hQ 𝒜 σ hM g i).eq
      exact LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff A).1 hm _ rfl) v }
end FramedDeformation.LevelHeckeAlgebra
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.LevelHeckePreservation
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements

theorem heckePreservesLevelForms_holds : T.HeckePreservesLevelForms := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hdec A _ σ i f hf
  have hw := FramedDeformation.LevelTranslationCommutation.goodPlace_plc i
  have hL : FramedDeformation.LocalFactorTranslation.LocalLevelFactor (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.p (frobeniusPlace i.1)) (Ulv 𝒜 Q) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) :=
    { pi := 𝒜.Fc.pi _ hw
      cm := 𝒜.Fc.cm _ hw
      iK := fun k hk => ⟨𝒜.Fc.iU _ hw k hk, Subgroup.mem_iInf.2 fun k' => MonoidHom.mem_ker.2
        (𝒜.Fc.po _ _ hw (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ k') (FramedDeformation.LevelTranslationCommutation.heckePlace_apart_taylorWilesPlace hD hQ i k') k)⟩
      pK := fun u hu => 𝒜.Fc.pU _ hw u hu.1 }
  have hrep : TameTaylorWilesSystems.RepOn (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) :=
    ⟨by simp [𝒜.A.rep.1], fun a ha b hb => by simp only [𝒜.A.rep.2 a ha.1 b hb.1, Matrix.map_mul]⟩
  have hinv : ∀ g h, (fun g => (𝒜.τ g).map σ) (g * 𝒜.Fc.i (frobeniusPlace i.1) h) = (fun g => (𝒜.τ g).map σ) g :=
    fun g h => by simp only [𝒜.A.inv _ hw g h]
  haveI : Finite (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m)
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) :=
    (TameTaylorWilesSystems.finIdx _ (frobeniusPlace i.1) m (fun _ => 0) (fun _ => 0) _).1
  exact FramedDeformation.LocalFactorHecke.hk_local_mem_Fm hL hrep hinv hf _
end FramedDeformation.LevelHeckePreservation
end
end
section

theorem FramedDeformation.LevelCoinductionStatements.nDatEx_holds (hC : FramedDeformation.LevelHeckeStatements.T.HeckeCommutesOnLevelForms) : FramedDeformation.LevelCoinductionStatements.T.NDatEx := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hdec A _ σ
  have hM := fun i f hf => FramedDeformation.LevelHeckePreservation.heckePreservesLevelForms_holds l E m D C iw ι wt R' q Q n 𝒜 hD hQ hdec A σ i f hf
  exact ⟨FramedDeformation.LevelHeckeAlgebra.nd hD hQ 𝒜 σ hM fun i j => LinearMap.ext fun v => Subtype.ext
    (hC l E m D C iw ι wt R' q Q n 𝒜 hD hQ hdec A σ i j v v.2)⟩

end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.LevelPlacesGood

theorem same_symm {k : Fld} {P P' : Ideal Zb} (h : Same k P P') : Same k P' P := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g⁻¹, (Gal k).inv_mem hg, by rw [smul_smul, inv_mul_cancel, one_smul]⟩

theorem same_trans {k : Fld} {P P' P'' : Ideal Zb} (h : Same k P P') (h' : Same k P' P'') : Same k P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, (Gal k).mul_mem hg' hg, by rw [smul_smul]⟩

theorem same_mono {k k' : Fld} (hk : Gal k' ≤ Gal k) {P P' : Ideal Zb} (h : Same k' P P') : Same k P P' := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, hk hg, rfl⟩

theorem loc_conj {F L : Fld} (hLF : Gal L ≤ Gal F) {P : Ideal Zb} (h : AutomorphyLiftingStatement.loc F P ≤ Gal L) {g : G}
    (hg : g ∈ Gal L) :
    AutomorphyLiftingStatement.loc F (g • P) ≤ Gal L := by
  intro x hx
  have hx1 : x • g • P = g • P := hx.1
  have hx2 : x ∈ Gal F := hx.2
  have hgF : g⁻¹ * x * g ∈ Dec P := by
    show (g⁻¹ * x * g) • P = P
    rw [mul_smul, mul_smul, hx1, inv_smul_smul]
  have hm : g⁻¹ * x * g ∈ Gal L :=
    h ⟨hgF, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem (hLF hg)) hx2) (hLF hg)⟩
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e]
  exact (Gal L).mul_mem ((Gal L).mul_mem hg hm) ((Gal L).inv_mem hg)

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {q : ℕ} {Q : TaylorWilesPrimes q}
  {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hQ

theorem liesOver_wQ (i : Fin q) : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) := by
  have := hQ.max i
  exact Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i))
    ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩

theorem exists_conj_prime_of_liesOver_taylorWilesPlace {i : Fin q} {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) P) :
    ∃ g ∈ Gal D.L, P = g • Q.P i :=
  TameTaylorWilesSystems.TaylorWilesLevels.same_of_over (liesOver_wQ hQ i) hP

include hD
theorem goodPlace_wQ (i : Fin q) : TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P hP
  obtain ⟨g, hg, rfl⟩ := exists_conj_prime_of_liesOver_taylorWilesPlace hQ hP
  refine ⟨fun P' hP' hs => hQ.out i P' hP' ?_, loc_conj hLF (le_trans (hQ.split i) inf_le_left) hg⟩
  exact same_trans hs (same_symm (same_mono hLF ⟨g, hg, rfl⟩))

theorem apart_taylorWilesPlace {i j : Fin q} (hij : i ≠ j) :
    TameTaylorWilesSystems.Apart D.F (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := by
  have hLF : Gal D.L ≤ Gal D.F := CharactersWithLocalConditions.Gal_anti hD.cm.le
  intro P P' hP hP' hs
  obtain ⟨g, hg, rfl⟩ := exists_conj_prime_of_liesOver_taylorWilesPlace hQ hP
  obtain ⟨g', hg', rfl⟩ := exists_conj_prime_of_liesOver_taylorWilesPlace hQ hP'
  exact hij (hQ.inj i j (same_trans (same_mono hLF ⟨g, hg, rfl⟩)
    (same_trans hs (same_symm (same_mono hLF ⟨g', hg', rfl⟩)))))
end
end FramedDeformation.LevelPlacesGood
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LevelProjectionHom
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.LevelCoinductionStatements

section mon
variable {M : Type} [Monoid M]

theorem ofFn_mul : ∀ {q : ℕ} (a b : Fin q → M), (∀ i j, i ≠ j → Commute (b i) (a j)) →
    (List.ofFn fun i => a i * b i).prod = (List.ofFn a).prod * (List.ofFn b).prod
  | 0, _, _, _ => by simp
  | q + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, List.prod_cons,
      ofFn_mul (fun i => a i.succ) (fun i => b i.succ) (fun i j hij => h _ _ (fun e => hij (Fin.succ_injective _ e)))]
    have hc : Commute (b 0) (List.ofFn fun i => a i.succ).prod := by
      refine Commute.list_prod_right _ _ (fun y hy => ?_)
      rw [List.mem_ofFn] at hy
      obtain ⟨j, rfl⟩ := hy
      exact h 0 j.succ (Fin.succ_ne_zero j).symm
    rw [mul_assoc, ← mul_assoc (b 0), hc.eq]
    simp only [mul_assoc]

theorem ofFn_single : ∀ {q : ℕ} (f : Fin q → M) (j : Fin q), (∀ i, i ≠ j → f i = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => j.elim0
  | q + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    cases j using Fin.cases with
    | zero =>
      rw [List.prod_eq_one (fun x hx => ?_), mul_one]
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h _ (Fin.succ_ne_zero i)
    | succ j =>
      rw [h 0 (Fin.succ_ne_zero j).symm, one_mul,
        ofFn_single (fun i => f i.succ) j (fun i hi => h _ (fun e => hi (Fin.succ_injective _ e)))]
end mon

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ}
  (Q : TaylorWilesPrimes q)

def prG : 𝒜.Γ →* NormFunctor.GQ (taylorWilesPlace (D := D) Q) m := MonoidHom.pi fun i => 𝒜.Fc.p (taylorWilesPlace (D := D) Q i)

theorem mem_Ulv_iff (x : 𝒜.Γ) : x ∈ Ulv 𝒜 Q ↔ x ∈ 𝒜.U ∧ prG 𝒜 Q x = 1 := by
  simp [Ulv, prG, Subgroup.mem_iInf, funext_iff, MonoidHom.pi_apply]

variable {𝒜 Q} (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
  (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j))
include hg hap

theorem prI_single (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (j : Fin q) : 𝒜.Fc.p (taylorWilesPlace (D := D) Q j) (prI 𝒜 Q g) = g j := by
  unfold prI
  rw [map_list_prod, List.map_ofFn]
  exact (ofFn_single _ j (fun i hi => 𝒜.Fc.po _ _ (hg i) (hg j) (hap i j hi) (g i))).trans
    (𝒜.Fc.pi _ (hg j) (g j))

theorem prI_mul (g h : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : prI 𝒜 Q (g * h) = prI 𝒜 Q g * prI 𝒜 Q h := by
  unfold prI
  simp only [Pi.mul_apply, map_mul]
  exact ofFn_mul _ _ (fun i j hij =>
    (𝒜.Fc.cm _ (hg i) _ (h i) (𝒜.Fc.po _ _ (hg j) (hg i) (hap j i (Ne.symm hij)) (g j))).symm)

omit hg hap in
theorem prI_one : prI 𝒜 Q 1 = 1 := by
  simp [prI]

omit hap in
theorem prI_mem (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (hk : g ∈ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) : prI 𝒜 Q g ∈ 𝒜.U := by
  unfold prI
  refine 𝒜.U.list_prod_mem (fun x hx => ?_)
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact 𝒜.Fc.iU _ (hg i) _ ((Subgroup.mem_pi _).1 hk i (Set.mem_univ i))

def piH : NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m →* 𝒜.Γ where
  toFun k := prI 𝒜 Q k.1
  map_one' := prI_one
  map_mul' k k' := prI_mul hg hap k.1 k'.1

end FramedDeformation.LevelProjectionHom
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

theorem FramedDeformation.LevelCoinductionStatements.coindN_holds : FramedDeformation.LevelCoinductionStatements.T.CoindN := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hdec A _ σ nd
  have hg := fun i => FramedDeformation.LevelPlacesGood.goodPlace_wQ hD hQ i
  have hap := fun i j (h : i ≠ j) => FramedDeformation.LevelPlacesGood.apart_taylorWilesPlace hD hQ h
  have hτ : TameTaylorWilesSystems.RepOn (FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) :=
    ⟨by show (𝒜.τ 1).map σ = 1; rw [𝒜.A.rep.1]; exact Matrix.map_one _ σ.map_zero σ.map_one, fun a ha b hb => by
      show (𝒜.τ (a * b)).map σ = (𝒜.τ a).map σ * (𝒜.τ b).map σ
      rw [𝒜.A.rep.2 a (Subgroup.mem_inf.1 ha).1 b (Subgroup.mem_inf.1 hb).1, Matrix.map_mul]⟩
  obtain ⟨κ, u, hu⟩ := FramedDeformation.CoinductionEquivalence.coind_abs (Δ := 𝒜.Δ) (U := 𝒜.U) (U' := FramedDeformation.LevelCoinductionStatements.Ulv 𝒜 Q)
    (K := NormFunctor.MaximalCompactAtQ (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q) m) (π := FramedDeformation.LevelProjectionHom.piH hg hap) (pr := FramedDeformation.LevelProjectionHom.prG 𝒜 Q)
    (FramedDeformation.LevelProjectionHom.mem_Ulv_iff 𝒜 Q) (fun k => funext fun j => FramedDeformation.LevelProjectionHom.prI_single hg hap k.1 j)
    (fun k => FramedDeformation.LevelProjectionHom.prI_mem hg k.1 k.2)
    (fun u hu => (Subgroup.mem_pi _).2 fun i _ => 𝒜.Fc.pU _ (hg i) u hu) 𝒜.neat hτ
  refine ⟨κ, u.toAddEquiv, fun x v => ?_, fun k v y => ?_⟩
  · have h1 : nd.act (MvPolynomial.C x) = algebraMap A _ x := by
      rw [← MvPolynomial.algebraMap_eq]
      exact nd.act.commutes x
    have h2 : ∀ w : FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ, nd.act (MvPolynomial.C x) w = x • w := fun w => by
      rw [h1]; rfl
    exact (congrArg u (h2 v)).trans (map_smul u x (show FramedDeformation.LevelCoinductionStatements.FormsOfLevelOverRing 𝒜 Q σ from v))
  · exact hu v (nd.ρ k v) k (fun x => nd.eρ k v x) y

end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.LevelFunctionStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements
def fnOf {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
    {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) (v : nd.N) : 𝒜.Γ → 𝒜.ι₀ → A :=
  (show FormsOfLevelOverRing 𝒜 Q σ from v).1
namespace T
def Bas : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'),
  D.Ok → 1 < m → ∃ (d : ℕ) (b : Fin d → 𝒜.Γ → 𝒜.ι₀ → OE E), LinearIndependent (OE E) b ∧
    Submodule.span (OE E) (Set.range b) = M0 𝒜 ∧
    ∀ (A : Type) [CommRing A] (φ : OE E →+* A), LinearIndependent A (fun i => TameTaylorWilesSystems.pf φ (b i)) ∧
      Submodule.span A (Set.range fun i => TameTaylorWilesSystems.pf φ (b i)) = TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U fun g => (𝒜.τ g).map φ
def Lvl : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q)
  [IsLocalRing (PS E (q * 1))] (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val)) (ϖ : OE E) (e b k : ℕ),
  D.Ok → 1 < m → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) → IsTaylorWilesLevelModule 𝒜 Q n H →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : HeckeTranslationModule 𝒜 Q A (σA.comp MvPowerSeries.C),
  (∀ v : nd.N, v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) ↔
    fnOf nd v ∈
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C)) ∧
  (∀ (i : PlacesAwayFromTaylorWiles D Q) (v : nd.N), v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) →
    fnOf nd (nd.act (MvPolynomial.X i) v) =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C))
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (fnOf nd v)) ∧
  (∀ (z : Fin q × Fin m) (v : nd.N), v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) →
    fnOf nd (NormFunctor.hkG nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
      (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) v) =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C))
        (𝒜.Fc.i (taylorWilesPlace (D := D) Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (taylorWilesPlace (D := D) Q z.1)) (TameTaylorWilesSystems.firstS m (z.2.val + 1))))
        (fnOf nd v)) ∧
  (∀ (w : TameTaylorWilesSystems.Pl D.L) (j : ℕ), ((∃ i : PlacesAwayFromTaylorWiles D Q, w = frobeniusPlace i.1 ∧ j = 1) ∨ ∃ z : Fin q × Fin m, w = taylorWilesPlace (D := D) Q z.1 ∧ j = z.2.val + 1) →
    ∀ f ∈ M0 𝒜, TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opT 𝒜 w j f) =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C))
        (𝒜.Fc.i w (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m j))) (TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) f))
end T
end FramedDeformation.LevelFunctionStatements
end
end
section

open IsLocalRing LocalLiftingRing PolarisedDeformation
noncomputable section
namespace FramedDeformation.LevelRingSurjectionMod
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} [IsLocalRing (PS E h)]

theorem cc_mem_max {a : PS E h} (ha : a ∈ maximalIdeal (PS E h)) :
    MvPowerSeries.constantCoeff a ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  exact fun hu => ha (MvPowerSeries.isUnit_iff_constantCoeff.2 hu)

theorem C_mem_max {o : OE E} (ho : o ∈ maximalIdeal (OE E)) :
    (MvPowerSeries.C o : PS E h) ∈ maximalIdeal (PS E h) := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at ho ⊢
  intro hu; apply ho; simpa using MvPowerSeries.isUnit_iff_constantCoeff.1 hu

theorem augmentationIdeal_le_comap_constantCoeff (r : ℕ) :
    NormFunctor.augmentationSupMaximalPow E h r ≤ (maximalIdeal (OE E) ^ r).comap MvPowerSeries.constantCoeff := by
  refine sup_le ?_ ?_
  · rw [Ideal.span_le, Set.range_subset_iff]; intro i; simp
  · exact (Ideal.pow_right_mono (fun a ha => cc_mem_max ha :
      maximalIdeal (PS E h) ≤ (maximalIdeal (OE E)).comap MvPowerSeries.constantCoeff) r).trans
      (Ideal.le_comap_pow _ r)

theorem sub_C_mem (r : ℕ) (a : PS E h) : a - MvPowerSeries.C (MvPowerSeries.constantCoeff a) ∈ NormFunctor.augmentationSupMaximalPow E h r := by
  refine Ideal.mem_sup_left ?_
  have : a - MvPowerSeries.C (MvPowerSeries.constantCoeff a) ∈
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin h) (R := OE E)) := by
    simp [RingHom.mem_ker]
  rw [Ultrapatching.ker_constantCoeff] at this; exact this

theorem levelIdeal_le_augmentationIdeal₂ {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {b k r : ℕ} (hk : 0 < k) (hr : r ≤ b) :
    NormFunctor.uniformizerVariablesPowIdeal ϖ h b k ≤ NormFunctor.augmentationSupMaximalPow E h r := by
  refine sup_le ?_ ((Ideal.pow_le_self hk.ne').trans le_sup_left)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_sup_right (Ideal.pow_le_pow_right hr (Ideal.pow_mem_pow (C_mem_max hϖ) b))

variable {A : Type} [CommRing A] {σA : PS E h →+* A}

theorem C_mem_iff (hs : Function.Surjective σA) {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {b k r : ℕ}
    (hk : 0 < k) (hr : r ≤ b) (hker : RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ h b k) (o : OE E) :
    σA (MvPowerSeries.C o) ∈ (NormFunctor.augmentationSupMaximalPow E h r).map σA ↔ o ∈ maximalIdeal (OE E) ^ r := by
  constructor
  · intro ho
    obtain ⟨x, hx, hxo⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 ho
    have h1 : MvPowerSeries.C o - x ∈ NormFunctor.augmentationSupMaximalPow E h r := by
      have : MvPowerSeries.C o - x ∈ RingHom.ker σA := by rw [RingHom.mem_ker, map_sub, hxo, sub_self]
      rw [hker] at this; exact levelIdeal_le_augmentationIdeal₂ hϖ hk hr this
    have h2 := augmentationIdeal_le_comap_constantCoeff r (by simpa using Ideal.add_mem _ h1 hx)
    simpa using h2
  · intro ho
    apply Ideal.mem_map_of_mem
    apply Ideal.mem_sup_right
    have := Ideal.mem_map_of_mem (MvPowerSeries.C (σ := Fin h) (R := OE E)) ho
    rw [Ideal.map_pow] at this
    have hle : (maximalIdeal (OE E)).map (MvPowerSeries.C (σ := Fin h) (R := OE E)) ≤ maximalIdeal (PS E h) :=
      Ideal.map_le_iff_le_comap.2 fun o ho => Ideal.mem_comap.2 (C_mem_max ho)
    exact Ideal.pow_right_mono hle r this

theorem sub_mem_map (r : ℕ) (a : PS E h) :
    σA a - σA (MvPowerSeries.C (MvPowerSeries.constantCoeff a)) ∈ (NormFunctor.augmentationSupMaximalPow E h r).map σA := by
  rw [← map_sub]; exact Ideal.mem_map_of_mem _ (sub_C_mem r a)

theorem surj_mod (hs : Function.Surjective σA) (r : ℕ) (a : A) :
    ∃ o : OE E, a - σA (MvPowerSeries.C o) ∈ (NormFunctor.augmentationSupMaximalPow E h r).map σA := by
  obtain ⟨s, rfl⟩ := hs a
  exact ⟨_, sub_mem_map r s⟩

end FramedDeformation.LevelRingSurjectionMod
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelFormCongruence
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements

def pfH {G ι O A : Type} [CommRing O] [CommRing A] (φ : O →+* A) : (G → ι → O) →+ (G → ι → A) where
  toFun := TameTaylorWilesSystems.pf φ
  map_zero' := by funext x i; simp [TameTaylorWilesSystems.pf]
  map_add' f g := by funext x i; simp [TameTaylorWilesSystems.pf]

theorem pushforward_smul_ringHom {G ι O A : Type} [CommRing O] [CommRing A] (φ : O →+* A) (o : O) (v : G → ι → O) :
    pfH φ (o • v) = φ o • pfH φ v := by
  funext x i; simp [pfH, TameTaylorWilesSystems.pf]

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} [IsLocalRing (PS E (q * 1))]

theorem cong (bA : BaseAct 𝒜 Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) {A : Type} [CommRing A] (σA : PS E (q * 1) →+* A)
    {M : Type} [AddCommGroup M] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A)) M]
    (Φ : M →+ (𝒜.Γ → 𝒜.ι₀ → A)) (P : Submodule A (𝒜.Γ → 𝒜.ι₀ → A)) (r : ℕ)
    (hP : ∀ v ∈ M0 𝒜, pfH (σA.comp MvPowerSeries.C) v ∈ P)
    (hC : ∀ (a : A) y, Φ ((MvPolynomial.C (MvPolynomial.C a) :
      MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A)) • y) = a • Φ y)
    (hT : ∀ x v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (MvPolynomial.X x) • y) =
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (MvPolynomial.X x)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E))
    (f : NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D Q)) : ∀ v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA f • y) -
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e f) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) ∈
        (NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA • P := by
  induction f using MvPolynomial.induction_on with
  | C s =>
    intro v hv y hy
    have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (MvPolynomial.C s) = MvPolynomial.C (MvPolynomial.C (σA s)) := by
      simp [phiA]
    have e2 : ((bA.act (bA.e (MvPolynomial.C s)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
        MvPowerSeries.constantCoeff s • v := by
      rw [bA.eC, AlgHom.commutes]; rfl
    rw [e1, hC, e2, pushforward_smul_ringHom, hy, ← sub_smul]
    exact Submodule.smul_mem_smul (LevelRingSurjectionMod.sub_mem_map r s) (hP v hv)
  | add p p' hp hp' =>
    intro v hv y hy
    have e : Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (p + p') • y) -
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (p + p')) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
        (Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA p • y) -
          pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e p) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E)) +
        (Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA p' • y) -
          pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e p') ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E)) := by
      rw [map_add, add_smul, map_add, map_add, map_add, LinearMap.add_apply, Submodule.coe_add, map_add]
      abel
    rw [e]; exact add_mem (hp v hv y hy) (hp' v hv y hy)
  | mul_X p x hp =>
    intro v hv y hy
    set v' := bA.act (bA.e (MvPolynomial.X x)) ⟨v, hv⟩
    have h1 := hT x v hv y hy
    have h2 := hp v' v'.2 _ h1
    rw [map_mul, mul_smul, map_mul, map_mul, Module.End.mul_apply]
    exact h2
end FramedDeformation.LevelFormCongruence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation

theorem bas_holds : FramedDeformation.LevelFunctionStatements.T.Bas := by
  intro l _ E m D _ C iw ι wt R' 𝒜 _ _
  obtain ⟨d, v, hv⟩ := TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜.Γ (OE E) 𝒜.ι₀ 𝒜.Δ 𝒜.U 𝒜.τ 𝒜.A.rep 𝒜.A.small
  obtain ⟨hli, hsp⟩ := hv (OE E) (RingHom.id _)
  have hv1 : (fun i => TameTaylorWilesSystems.pf (RingHom.id (OE E)) (v i)) = v := rfl
  have hτ : (fun g => (𝒜.τ g).map (RingHom.id (OE E))) = 𝒜.τ := by
    funext g; exact Matrix.map_id' _
  rw [hv1] at hli hsp
  rw [hτ] at hsp
  exact ⟨d, v, hli, hsp, hv⟩

end FramedDeformation

end
end
