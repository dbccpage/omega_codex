import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
def Flat : Prop := ∀ (x : LF) (M : LocalFieldModel x), (∀ s w, WeilDeligneTheory.nrm M.pt.k M.pt.P s (M.θ w) = nrm s w) ∧ ∀ n,
  (∀ V : WD x n, (M.fl V).IsFrobeniusSemisimple ∧ parameterDim (M.par V) = n ∧ WeilDeligneTheory.chP M.pt (M.par V) = M.ch V.tr ∧ WeilDeligneTheory.ch (M.fl V).ρ = M.ch V.tr) ∧
  ∀ V' : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n, V'.IsFrobeniusSemisimple → ∃ V : WD x n, M.fl V = V'
def ParameterTwistCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V U : WD x n) (χ : M.pt.Kˣ →* ℂˣ), Continuous χ →
  ((∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧
    ∀ w, U.ρ w * X.val = (χ (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) : ℂ) • (X.val * V.ρ w)) ↔ M.par U = tenP (M.par V) (WeilDeligneTheory.parameterOfQuasicharacter M.pt χ))
def ParameterIrreducibleCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n), V.Irr ↔ ∃ a t, M.par V = {((a, 0), t)}
def ParameterSpecialCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) m n k (V : WD x m) (U : WD x n) a t, M.par V = {((a, 0), t)} →
  (V.IsSpecialTwist k U ↔ M.par U = {((a, k), t)})
def ParameterTemperedCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n), (V.IsTemperedParameter ↔ ∀ a ∈ M.par V, a.2 = 0) ∧
  ((∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C) ↔ ∀ a ∈ sup (M.par V), a.2 = 0)
def ParameterUnramifiedCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n), (V.Unr ↔ Unr (M.par V)) ∧
  (V.Unr → ∀ Φ, deg Φ = -1 → (V.ρ Φ).charpoly.roots = sat (M.par V))
def EpsilonDetFrobeniusIndependence : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n) Φ (s : ℂ), deg Φ = -1 →
  detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv = WeilDeligneTheory.detOn (-(M.pt.q : ℂ) ^ (-s) • (M.fl V).Fr) (M.fl V).inv ∧
  detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy = WeilDeligneTheory.detOn (-(M.pt.q : ℂ) ^ (-s) • (M.fl V).Fr) (M.fl V).invN
def ParameterRegularIffUnlinked : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n), Regular V ↔ Unlinked (M.par V)
def ResInj : Prop := ∀ (x : LF) (ι : Qb →+* x.Kb) (g : x.Kb ≃ₐ[x.K] x.Kb), (∀ z, g (ι z) = ι z) → g = 1
def ModelExtensionCompat : Prop := ∀ x y (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y) s, ModelLiesOver e M M' s → WeilDeligneTheory.Ov M.pt M'.pt s ∧
  e.deg = M'.pt.W.relIndex (WeilDeligneTheory.WW M.pt.k M'.pt.P) ∧ ∀ w' w, e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹
def IsWeilDeligneIntertwiner (x y : WeilDeligneTheory.Pt) (s : CharactersWithLocalConditions.G) {m n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ m) (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (j : Matrix (Fin n) (Fin m) ℂ) : Prop :=
  U.N * j = j * V.N ∧ ∀ (w' : y.W) (w : x.W), (w' : CharactersWithLocalConditions.G) = s * w * s⁻¹ → U.ρ w * j = j * V.ρ w'
def InducedWeilDeligneExistence : Prop := ∀ (x y : WeilDeligneTheory.Pt) s m (V : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ m), WeilDeligneTheory.Ov x y s → V.IsFrobeniusSemisimple →
  ∃ (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ (y.W.relIndex (WeilDeligneTheory.WW x.k y.P) * m)) (j : _), U.IsFrobeniusSemisimple ∧ IsWeilDeligneIntertwiner x y s V U j ∧
    ⨆ w, LinearMap.range (U.ρ w * j).mulVecLin = ⊤
def IndPar : Prop := ∀ (x : WeilDeligneTheory.Pt) (ι : Type) [Fintype ι] (y : ι → WeilDeligneTheory.Pt) (s : ι → CharactersWithLocalConditions.G) m n (V : ∀ i, WeilDeligneTheory.WeilDeligneRep₂ (y i).k (y i).P ℂ m)
  (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (j : ι → Matrix (Fin n) (Fin m) ℂ), (∀ i, WeilDeligneTheory.Ov x (y i) (s i) ∧ IsWeilDeligneIntertwiner x (y i) (s i) (V i) U (j i)) →
  n = ∑ i, (y i).W.relIndex (WeilDeligneTheory.WW x.k (y i).P) * m → ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤ →
  U.par = ∑ i, AutomorphicRepresentationsGL.indP x (y i) (s i) (V i).par
def Indep : Prop := (∀ (L : Type) [Field L] (ι ι' : Qb →+* L), ∃ s : CharactersWithLocalConditions.G, ∀ z, ι z = ι' (s z)) ∧
  (∀ (x y : WeilDeligneTheory.Pt) s s', WeilDeligneTheory.Ov x y s → WeilDeligneTheory.Ov x y s' → AutomorphicRepresentationsGL.resP x y s = AutomorphicRepresentationsGL.resP x y s' ∧ AutomorphicRepresentationsGL.indP x y s = AutomorphicRepresentationsGL.indP x y s') ∧
  ∀ (x : WeilDeligneTheory.Pt) φ, AutomorphicRepresentationsGL.resP x x 1 φ = φ
section glob
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
abbrev ptOf (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) : WeilDeligneTheory.Pt := WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)
def Ext' (σ : k ≃+* K) {v : RamanujanSelberg.Pl K} (M : LocalFieldModel (lf v)) : Prop :=
  ∀ (a : M.pt.k) (b : k), (a : Qb) = b → M.c (algebraMap _ _ a) = algebraMap K (lf v).K (σ b)
def FinPar (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n : ℕ} (V : WD (lf v) n) (φ : WeilDeligneTheory.Par (ptOf σ v)) : Prop :=
  ∀ (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v), Ext' σ M → h ▸ M.par V = φ
end glob
def ForAllNumberFieldModels (P : ∀ (k : Fld) [NumberField k] (K : Type) [Field K] [NumberField K], (k ≃+* K) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (K : Type) [Field K] [NumberField K] σ, P k K σ
def ForAllExtensionModels (P : ∀ (f k : Fld) [NumberField f] [NumberField k] (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K], f ≤ k → (f ≃+* F) → (k ≃+* K) → Prop) : Prop :=
  ∀ (f k : Fld) [NumberField f] [NumberField k] (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K), (∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) → P f k F K h s σ
def LocalModelExistence : Prop := ForAllNumberFieldModels fun _ _ _ _ _ σ => ∀ v, ∃ M : LocalFieldModel (lf v), M.pt = ptOf σ v ∧ Ext' σ M
def GOne : Prop := ForAllNumberFieldModels fun _ _ _ _ _ σ => ∀ v n (V : WD (lf v) n) (M : LocalFieldModel (lf v)) (h : M.pt = ptOf σ v), Ext' σ M →
  FinPar σ v V (h ▸ M.par V)
def GEx : Prop := ForAllNumberFieldModels fun _ _ _ _ _ σ => ∀ v n, (∀ φ, parameterDim φ = n → ∃ V : WD (lf v) n, FinPar σ v V φ) ∧
  ∀ V : WD (lf v) n, (∃ φ, FinPar σ v V φ) ∧ ∀ φ, FinPar σ v V φ → parameterDim φ = n ∧ (∀ φ', FinPar σ v V φ' → φ = φ') ∧
    ∀ U, FinPar σ v U φ ↔ V.Iso U
def LocalComponentReciprocity : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → ForAllNumberFieldModels fun k _ K _ _ σ => ∀ n (π' : AutomorphicRepresentationsGL.Cusp k (Fin n)) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) v
  (τ : Irr (lf v) n), AutomorphicRepresentationsGL.IsConj σ π' π → AutomorphicRepresentationsGL.IsIsomorphicRep τ.rp (π.loc v) → FinPar σ v (r _ _ τ) (π'.par (ptOf σ v))
def GlobalModelLocalCompat : Prop := ForAllNumberFieldModels fun _ _ _ _ _ σ => ∀ v,
  (∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, WD (lf v) (d i)) (t : ι → ℝ) (φ : ι → WeilDeligneTheory.Par (ptOf σ v)) n (U : WD (lf v) n), (∀ i, FinPar σ v (V i) (φ i)) →
    (FinPar σ v U (∑ i, shift (t i) (φ i)) ↔ WD.IsSum V (fun i => t i) U)) ∧
  (∀ n m l (V : WD (lf v) n) (V' : WD (lf v) m) (U : WD (lf v) l) φ φ' ψ, FinPar σ v V φ → FinPar σ v V' φ' → FinPar σ v U ψ →
    (ψ = tenP φ φ' ↔ V.IsTensorProductWD V' U) ∧ (sup ψ = sup (tenP φ φ') ↔ U.tr = V.tr * V'.tr)) ∧
  (∀ j (V : WD (lf v) 2) (U : WD (lf v) (j + 1)) φ ψ, FinPar σ v V φ → FinPar σ v U ψ → TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace _ j φ ψ → V.IsSym j U) ∧
  ∀ n (V : WD (lf v) n) φ, FinPar σ v V φ → (V.IsTemperedParameter ↔ ∀ a ∈ φ, a.2 = 0) ∧ (V.Unr ↔ Unr φ) ∧
    ((∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C) ↔ ∀ a ∈ sup φ, a.2 = 0)
def GlobalRestrictionCompat : Prop := ForAllExtensionModels fun f k _ _ _ _ _ _ _ _ _ h s σ => ∀ (φ : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV f u)) (φ' : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)),
  (∀ u u', AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u' → φ' u' = AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u')) (φ u)) →
  ∀ v w (e : Ext (lf v) (lf w)) n (V : WD (lf v) n) (U : WD (lf w) n), e.Over → FinPar s v V (φ _) → FinPar σ w U (φ' _) →
    WD.IsRes e V U
def GlobalInductionCompat : Prop := ForAllExtensionModels fun _ k _ _ F K _ _ _ _ _ h s σ => ∀ (φ' : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)) (v : RamanujanSelberg.Pl F)
  [Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}] (e : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, Ext (lf v) (lf w.1)) m n
  (V : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, WD (lf w.1) m) (U : WD (lf v) n), (∀ w, (e w).Over ∧ FinPar σ w.1 (V w) (φ' _)) →
  FinPar s v U (AutomorphicRepresentationsGL.indFin h φ' _) → WD.IsInd e V U
def ParameterDimensionFormulas : Prop := (AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ∀ (x : WeilDeligneTheory.Pt) n (π : AutomorphicRepresentationsGL.Cusp x.k (Fin n)), parameterDim (π.par x) = n ∧
    ∀ t : ℝ, (π.twAbs t).par x = shift t (π.par x)) ∧
  (∀ (x : WeilDeligneTheory.Pt) j φ ψ, TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace x j φ ψ → parameterDim ψ = j + 1 ∧ ∀ t : ℝ, TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace x j (shift t φ) (shift (j * t) ψ)) ∧
  ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h _ _ => (∀ (φ' : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)) m u, (∀ u', parameterDim (φ' u') = m) →
    parameterDim (AutomorphicRepresentationsGL.indFin h φ' u) = m * Module.finrank F K) ∧ ∀ u u' φ, AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u' →
      parameterDim (AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u')) φ) = parameterDim φ
def IsGaloisRepTransport {k : Fld} {F : Type} [Field F] {N : ℕ} (σ : k ≃+* F) (j : AlgebraicClosure F ≃+* Qb)
    (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) : Prop :=
  (∀ a : k, j (algebraMap F _ (σ a)) = a) ∧ ∀ (g : Gal k) g', (∀ z, j (g' z) = g.1 (j z)) → ρ g = (r g').val
def GalEx : Prop := ForAllNumberFieldModels fun k _ F _ _ σ => ∀ N (r : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ), Continuous r → ∃ j ρ,
  IsGaloisRepTransport σ j r ρ ∧ Continuous ρ ∧ (∃ (E : Fld) (_ : NumberField E), k ≤ E ∧ ∀ g : Gal k, (g : CharactersWithLocalConditions.G) ∈ Gal E ↔ ρ g = 1) ∧
  (∀ g : Gal k, ∃ g' : Gal(AlgebraicClosure F/F), ∀ z, j (g' z) = g.1 (j z)) ∧
  (∀ g' : Gal(AlgebraicClosure F/F), ∃ g : Gal k, ∀ z, j (g' z) = g.1 (j z)) ∧
  (0 < N → (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, (r g).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤) → WeilDeligneTheory.Irred ρ) ∧
  ((∀ c (ι : AlgebraicClosure F →+* ℂ), (∀ z, ι (c z) = star (ι z)) → ∃ a : ℂ, (r c).val = a • 1) →
    ∀ (v : InfinitePlace k) (c : Gal k), WeilDeligneTheory.IsConjAt k v c → ∃ a : ℂ, ρ c = a • 1)
def GaloisRepLocalCompat : Prop := ForAllNumberFieldModels fun k _ F _ _ σ => ∀ N r j (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) v (V : WD (lf v) N)
  (V' : WeilDeligneTheory.WeilDeligneRep₂ k (ptOf σ v).P ℂ N), IsGaloisRepTransport σ j r ρ → Continuous ρ → V'.N = 0 → (∀ w (g : Gal k), (g : CharactersWithLocalConditions.G) = w.1 → V'.ρ w = ρ g) →
  FinPar σ v V V'.par → ∀ ι : AlgebraicClosure F →+* (lf v).Kb,
    (∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) →
    V.N = 0 ∧ ∃ X : GL (Fin N) ℂ, ∀ (w : (lf v).W) g, (∀ z, ι (g z) = w.1.1 (ι z)) → V.ρ w * X.val = X.val * (r g).val
def CompletionExtensionExistence : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  (∀ w : RamanujanSelberg.Pl K, ∃ e : Ext (lf (w.under (𝓞 F))) (lf w), e.Over) ∧
  ∀ (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) (e : Ext (lf v) (lf w)), e.Over → w.under (𝓞 F) = v
structure WeilDeligneDictionary₂ : Prop where
  ex : GEx
  rc : LocalComponentReciprocity
  lc : GlobalModelLocalCompat
  res : GlobalRestrictionCompat
  ind : GlobalInductionCompat
  dim : ParameterDimensionFormulas
  galEx : GalEx
  gal : GaloisRepLocalCompat
  ext : CompletionExtensionExistence
def GenM : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (σ : Irr x n), σ.rp.Good ∧ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good ∧
  (AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → ∀ ψ, WeilDeligneTheory.GoodPsi M.pt ψ → (σ.Generic ↔ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ))
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneTransport
variable {x : LF} {n : ℕ}

theorem wd_ext {k : Fld} {P : Ideal Zb} (a b : WeilDeligneTheory.WeilDeligneRep₂ k P ℂ n) (h : a.ρ = b.ρ) (h' : a.N = b.N) : a = b := by
  cases a; cases b; simp only at h h'; subst h; subst h'; rfl

theorem flat_rho_weilIso (M : LocalFieldModel x) (V : WD x n) (w : x.W) : (M.fl V).ρ (M.θ w) = V.ρ w := by
  simp [LocalFieldModel.fl]

theorem fl_isFSS (M : LocalFieldModel x) (V : WD x n) : (M.fl V).IsFrobeniusSemisimple := by
  intro w _
  obtain ⟨w, rfl⟩ := M.θ.surjective w
  rw [flat_rho_weilIso]
  exact V.ss w

theorem nrm_eq (M : LocalFieldModel x) (s : ℂ) (w : x.W) : WeilDeligneTheory.nrm M.pt.k M.pt.P s (M.θ w) = nrm s w := by
  have h1 : GaloisComparison.qq M.pt.k M.pt.P = x.q := M.q
  have h2 := M.deg w
  simp only [WeilDeligneTheory.nrm, nrm, LocalCorrespondence.LF.deg] at *
  rw [h1, h2]

theorem character_flat_eq_model_character_trace (M : LocalFieldModel x) (V : WD x n) : WeilDeligneTheory.ch (M.fl V).ρ = M.ch V.tr := by
  funext g
  simp only [WeilDeligneTheory.ch, LocalFieldModel.ch, WeilDeligneTheory.subgroupExtendByZero₃, WD.tr]
  split_ifs with h
  · rfl
  · rfl

theorem isSemisimple_of_mem_inertia {k : Fld} {P : Ideal Zb} {ρ : WeilDeligneTheory.WW k P →* Mat n} (h : WeilDeligneTheory.Smooth ρ) (w : WeilDeligneTheory.WW k P)
    (hw : (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup k P) : Module.End.IsSemisimple (ρ w).mulVecLin := by
  obtain ⟨N₀, a, h1⟩ := h
  obtain ⟨N, hN, hn, hle, -⟩ := WeilDeligneTheory.exists_normal_gal_le_gal a a
  have hfi := WeilDeligneTheory.gal_fi hN
  have hm : (Gal N).index ≠ 0 := hfi.index_ne_zero
  have hp : ((w ^ (Gal N).index : WeilDeligneTheory.WW k P) : G) ∈ Gal N := by
    rw [Subgroup.coe_pow]
    exact Subgroup.pow_index_mem _ _
  have hI : ((w ^ (Gal N).index : WeilDeligneTheory.WW k P) : G) ∈ WeilDeligneTheory.LocalInertiaGroup k P := by
    rw [Subgroup.coe_pow]
    exact Subgroup.pow_mem _ hw _
  have h1' : ρ (w ^ (Gal N).index) = 1 := h1 _ hI (hle hp)
  have hmul : ∀ A B : Mat n, (A * B).mulVecLin = A.mulVecLin * B.mulVecLin := fun A B => Matrix.mulVecLin_mul A B
  have hone : (1 : Mat n).mulVecLin = 1 := Matrix.mulVecLin_one
  have hpow : ∀ (A : Mat n) (m : ℕ), (A ^ m).mulVecLin = A.mulVecLin ^ m := by
    intro A m
    induction m with
    | zero => simp [hone]
    | succ m ih => rw [pow_succ, pow_succ, hmul, ih]
  refine WeilDeligneTheory.P.isSemisimple_of_isUnit_of_pow (m := (Gal N).index) ?_ hm ?_
  · refine IsUnit.of_mul_eq_one (ρ w⁻¹).mulVecLin ?_
    rw [← hmul, ← map_mul, mul_inv_cancel, map_one, hone]
  · rw [← hpow, ← map_pow, h1', hone]
    exact Module.End.isSemisimple_id

theorem sharp (M : LocalFieldModel x) (V' : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n) (hV : V'.IsFrobeniusSemisimple) : ∃ V : WD x n, M.fl V = V' := by
  have hcomp : (V'.ρ.comp M.θ.toMonoidHom).comp M.θ.symm.toMonoidHom = V'.ρ := by
    ext1 w
    simp
  refine ⟨⟨V'.ρ.comp M.θ.toMonoidHom, V'.N, (M.sm n _).2 (by rw [hcomp]; exact V'.smooth), V'.nil, ?_, ?_⟩, ?_⟩
  · intro w
    have h := V'.rel (M.θ w)
    have d := M.deg w
    rw [nrm, mul_one, ← d, ← M.q, Complex.cpow_intCast]
    exact h
  · intro w
    by_cases hw : ((M.θ w : WeilDeligneTheory.WW M.pt.k M.pt.P) : G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P
    · exact isSemisimple_of_mem_inertia V'.smooth _ hw
    · exact hV _ hw
  · exact wd_ext _ _ hcomp rfl

theorem iso_iff (M : LocalFieldModel x) (V U : WD x n) : V.Iso U ↔ (M.fl V).Iso (M.fl U) := by
  constructor
  · rintro ⟨X, h1, h2⟩
    refine ⟨X, h1.symm, fun w => ?_⟩
    obtain ⟨w, rfl⟩ := M.θ.surjective w
    rw [flat_rho_weilIso, flat_rho_weilIso]
    exact (h2 w).symm
  · rintro ⟨X, h1, h2⟩
    refine ⟨X, h1.symm, fun w => ?_⟩
    have := h2 (M.θ w)
    rw [flat_rho_weilIso, flat_rho_weilIso] at this
    exact this.symm

end WeilDeligneDictionary.WeilDeligneTransport
namespace WeilDeligneDictionary

theorem flat : Flat := by
  intro x M
  refine ⟨WeilDeligneTransport.nrm_eq M, fun n => ⟨fun V => ⟨WeilDeligneTransport.fl_isFSS M V, WeilDeligneTheory.P.parFacts.dim M.pt n (M.fl V), ?_, WeilDeligneTransport.character_flat_eq_model_character_trace M V⟩,
    fun V' h => WeilDeligneTransport.sharp M V' h⟩⟩
  rw [← WeilDeligneTransport.character_flat_eq_model_character_trace]
  exact WeilDeligneTheory.P.parFacts.chP M.pt n (M.fl V)

theorem pIso : LocalCorrespondence.WeilDeligneParameterBijection := by
  intro x M n
  refine ⟨fun V U => ?_, fun φ h => ?_⟩
  · rw [WeilDeligneTransport.iso_iff M]
    exact ⟨(WeilDeligneTheory.P.parFacts.inj M.pt n _ _).1,
      (WeilDeligneTheory.P.parFacts.inj M.pt n _ _).2 (WeilDeligneTransport.fl_isFSS M V) (WeilDeligneTransport.fl_isFSS M U)⟩
  · subst h
    obtain ⟨V', h1, h2⟩ := WeilDeligneTheory.P.parFacts.surj M.pt φ
    obtain ⟨V, rfl⟩ := WeilDeligneTransport.sharp M V' h1
    exact ⟨V, h2⟩

end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
namespace WeilDeligneTwist
variable {x : LF} {n : ℕ}

def cc (p : WeilDeligneTheory.Pt) (χ : p.Kˣ →* ℂˣ) : p.W →* ℂ := (Units.coeHom ℂ).comp (χ.comp (WeilDeligneTheory.weilReciprocityMap p))

lemma cc_apply (p : WeilDeligneTheory.Pt) (χ : p.Kˣ →* ℂˣ) (w : p.W) : cc p χ w = (χ (WeilDeligneTheory.weilReciprocityMap p w) : ℂ) := rfl

lemma cc_ne (p : WeilDeligneTheory.Pt) (χ : p.Kˣ →* ℂˣ) (w : p.W) : cc p χ w ≠ 0 := Units.ne_zero _

lemma isB (p : WeilDeligneTheory.Pt) {χ : p.Kˣ →* ℂˣ} (h : Continuous χ) : WeilDeligneTheory.IsSmoothCharacterBounded False p.k p.P 1 (WeilDeligneTheory.chQ p χ) :=
  WeilDeligneTheory.isWeilCharacter_iff.1 ((LocalCoefficients.wlf.rc.ch1 p _).2 ⟨χ, h, rfl⟩)

lemma cc_smooth (p : WeilDeligneTheory.Pt) {χ : p.Kˣ →* ℂˣ} (h : Continuous χ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : p.W, (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup p.k p.P → (g : G) ∈ Gal N → cc p χ g = 1 := by
  obtain ⟨τ, ⟨N, a, b⟩, -, e⟩ := isB p h
  refine ⟨N, a, fun g u v => ?_⟩
  have e1 := congrFun e g
  rw [WeilDeligneTheory.chQ, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ g.2, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ g.2] at e1
  have e2 : (τ g).trace = 1 := by
    have : τ ⟨g, g.2⟩ = 1 := b _ u v
    simpa using congrArg Matrix.trace this
  exact e1.trans e2

lemma Z_tw (p : WeilDeligneTheory.Pt) (A B : WeilDeligneTheory.WeilDeligneRep₂ p.k p.P ℂ n) (c : p.W →* ℂ) (hN : B.N = A.N)
    (hr : ∀ w, B.ρ w = c w • A.ρ w) (t g) :
    WeilDeligneTheory.Z p B.par t g = WeilDeligneTheory.Z p A.par t g * WeilDeligneTheory.subgroupExtendByZero₃ c g := by
  by_cases hg : g ∈ p.W
  · rw [WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl, Finset.sum_mul, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    have st := WeilDeligneTheory.P.stable_kerInfRangePow (WeilDeligneTheory.P.rel A ⟨g, hg⟩) (WeilDeligneTheory.P.nu_ne ℂ p _)
    rw [show WeilDeligneTheory.WeilDeligneRep₂.prim B j g = _ from WeilDeligneTheory.P.prim_eq B j ⟨g, hg⟩,
      show WeilDeligneTheory.WeilDeligneRep₂.prim A j g = _ from WeilDeligneTheory.P.prim_eq A j ⟨g, hg⟩]
    simp only [WeilDeligneTheory.P.pr, hN, hr, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.traceOn_smul (st _)]
    ring
  · rw [WeilDeligneTheory.Z_not _ _ _ hg, WeilDeligneTheory.Z_not _ _ _ hg, zero_mul]

def U0 (M : LocalFieldModel x) (V : WD x n) (χ : M.pt.Kˣ →* ℂˣ) (h : Continuous χ) : WD x n where
  ρ := (WeilDeligneTheory.twR (cc M.pt χ) (M.fl V).ρ).comp M.θ.toMonoidHom
  N := V.N
  smooth := by
    refine (M.sm n _).2 ?_
    obtain ⟨N₁, a, b⟩ := (M.fl V).smooth
    obtain ⟨N₂, c, d⟩ := cc_smooth M.pt h
    obtain ⟨N, e, -, f1, f2⟩ := WeilDeligneTheory.exists_normal_gal_le_gal a c
    refine ⟨N, e, fun g u v => ?_⟩
    have e1 : ((WeilDeligneTheory.twR (cc M.pt χ) (M.fl V).ρ).comp M.θ.toMonoidHom).comp M.θ.symm.toMonoidHom g
        = cc M.pt χ g • (M.fl V).ρ g := by
      simp [WeilDeligneTheory.twistRep_apply₅]
    rw [e1, b g u (f1 v), d g u (f2 v), one_smul]
  nil := V.nil
  rel w := by
    have e1 : (M.fl V).ρ (M.θ w) = V.ρ w := by simp [LocalFieldModel.fl]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, WeilDeligneTheory.twistRep_apply₅, e1]
    rw [smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]
  ss w := by
    have e1 : (M.fl V).ρ (M.θ w) = V.ρ w := by simp [LocalFieldModel.fl]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, WeilDeligneTheory.twistRep_apply₅, e1]
    have e2 : (cc M.pt χ (M.θ w) • V.ρ w).mulVecLin = cc M.pt χ (M.θ w) • (V.ρ w).mulVecLin := by
      ext v i; simp
    rw [e2]
    exact Module.End.IsSemisimple_smul _ (V.ss w)

lemma U0_rho (M : LocalFieldModel x) (V : WD x n) (χ : M.pt.Kˣ →* ℂˣ) (h : Continuous χ) (w : x.W) :
    (U0 M V χ h).ρ w = (χ (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) : ℂ) • V.ρ w := by
  have e1 : (M.fl V).ρ (M.θ w) = V.ρ w := by simp [LocalFieldModel.fl]
  simp only [U0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, WeilDeligneTheory.twistRep_apply₅, e1, cc_apply]

lemma par_U0 (M : LocalFieldModel x) (V : WD x n) (χ : M.pt.Kˣ →* ℂˣ) (h : Continuous χ) :
    M.par (U0 M V χ h) = tenP (M.par V) (WeilDeligneTheory.parameterOfQuasicharacter M.pt χ) := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil M.pt (funext fun t => funext fun g => ?_)
  rw [WeilDeligneTheory.z_tenP WeilDeligneTheory.weil, WeilDeligneTheory.parameterOfQuasicharacter, WeilDeligneTheory.invariant_parameterOfCharacter WeilDeligneTheory.weil M.pt (isB M.pt h) t g]
  refine Z_tw M.pt (M.fl V) (M.fl (U0 M V χ h)) (cc M.pt χ) rfl (fun w => ?_) t g
  obtain ⟨w, rfl⟩ := M.θ.surjective w
  have e1 : (M.fl V).ρ (M.θ w) = V.ρ w := by simp [LocalFieldModel.fl]
  have e2 : (M.fl (U0 M V χ h)).ρ (M.θ w) = (U0 M V χ h).ρ w := by simp [LocalFieldModel.fl]
  rw [e1, e2, U0_rho, cc_apply]

end WeilDeligneTwist

theorem parameterTwistCompat_of_flat (_hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) : ParameterTwistCompat := by
  intro x M n V U χ h
  have hp := WeilDeligneTwist.par_U0 M V χ h
  rw [← hp, eq_comm, ← (hI x M n).1 (WeilDeligneTwist.U0 M V χ h) U]
  refine exists_congr fun X => and_congr Iff.rfl (forall_congr' fun w => ?_)
  rw [WeilDeligneTwist.U0_rho, Matrix.mul_smul]
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
namespace WeilDeligneTensorProduct
variable {x : LF} {n m : ℕ}
def t0 (a : Fin n → ℂ) (b : Fin m → ℂ) : Fin (n * m) → ℂ :=
  fun p => a (finProdFinEquiv.symm p).1 * b (finProdFinEquiv.symm p).2
lemma t0_add_l (a a' : Fin n → ℂ) (b : Fin m → ℂ) : t0 (a + a') b = t0 a b + t0 a' b := by
  ext p; simp [t0, add_mul]
lemma t0_add_r (a : Fin n → ℂ) (b b' : Fin m → ℂ) : t0 a (b + b') = t0 a b + t0 a b' := by
  ext p; simp [t0, mul_add]
lemma t0_smul_l (c : ℂ) (a : Fin n → ℂ) (b : Fin m → ℂ) : t0 (c • a) b = c • t0 a b := by
  ext p; simp [t0, mul_assoc]
lemma t0_smul_r (c : ℂ) (a : Fin n → ℂ) (b : Fin m → ℂ) : t0 a (c • b) = c • t0 a b := by
  ext p; simp [t0, mul_left_comm]
def tensorVecBilin : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin (n * m) → ℂ :=
  LinearMap.mk₂ ℂ t0 t0_add_l t0_smul_l t0_add_r t0_smul_r
lemma tL_apply_eq_t0 (a : Fin n → ℂ) (b : Fin m → ℂ) : tensorVecBilin a b = t0 a b := rfl
lemma kronecker_mulVec_t0 (A : Mat n) (B : Mat m) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    WeilDeligneTheory.kr A B *ᵥ t0 a b = t0 (A *ᵥ a) (B *ᵥ b) := by
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [WeilDeligneTheory.kr, Matrix.mulVec, dotProduct, t0, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Equiv.symm_apply_apply]
  ring
def es (i : Fin n) : Fin n → ℂ := Pi.single i 1
lemma tensorVec_basis_eq_single (q : Fin (n * m)) :
    t0 (es (finProdFinEquiv.symm q).1) (es (finProdFinEquiv.symm q).2) = (Pi.single q 1 : Fin (n * m) → ℂ) := by
  ext p
  by_cases h : p = q
  · subst h; simp [t0, es]
  · have h' : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q := fun e => h (finProdFinEquiv.symm.injective e)
    rw [Pi.single_eq_of_ne h]
    simp only [t0, es]
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := fun e => h' (Prod.ext h1 e)
      rw [Pi.single_eq_of_ne h2, mul_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul]
lemma mat_ext {l : ℕ} {A B : Matrix (Fin l) (Fin (n * m)) ℂ} (h : ∀ a b, A *ᵥ t0 a b = B *ᵥ t0 a b) : A = B := by
  ext p q
  have := congrFun (h (es (finProdFinEquiv.symm q).1) (es (finProdFinEquiv.symm q).2)) p
  rw [tensorVec_basis_eq_single] at this
  simpa using this
lemma span_t0 : Submodule.span ℂ {c : Fin (n * m) → ℂ | ∃ a b, c = t0 a b} = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℂ (Fin (n * m))).span_eq, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  exact Submodule.subset_span ⟨_, _, by simpa using (tensorVec_basis_eq_single q).symm⟩
def kroneckerOneAlgHom (m : ℕ) : Mat n →ₐ[ℂ] Mat (n * m) :=
  { WeilDeligneTheory.krL (E := ℂ) (n := n) m with
    commutes' := fun c => by
      have : (algebraMap ℂ (Mat n)) c = c • (1 : Mat n) := Algebra.algebraMap_eq_smul_one c
      have h2 : (algebraMap ℂ (Mat (n * m))) c = c • (1 : Mat (n * m)) := Algebra.algebraMap_eq_smul_one c
      show WeilDeligneTheory.kr _ 1 = _
      have h3 := WeilDeligneTheory.kronecker_smul₂ c (1 : ℂ) (1 : Mat n) (1 : Mat m)
      rw [one_smul, mul_one, WeilDeligneTheory.kronecker_one₂] at h3
      rw [this, h2]; exact h3
       }
def krB (n : ℕ) : Mat m →ₐ[ℂ] Mat (n * m) :=
  { WeilDeligneTheory.krR (E := ℂ) (n' := m) n with
    commutes' := fun c => by
      have : (algebraMap ℂ (Mat m)) c = c • (1 : Mat m) := Algebra.algebraMap_eq_smul_one c
      have h2 : (algebraMap ℂ (Mat (n * m))) c = c • (1 : Mat (n * m)) := Algebra.algebraMap_eq_smul_one c
      show WeilDeligneTheory.kr 1 _ = _
      have h3 := WeilDeligneTheory.kronecker_smul₂ (1 : ℂ) c (1 : Mat n) (1 : Mat m)
      rw [one_smul, one_mul, WeilDeligneTheory.kronecker_one₂] at h3
      rw [this, h2]; exact h3
       }
lemma mv_eq {a : ℕ} (C : Mat a) : C.mulVecLin = Matrix.toLinAlgEquiv' C :=
  LinearMap.ext fun v => by simp [Matrix.toLinAlgEquiv'_apply]
lemma aeval_mv {a : ℕ} (C : Mat a) (p : Polynomial ℂ) :
    Polynomial.aeval C.mulVecLin p = Matrix.toLinAlgEquiv' (Polynomial.aeval C p) := by
  rw [mv_eq]
  exact Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin a)).toAlgHom C p
lemma isSemisimple_algHom_map {a b : ℕ} (f : Mat a →ₐ[ℂ] Mat b) {A : Mat a} (h : Module.End.IsSemisimple A.mulVecLin) :
    Module.End.IsSemisimple (f A).mulVecLin := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_
  have h0 : Polynomial.aeval A (minpoly ℂ A.mulVecLin) = 0 := by
    have := minpoly.aeval ℂ A.mulVecLin
    rw [aeval_mv] at this
    exact (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin a)).injective (by rw [this, map_zero])
  rw [aeval_mv, Polynomial.aeval_algHom_apply, h0, map_zero, map_zero]
lemma isSemisimple_kronecker {A : Mat n} {B : Mat m} (hA : Module.End.IsSemisimple A.mulVecLin)
    (hB : Module.End.IsSemisimple B.mulVecLin) : Module.End.IsSemisimple (WeilDeligneTheory.kr A B).mulVecLin := by
  have e : WeilDeligneTheory.kr A B = kroneckerOneAlgHom m A * krB n B := by
    show _ = WeilDeligneTheory.kr A 1 * WeilDeligneTheory.kr 1 B
    rw [← WeilDeligneTheory.kronecker_mul₂, mul_one, one_mul]
  have c : kroneckerOneAlgHom m A * krB n B = krB n B * kroneckerOneAlgHom m A := by
    show WeilDeligneTheory.kr A 1 * WeilDeligneTheory.kr 1 B = WeilDeligneTheory.kr 1 B * WeilDeligneTheory.kr A 1
    rw [← WeilDeligneTheory.kronecker_mul₂, ← WeilDeligneTheory.kronecker_mul₂, mul_one, one_mul, mul_one, one_mul]
  have cm : Commute (kroneckerOneAlgHom m A).mulVecLin (krB n B).mulVecLin := by
    show (kroneckerOneAlgHom m A).mulVecLin ∘ₗ (krB n B).mulVecLin = (krB n B).mulVecLin ∘ₗ (kroneckerOneAlgHom m A).mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, c]
  rw [e, Matrix.mulVecLin_mul]
  exact Module.End.IsSemisimple.mul_of_commute cm (isSemisimple_algHom_map _ hA) (isSemisimple_algHom_map _ hB)
def U0 (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) : WD x (n * m) where
  ρ := { toFun := fun w => WeilDeligneTheory.kr (V.ρ w) (V'.ρ w)
         map_one' := by simp [WeilDeligneTheory.kronecker_one₂]
         map_mul' := fun _ _ => by simp [WeilDeligneTheory.kronecker_mul₂] }
  N := WeilDeligneTheory.kr V.N 1 + WeilDeligneTheory.kr 1 V'.N
  smooth := (M.sm _ _).2 (WeilDeligneTheory.WeilDeligneRep₂.tensor₃ (M.fl V) (M.fl V')).smooth
  nil := Commute.isNilpotent_add ((WeilDeligneTheory.kronecker_mul₂ ..).symm.trans (Eq.trans (by simp) (WeilDeligneTheory.kronecker_mul₂ ..)))
    (V.nil.map (WeilDeligneTheory.krL m)) (V'.nil.map (WeilDeligneTheory.krR n))
  rel w := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, mul_add, add_mul, ← WeilDeligneTheory.kronecker_mul₂, V.rel, V'.rel, smul_add,
      mul_one, one_mul]
    rw [← mul_one (nrm 1 w), ← WeilDeligneTheory.kronecker_smul₂, mul_comm _ (1 : ℂ), ← WeilDeligneTheory.kronecker_smul₂, one_smul, one_smul, one_mul]
  ss w := isSemisimple_kronecker (V.ss w) (V'.ss w)
lemma fl_U0_eq_ten (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) : M.fl (U0 M V V') = WeilDeligneTheory.WeilDeligneRep₂.tensor₃ (M.fl V) (M.fl V') := rfl
lemma par_U0 (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) : M.par (U0 M V V') = tenP (M.par V) (M.par V') := by
  show (M.fl (U0 M V V')).par = _
  rw [fl_U0_eq_ten]; exact WeilDeligneTheory.par_tensor₂ _ _
lemma N_t0 (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    (U0 M V V').N *ᵥ t0 a b = t0 (V.N *ᵥ a) b + t0 a (V'.N *ᵥ b) := by
  show (WeilDeligneTheory.kr V.N 1 + WeilDeligneTheory.kr 1 V'.N) *ᵥ t0 a b = _
  rw [Matrix.add_mulVec, kronecker_mulVec_t0, kronecker_mulVec_t0, Matrix.one_mulVec, Matrix.one_mulVec]
lemma r_t0 (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) (w : x.W) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    (U0 M V V').ρ w *ᵥ t0 a b = t0 (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b) := kronecker_mulVec_t0 _ _ _ _
lemma eq_sum_smul_basisVec (a : Fin n → ℂ) : a = ∑ i, a i • es i := by
  ext k; simp [es, Finset.sum_apply, Pi.single_apply]
lemma exists_X {l : ℕ} (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) :
    ∃ X : Matrix (Fin l) (Fin (n * m)) ℂ, ∀ a b, X *ᵥ t0 a b = t a b := by
  refine ⟨Matrix.of fun p q => t (es (finProdFinEquiv.symm q).1) (es (finProdFinEquiv.symm q).2) p, fun a b => ?_⟩
  have key : t a b = ∑ i, ∑ j, (a i * b j) • t (es i) (es j) := by
    conv_lhs => rw [eq_sum_smul_basisVec a, eq_sum_smul_basisVec b]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  ext p
  rw [key]
  simp only [Matrix.mulVec, dotProduct, t0, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma iso_pureTripleTensor (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) (U : WD x (n * m))
    (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin (n * m) → ℂ)
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤)
    (ht : ∀ a b, U.N *ᵥ t a b = t (V.N *ᵥ a) b + t a (V'.N *ᵥ b) ∧
      ∀ w, U.ρ w *ᵥ t a b = t (V.ρ w *ᵥ a) (V'.ρ w *ᵥ b)) : (U0 M V V').Iso U := by
  obtain ⟨X, hX⟩ := exists_X t
  have hr : LinearMap.range X.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨t0 a b, hX a b⟩
  have hu : IsUnit X := Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 hr)
  obtain ⟨u, rfl⟩ := hu
  refine ⟨u, mat_ext fun a b => ?_, fun w => mat_ext fun a b => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, N_t0, Matrix.mulVec_add, hX, hX, (ht a b).1]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hX, r_t0, hX, (ht a b).2 w]
lemma isTensor_of_iso (M : LocalFieldModel x) (V : WD x n) (V' : WD x m) (U : WD x (n * m)) (h : (U0 M V V').Iso U) :
    V.IsTensorProductWD V' U := by
  obtain ⟨X, h1, h2⟩ := h
  have e : ∀ (A B : Mat (n * m)) (v : Fin (n * m) → ℂ), A * X.val = X.val * B → A *ᵥ (X.val *ᵥ v) = X.val *ᵥ (B *ᵥ v) :=
    fun A B v hh => by rw [Matrix.mulVec_mulVec, hh, ← Matrix.mulVec_mulVec]
  refine ⟨rfl, tensorVecBilin.compr₂ X.val.mulVecLin, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · have hsur : Function.Surjective X.val.mulVecLin := fun c =>
      ⟨X⁻¹.val *ᵥ c, by simp [Matrix.mulVec_mulVec]⟩
    rw [eq_top_iff]
    intro c _
    obtain ⟨v, rfl⟩ := hsur c
    have hv : v ∈ Submodule.span ℂ {c : Fin (n * m) → ℂ | ∃ a b, c = t0 a b} := by rw [span_t0]; trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      exact Submodule.subset_span ⟨a, b, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ (hy trivial) (hz trivial)
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ (hy trivial)
  · show U.N *ᵥ (X.val *ᵥ tensorVecBilin a b) = X.val *ᵥ tensorVecBilin _ b + X.val *ᵥ tensorVecBilin a _
    rw [e _ _ _ h1, tL_apply_eq_t0, N_t0, Matrix.mulVec_add]; rfl
  · show U.ρ w *ᵥ (X.val *ᵥ tensorVecBilin a b) = X.val *ᵥ tensorVecBilin _ _
    rw [e _ _ _ (h2 w), tL_apply_eq_t0, r_t0]; rfl
end WeilDeligneTensorProduct
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace WeilDeligneDictionary
theorem parameterTensorCompat_of_flat (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) : LocalCorrespondence.ParameterTensorCompat := by
  intro x M n m l V V' U
  have hp := WeilDeligneTensorProduct.par_U0 M V V'
  constructor
  · rintro ⟨rfl, t, hs, ht⟩
    rw [← hp]
    exact (((hI x M _).1 _ U).1 (WeilDeligneTensorProduct.iso_pureTripleTensor M V V' U t hs ht)).symm
  · intro h
    have hd : l = n * m := by
      have a := (((hF x M).2 l).1 U).2.1
      have b := (((hF x M).2 (n * m)).1 (WeilDeligneTensorProduct.U0 M V V')).2.1
      rw [h, ← hp, b] at a
      exact a.symm
    subst hd
    exact WeilDeligneTensorProduct.isTensor_of_iso M V V' U (((hI x M _).1 _ U).2 (hp.trans h.symm))
end WeilDeligneDictionary
end
end
section
open Matrix CharactersWithLocalConditions SymmetricPowerDeduction.Loc WeilDeligneTheory
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneIrreducibility
variable {n : ℕ} {x : Pt}

theorem multiset_eq_of_power_sums_eq₃ {S T : Multiset ℂ} (h : ∀ j : ℕ, (S.map (· ^ j)).sum = (T.map (· ^ j)).sum) : S = T := by
  have li : LinearIndependent ℂ (fun a : ℂ => (⇑(powersHom ℂ a) : Multiplicative ℕ → ℂ)) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective
  refine multiset_map_sum_injective li ?_
  funext j
  simp only [multiset_map_sum_apply₃, powersHom_apply]
  exact h j.toAdd
theorem roots_of_tr (A : Mat n ℂ) (R : Multiset ℂ) (h : ∀ j : ℕ, (A ^ j).trace = (R.map (· ^ j)).sum) :
    A.charpoly.roots = R := multiset_eq_of_power_sums_eq₃ fun j => by rw [← AutomorphicRepresentationsGL.tr_pow, h]
theorem card_roots_charpoly₃ (A : Mat n ℂ) : Multiset.card A.charpoly.roots = n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]; simp
theorem gauss (k : ℕ) : ∑ i ∈ Finset.range (k + 1), (i : ℝ) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
theorem seg_sum (k : ℕ) (t : ℝ) : ∑ i ∈ Finset.range (k + 1), (t + k / 2 - i) = (k + 1) * t := by
  rw [Finset.sum_sub_distrib, gauss]; simp; ring

theorem parameterCharacter_singleton (a : BoundedIrreducibleWeilCharacter x.k x.P) (k : ℕ) (t : ℝ) :
    chP x ({((a, k), t)} : Par x) = a.1 * seg x k t := by
  rw [chP]
  exact (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)
theorem character_eq_mul_segment_of_par_singleton (V : WeilDeligneRep₂ x.k x.P ℂ n) {a : BoundedIrreducibleWeilCharacter x.k x.P} {k : ℕ} {t : ℝ} (h : V.par = {((a, k), t)}) :
    ch V.ρ = a.1 * seg x k t := (WeilDeligneTheory.P.character_par V).symm.trans (by rw [h]; exact parameterCharacter_singleton a k t)
theorem norm_det (V : WeilDeligneRep₂ x.k x.P ℂ n) {a : BoundedIrreducibleWeilCharacter x.k x.P} {k : ℕ} {t : ℝ} (h : V.par = {((a, k), t)}) (g : x.W) :
    ‖(V.ρ g).det‖ = ‖nrm x.k x.P ((n : ℂ) * t) g‖ := by
  obtain ⟨m, ρ, -, -, b, e⟩ := a.2
  set c : ℕ → ℂ := fun i => nrm x.k x.P ((t : ℂ) + k / 2 - i) g with hc
  set R : Multiset ℂ := (Multiset.range (k + 1)).bind fun i => (ρ g).charpoly.roots.map (c i * ·) with hR
  have cp : ∀ (s : ℂ) (j : ℕ), nrm x.k x.P s ((g ^ j : x.W) : G) = nrm x.k x.P s g ^ j := fun s j =>
    map_pow (weilNormHom weil x s) g j
  have tr : ∀ j : ℕ, (V.ρ g ^ j).trace = (R.map (· ^ j)).sum := fun j => by
    have h1 : (V.ρ (g ^ j)).trace = a.1 ((g ^ j : x.W) : G) * seg x k t ((g ^ j : x.W) : G) := by
      have := congrFun (character_eq_mul_segment_of_par_singleton V h) ((g ^ j : x.W) : G)
      rw [ch, subgroupExtendByZero_of_mem₂ _ (Subtype.prop _)] at this
      exact this
    have h2 : a.1 ((g ^ j : x.W) : G) = (ρ g ^ j).trace := by
      rw [e, ch, subgroupExtendByZero_of_mem₂ _ (Subtype.prop _)]
      exact congrArg Matrix.trace (map_pow ρ g j)
    rw [← map_pow, h1, h2, AutomorphicRepresentationsGL.tr_pow, hR, Multiset.map_bind, Multiset.sum_bind]
    simp only [seg, Finset.sum_apply, cp, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  have e1 := roots_of_tr _ _ tr
  have cd : n = (k + 1) * m := by
    have := congrArg Multiset.card e1
    rw [card_roots_charpoly₃] at this
    simpa [hR, Multiset.card_bind, card_roots_charpoly₃, Function.comp_def, add_mul, add_comm] using this
  have d : (V.ρ g).det = ∏ i ∈ Finset.range (k + 1), c i ^ m * (ρ g).det := by
    rw [Matrix.det_eq_prod_roots_charpoly, e1, hR, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_roots_charpoly₃, Multiset.map_id',
      ← Matrix.det_eq_prod_roots_charpoly]
  have hq : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
  have c1 : ∏ i ∈ Finset.range (k + 1), ‖c i‖ = (x.q : ℝ) ^ ((deg x.k x.P g : ℝ) * ((k + 1) * t)) := by
    rw [← seg_sum, Finset.mul_sum, Real.rpow_sum_of_pos hq]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hc]
    simp only [norm_nrm weil]
    simp
  rw [d, norm_prod]
  simp only [norm_mul, norm_pow, AutomorphicRepresentationsGL.Ld.det_bdd b g, mul_one]
  rw [Finset.prod_pow, c1, norm_nrm weil, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, cd]
  congr 1
  simp
  ring

theorem n_zero (V : WeilDeligneRep₂ x.k x.P ℂ n) (hi : Irred V.ρ) : V.N = 0 := by
  rcases hi.2 (LinearMap.ker V.N.mulVecLin) fun g v hv => by
    have := congrArg (· *ᵥ v) (V.rel g)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec] at *
    rw [hv, Matrix.mulVec_zero, eq_comm, smul_eq_zero_iff_right (WeilDeligneTheory.P.nu_ne ℂ x _)] at this
    exact this
    with e | e
  · have : Nonempty (Fin n) := ⟨⟨0, hi.1⟩⟩
    exact absurd (Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 e)) V.nil.not_isUnit
  · exact ext_mv fun v => by simpa using e.ge (Submodule.mem_top (x := v))
theorem par_of_irr (V : WeilDeligneRep₂ x.k x.P ℂ n) (i : Irred V.ρ) : ∃ a t, V.par = {((a, 0), t)} := by
  obtain ⟨⟨a, t⟩, e⟩ := irr_form' weil V.smooth i
  refine ⟨a, t, ?_⟩
  have d : dec x.k x.P (ch V.ρ) = {(a, t)} := character_decomposition.inj x (by
    simpa [e] using character_decomposition.ex x n (ch V.ρ) ⟨V.ρ, V.smooth, rfl⟩)
  rw [WeilDeligneTheory.P.par_N0 V (n_zero V i), parameterOfCharacter, d]
  rfl
theorem irr_of_par (V : WeilDeligneRep₂ x.k x.P ℂ n) {c : BoundedIrreducibleWeilCharacter x.k x.P} {z : ℝ} (h : V.par = {((c, 0), z)}) : Irred V.ρ := by
  have h1 := character_eq_mul_segment_of_par_singleton V h
  obtain ⟨m, ρ, -, i, -, e⟩ := c.2
  have h2 : ch V.ρ = ch (twR (weilNormHom weil x z) ρ) := by
    rw [h1, character_twist_weilNormHom, ← e]; simp [seg]
  exact irred_of_trace_mem_irreducibleCharacters ⟨m, _, i.tw _, subgroupExtendByZero_inj h2⟩
end WeilDeligneDictionary.WeilDeligneIrreducibility
open MeasureTheory LocalCorrespondence LocalCorrespondence.LF
namespace WeilDeligneDictionary.WeilDeligneIrreducibility
variable {x : LF} {n : ℕ}
theorem flat_rho_apply_weilIso (M : LocalFieldModel x) (V : WD x n) (w : x.W) : (M.fl V).ρ (M.θ w) = V.ρ w := by simp [LocalFieldModel.fl]
theorem irr_iff (M : LocalFieldModel x) (V : WD x n) : V.Irr ↔ WeilDeligneTheory.Irred (M.fl V).ρ :=
  ⟨fun h => ⟨h.1, fun S hS => h.2 S fun w a ha => by simpa [flat_rho_apply_weilIso] using hS (M.θ w) a ha⟩,
    fun h => ⟨h.1, fun S hS => h.2 S fun g a ha => hS _ a ha⟩⟩
end WeilDeligneDictionary.WeilDeligneIrreducibility
namespace WeilDeligneDictionary
theorem pIrr : Flat → ParameterIrreducibleCompat := fun _ x M n V => by
  rw [WeilDeligneIrreducibility.irr_iff M V]
  exact ⟨fun h => WeilDeligneIrreducibility.par_of_irr _ h, fun ⟨_, _, h⟩ => WeilDeligneIrreducibility.irr_of_par _ h⟩
theorem pSp (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) (hR : ParameterIrreducibleCompat) (hS : ParameterSpecialCompat) : LocalCorrespondence.PSp := fun x M => ⟨hR x M, hS x M, fun n U t => by
  have nd : ∀ {a k t'}, M.par U = {((a, k), t')} → ∀ w, ‖(U.ρ w).det‖ = ‖nrm (n * t') w‖ := fun {a k t'} e w => by
    have := WeilDeligneIrreducibility.norm_det (M.fl U) e (M.θ w)
    rwa [WeilDeligneIrreducibility.flat_rho_apply_weilIso, (hF x M).1] at this
  constructor
  · rintro ⟨⟨m, k, V, hV, hsp⟩, hd⟩
    obtain ⟨a, t', e⟩ := (hR x M m V).1 hV
    have e2 := (hS x M m n k V U a t' e).1 hsp
    have hn : 0 < n := by rw [hsp.1]; exact Nat.mul_pos (Nat.succ_pos k) hV.1
    have hq : (1 : ℝ) < M.pt.q := by exact_mod_cast (WeilDeligneTheory.weil.phi M.pt).2.2.1
    let F : M.pt.W := ⟨_, (WeilDeligneTheory.weil.phi M.pt).1⟩
    have dF : WeilDeligneTheory.deg M.pt.k M.pt.P F = -1 := (WeilDeligneTheory.weil.phi M.pt).2.1
    have h1 := (nd e2 (M.θ.symm F)).symm.trans (hd (M.θ.symm F))
    rw [← (hF x M).1, ← (hF x M).1, MulEquiv.apply_symm_apply, WeilDeligneTheory.norm_nrm WeilDeligneTheory.weil, WeilDeligneTheory.norm_nrm WeilDeligneTheory.weil, dF,
      Real.rpow_right_inj (by linarith) hq.ne'] at h1
    have ht : t' = t := by
      simp at h1
      exact h1.resolve_right hn.ne'
    exact ⟨(a, k), by rw [e2, ht]; rfl⟩
  · rintro ⟨⟨a, k⟩, e⟩
    obtain ⟨V, hV⟩ := (hI x M _).2 {((a, 0), t)} rfl
    exact ⟨⟨_, k, V, (hR x M _ V).2 ⟨a, t, hV⟩, (hS x M _ n k V U a t hV).2 e⟩, nd e⟩⟩
end WeilDeligneDictionary
end
end
section
open scoped Classical Matrix
open Module Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneSpecial
section WeilParameterSide
open CharactersWithLocalConditions GaloisComparison WeilDeligneTheory WeilDeligneTheory.P

theorem isSemisimple_diagonal {n : ℕ} (d : Fin n → ℂ) : Module.End.IsSemisimple (Matrix.diagonal d).mulVecLin := by
  classical
  let p : Polynomial ℂ := ∏ c ∈ Finset.univ.image d, (Polynomial.X - Polynomial.C c)
  have hs : p.Separable := Polynomial.separable_prod_X_sub_C_iff'.2 (fun _ _ _ _ h => h)
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree ?_
  have e1 : Polynomial.aeval (Matrix.diagonal d) p = 0 := by
    have : Matrix.diagonal d = Matrix.diagonalAlgHom ℂ d := rfl
    rw [this, Polynomial.aeval_algHom_apply]
    have : Polynomial.aeval d p = 0 := by
      funext i
      have h2 := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i) d p
      have h3 : Polynomial.eval (d i) p = 0 := by
        simp only [p, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h3] using h2.symm
    rw [this, map_zero]
  have e2 := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom (Matrix.diagonal d) p
  change Polynomial.aeval (Matrix.toLinAlgEquiv' (Matrix.diagonal d)) p = 0
  have e3 := e2
  simp only [AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, e1, map_zero] at e3
  exact e3
theorem nrm_sh (x : Pt) (w : G) (z : ℂ) :
    nrm x.k x.P z w = (qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P (z - 1) w := by
  have := congrFun (nrm_add weil x 1 (z - 1)) w
  rw [add_sub_cancel] at this
  rw [this]; simp [nrm]
def spW (x : Pt) (j : ℕ) : WeilDeligneRep₂ x.k x.P ℂ (j + 1) where
  ρ := { toFun := fun w => Matrix.diagonal fun i => weilNormHom weil x (j / 2 - i.val) w
         map_one' := by simp
         map_mul' := fun a b => by simp [Matrix.diagonal_mul_diagonal] }
  N := JordanBlock₄ (j + 1) ℂ
  smooth := ⟨⊥, inferInstance, fun g a _ => by simp [weilNormHom, nrm_I weil x _ a]⟩
  nil := ⟨_, jordanBlock_pow_eq_zero⟩
  rel := fun w => by
    ext a b
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.of_apply, weilNormHom, smul_eq_mul]
    split_ifs with h
    · rw [h, nrm_sh x w (j / 2 - a.val)]; simp [sub_sub]
    · simp
theorem specialRep_rho (x : Pt) (j : ℕ) (w : x.W) :
    (spW x j).ρ w = Matrix.diagonal fun i : Fin (j + 1) => nrm x.k x.P ((j : ℂ) / 2 - i.val) w := rfl
theorem specialRep_monodromy (x : Pt) (j : ℕ) : (spW x j).N = JordanBlock₄ (j + 1) ℂ := rfl
theorem specialRep_frobeniusSemisimple (x : Pt) (j : ℕ) : (spW x j).IsFrobeniusSemisimple := fun w _ => by
  rw [specialRep_rho]; exact isSemisimple_diagonal _
theorem specialRep_par (x : Pt) (j : ℕ) : (spW x j).par = {((trivialIrreducibleWeilCharacter x.k x.P, j), 0)} := by
  obtain ⟨a, z, -, h⟩ := (isSp_iff_par_eq_singleton (spW x j)).1 ⟨spW x j, isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero j.succ_pos (spW x j) (fun σ hσ => by
    simp [spW, weilNormHom, nrm_I weil x _ hσ]) fun h => by
      have := congrFun (congrFun h 0) (Fin.last j)
      rw [specialRep_monodromy, jordanBlock_pow_apply] at this; simp at this⟩
  have e := character_par (spW x j)
  rw [h] at e
  have : ((range (j + 1)).val.map fun i : ℕ => (a, z + j / 2 - i)) =
      (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) := (dec' weil).inj x (by
    funext g
    have e : ({a.1 * seg x j z} : Multiset (G → ℂ)).sum g = _ := congrFun e g
    simp only [Multiset.map_map, multiset_map_sum_apply₃]
    change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _
    by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      simp only [ch, subgroupExtendByZero_coe, specialRep_rho, Matrix.trace_diagonal,
        Fin.sum_univ_eq_sum_range (fun i => nrm x.k x.P (j / 2 - i) g)] at e
      simpa [seg, Finset.sum_apply, mul_sum, trivialIrreducibleWeilCharacter_apply g.2] using e
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg])
  have h1 : (a, z + j / 2 - (0 : ℕ)) ∈ (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) :=
    this ▸ Multiset.mem_map_of_mem _ (mem_range.2 j.succ_pos)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  have h2 := congrArg (fun M => (M.map Prod.snd).sum) this
  simp only [Multiset.map_map] at h2
  change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _ at h2
  simp only [Function.comp_apply, add_sub_assoc, sum_add_distrib, add_eq_right, sum_const, card_range,
    smul_eq_zero, Nat.add_one_ne_zero, false_or] at h2
  rw [h, h2, show a = trivialIrreducibleWeilCharacter x.k x.P from (Prod.ext_iff.1 hi).1.symm]
end WeilParameterSide
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LF} {m n k : ℕ}

theorem mv0 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℂ} (h : A.mulVecLin = 0) : A = 0 :=
  Matrix.mulVec_injective (funext fun v => by simpa using LinearMap.congr_fun h v)

theorem N_zero (V : WD x m) (h : V.Irr) (hν : ∀ w : x.W, nrm 1 w ≠ 0) : V.N = 0 := by
  have hm := h.1
  have hst : ∀ w : x.W, ∀ a ∈ LinearMap.range V.N.mulVecLin, V.ρ w *ᵥ a ∈ LinearMap.range V.N.mulVecLin := by
    rintro w _ ⟨b, rfl⟩
    refine ⟨(nrm 1 w) • (V.ρ w *ᵥ b), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, V.rel w, Matrix.smul_mulVec]
  rcases h.2 _ hst with e | e
  · exact mv0 (LinearMap.range_eq_bot.1 e)
  · exfalso
    have hs : Function.Surjective V.N.mulVec := fun y => by
      have : y ∈ LinearMap.range V.N.mulVecLin := e ▸ Submodule.mem_top
      exact this
    have hu : IsUnit V.N := Matrix.mulVec_surjective_iff_isUnit.1 hs
    obtain ⟨p, hp⟩ := V.nil
    have h0 := hu.pow p
    rw [hp] at h0
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact not_isUnit_zero h0

theorem rho_pow (U : WD x n) (w : x.W) (i : ℕ) : U.ρ w * U.N ^ i = (nrm 1 w) ^ i • (U.N ^ i * U.ρ w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, mul_assoc, U.rel, Matrix.mul_smul, smul_smul, pow_succ]
    simp only [mul_assoc]

theorem B_rel {V : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ} {c : ℂ} (w : x.W)
    (h : U.ρ w * j = c • (j * V.ρ w)) (i : ℕ) :
    U.ρ w * (U.N ^ i * j) = ((nrm 1 w) ^ i * c) • ((U.N ^ i * j) * V.ρ w) := by
  rw [← Matrix.mul_assoc, rho_pow, Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc]

theorem inj_of {V : WD x m} {U : WD x n} {j : Matrix (Fin n) (Fin m) ℂ} (hV : V.Irr)
    (c : x.W → ℂ) (hc : ∀ w, c w ≠ 0) (h : ∀ w, U.ρ w * j = c w • (j * V.ρ w))
    (hν : ∀ w : x.W, nrm 1 w ≠ 0) (l : ℕ) (hl : U.N ^ l * j ≠ 0) (a : Fin m → ℂ)
    (ha : (U.N ^ l * j) *ᵥ a = 0) : a = 0 := by
  have hst : ∀ w : x.W, ∀ a ∈ LinearMap.ker (U.N ^ l * j).mulVecLin,
      V.ρ w *ᵥ a ∈ LinearMap.ker (U.N ^ l * j).mulVecLin := by
    intro w a ha
    have ha' : (U.N ^ l * j) *ᵥ a = 0 := ha
    have e := congrArg (· *ᵥ a) (B_rel w (h w) l)
    simp only [← Matrix.mulVec_mulVec, ha', Matrix.mulVec_zero, Matrix.smul_mulVec] at e
    have h0 := (smul_eq_zero.1 e.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (hν w)) (hc w))
    show (U.N ^ l * j) *ᵥ (V.ρ w *ᵥ a) = 0
    rw [← Matrix.mulVec_mulVec]
    exact h0
  rcases hV.2 _ hst with e | e
  · have : a ∈ LinearMap.ker (U.N ^ l * j).mulVecLin := ha
    rw [e] at this
    exact this
  · exact absurd (mv0 (LinearMap.ker_eq_top.1 e)) hl

theorem top_zero {N : Mat n} (hN : IsNilpotent N) {j : Matrix (Fin n) (Fin m) ℂ} (hm : 0 < m)
    (hn : n = (k + 1) * m)
    (hinj : ∀ l, N ^ l * j ≠ 0 → ∀ a : Fin m → ℂ, (N ^ l * j) *ᵥ a = 0 → a = 0) : N ^ (k + 1) * j = 0 := by
  by_contra hk
  have hex : ∃ p, N ^ p * j = 0 := by
    obtain ⟨p, hp⟩ := hN
    exact ⟨p, by rw [hp, Matrix.zero_mul]⟩
  have hp := Nat.find_spec hex
  have hmin := fun q (h : q < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = p at hp hmin
  have norms_le_uniformBound : ∀ q, p ≤ q → N ^ q * j = 0 := fun q h => by
    rw [show q = (q - p) + p by omega, pow_add, Matrix.mul_assoc, hp, Matrix.mul_zero]
  have hkp : k + 1 < p := by
    by_contra h
    exact hk (norms_le_uniformBound _ (by omega))
  obtain ⟨l, rfl⟩ : ∃ l, p = l + 1 := ⟨p - 1, by omega⟩
  have hl := hmin l (by omega)
  let φ : (Fin (l + 1) → Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ i : Fin (l + 1), (N ^ i.val * j).mulVecLin ∘ₗ LinearMap.proj i
  have hφ : ∀ a, φ a = ∑ i : Fin (l + 1), (N ^ i.val * j) *ᵥ a i := fun a => by
    simp [φ, LinearMap.sum_apply]
  have hi : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun a ha => ?_
    have key : ∀ i (hi : i < l + 1), a ⟨i, hi⟩ = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        refine hinj l hl _ ?_
        have e := congrArg (fun v => (N ^ (l - i)) *ᵥ v) ha
        simp only [hφ, Matrix.mulVec_zero, Matrix.mulVec_sum, Matrix.mulVec_mulVec] at e
        rw [Finset.sum_eq_single ⟨i, hi⟩] at e
        · rw [← Matrix.mul_assoc, ← pow_add, show l - i + i = l by omega] at e
          exact e
        · intro b _ hb
          rcases lt_or_gt_of_ne (fun h => hb (Fin.ext h) : b.val ≠ i) with h | h
          · rw [ih b.val h b.2, Matrix.mulVec_zero]
          · rw [← Matrix.mul_assoc, ← pow_add, norms_le_uniformBound _ (by omega), Matrix.zero_mulVec]
        · simp
    funext i
    exact key i.val i.2
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  have hd' : (l + 1) * m ≤ n := by simpa [Module.finrank_pi_fintype] using hd
  have h2 : (k + 2) * m ≤ (l + 1) * m := Nat.mul_le_mul_right m (by omega)
  subst hn
  nlinarith
end WeilDeligneDictionary.WeilDeligneSpecial
end
end
section
open scoped Classical Matrix
open Module Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneSpecial
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LF} {m n k : ℕ}

theorem jordanBlock_pow_mulVec_single_last (l : Fin (k + 1)) :
    (WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ ^ (k - l.val)) *ᵥ (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℂ) = Pi.single l 1 := by
  funext c
  have hl := l.2
  have hc := c.2
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, WeilDeligneTheory.jordanBlock_pow_apply, Fin.val_last, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
theorem jordanBlock_mulVec_castSucc (b : Fin (k + 1) → ℂ) (i : Fin k) : (WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ *ᵥ b) i.castSucc = b i.succ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i.succ]
  · simp
  · intro d _ hd
    have : d.val ≠ i.val + 1 := fun h => hd (Fin.ext h)
    simp [this]
  · simp
theorem jordanBlock_mulVec_last (b : Fin (k + 1) → ℂ) : (WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ *ᵥ b) (Fin.last k) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : d.val ≠ k + 1 := by omega
  simp [this]
theorem sum_single (b : Fin (k + 1) → ℂ) : b = ∑ l, b l • (Pi.single l 1 : Fin (k + 1) → ℂ) := by
  funext c
  simp [Finset.sum_apply, Pi.single_apply]

theorem isSpecial_of_isTensor {V : WD x m} {S : WD x (k + 1)} {U : WD x n} (hVN : V.N = 0) (hSN : S.N = WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ)
    (hSρ : ∀ w, S.ρ w = Matrix.diagonal fun i : Fin (k + 1) => nrm ((k : ℂ) / 2 - i.val) w)
    (h : V.IsTensorProductWD S U) : V.IsSpecialTwist k U := by
  obtain ⟨hl, t, hsp, hN⟩ := h
  let e : Fin (k + 1) → ℂ := Pi.single (Fin.last k) 1
  let j : Matrix (Fin n) (Fin m) ℂ := LinearMap.toMatrix' (t.flip e)
  have hj : ∀ a, j *ᵥ a = t a e := fun a => by simp [j, LinearMap.toMatrix'_mulVec]
  have hp : ∀ i a b, (U.N ^ i) *ᵥ t a b = t a ((S.N ^ i) *ᵥ b) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro a b
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, (hN a _).1, hVN, pow_succ', ← Matrix.mulVec_mulVec]
      simp
  refine ⟨by rw [hl, mul_comm], j, ?_, fun w => ?_⟩
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    have hb := sum_single b
    rw [hb, map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem (k - l.val) ⟨a, ?_⟩
    rw [← jordanBlock_pow_mulVec_single_last l, ← hSN, ← hp, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hj]
  · refine Matrix.mulVec_injective (funext fun a => ?_)
    rw [← Matrix.mulVec_mulVec, hj, (hN a e).2 w, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hj]
    have : S.ρ w *ᵥ e = nrm (-k / 2) w • e := by
      funext c
      rw [hSρ, Matrix.mulVec_diagonal]
      by_cases hc : c = Fin.last k
      · subst hc
        simp only [Pi.smul_apply, smul_eq_mul, Fin.val_last]
        congr 2
        ring
      · simp [e, hc]
    rw [this, map_smul]

theorem isTen_of_range_top_of_pow_eq_zero {V : WD x m} {S : WD x (k + 1)} {U : WD x n} (hVN : V.N = 0) (hSN : S.N = WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ)
    (hSρ : ∀ w, S.ρ w = Matrix.diagonal fun i : Fin (k + 1) => nrm ((k : ℂ) / 2 - i.val) w)
    (hcmp : ∀ (w : x.W) (l : Fin (k + 1)), nrm 1 w ^ (k - l.val) * nrm (-k / 2) w = nrm ((k : ℂ) / 2 - l.val) w)
    (hn : n = (k + 1) * m) (j : Matrix (Fin n) (Fin m) ℂ)
    (hsp : ⨆ i : ℕ, LinearMap.range (U.N ^ i * j).mulVecLin = ⊤)
    (hρ : ∀ w, U.ρ w * j = nrm (-k / 2) w • (j * V.ρ w)) (htop : U.N ^ (k + 1) * j = 0) : V.IsTensorProductWD S U := by
  let t : (Fin m → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin n → ℂ :=
    LinearMap.mk₂ ℂ (fun a b => ∑ l, b l • ((U.N ^ (k - l.val) * j) *ᵥ a))
      (fun a a' b => by simp only [Matrix.mulVec_add, smul_add, Finset.sum_add_distrib])
      (fun c a b => by simp only [Matrix.mulVec_smul, Finset.smul_sum, smul_comm c])
      (fun a b b' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib])
      (fun c a b => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum])
  have ht : ∀ a b, t a b = ∑ l, b l • ((U.N ^ (k - l.val) * j) *ᵥ a) := fun _ _ => rfl
  refine ⟨by rw [hn, mul_comm], t, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    by_cases hi : i ≤ k
    · refine Submodule.subset_span ⟨a, Pi.single ⟨k - i, by omega⟩ 1, ?_⟩
      rw [ht, Finset.sum_eq_single ⟨k - i, by omega⟩]
      · simp [show k - (k - i) = i by omega]
      · intro d _ hd
        simp [hd]
      · simp
    · have : U.N ^ i * j = 0 := by
        rw [show i = (i - (k + 1)) + (k + 1) by omega, pow_add, Matrix.mul_assoc, htop, Matrix.mul_zero]
      simp [this]
  · rw [hVN]
    simp only [Matrix.zero_mulVec, map_zero, LinearMap.zero_apply, zero_add, ht, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := k), hSN, jordanBlock_mulVec_last, zero_smul, add_zero]
    have h0 : U.N ^ (k - (0 : Fin (k + 1)).val + 1) * j = 0 := by simpa using htop
    rw [h0, Matrix.zero_mulVec, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jordanBlock_mulVec_castSucc, show k - i.succ.val + 1 = k - i.castSucc.val by
      have := i.2
      simp only [Fin.val_succ, Fin.val_castSucc]; omega]
  · simp only [ht, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [B_rel w (hρ w), Matrix.smul_mulVec, hSρ, Matrix.mulVec_diagonal, ← hcmp, smul_smul, mul_comm (b l)]

theorem tenP_irr0_param (M : LocalFieldModel x) (a : WeilDeligneTheory.BoundedIrreducibleWeilCharacter M.pt.k M.pt.P) (k : ℕ) (t : ℝ) :
    SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locOf M.pt) {((a, 0), t)} {((WeilDeligneTheory.trivialIrreducibleWeilCharacter M.pt.k M.pt.P, k), 0)} = {((a, k), t)} := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil M.pt (funext fun s => funext fun g => ?_)
  rw [WeilDeligneTheory.z_tenP WeilDeligneTheory.weil]
  have z1 : ∀ b : WeilDeligneTheory.IrrF M.pt × ℝ, WeilDeligneTheory.Z M.pt ({b} : WeilDeligneTheory.Par M.pt) s g = WeilDeligneTheory.TwistedIrreducibleInvariant M.pt b s g :=
    fun b => congrFun (congrFun (WeilDeligneTheory.Z_single M.pt b) s) g
  refine (congrArg₂ (· * ·) (z1 _) (z1 _)).trans (Eq.trans ?_ (z1 _).symm)
  by_cases hg : g ∈ M.pt.W
  · simp [WeilDeligneTheory.TwistedIrreducibleInvariant, WeilDeligneTheory.trivialIrreducibleWeilCharacter_apply hg]
  · simp [WeilDeligneTheory.TwistedIrreducibleInvariant, WeilDeligneTheory.BoundedIrreducibleWeilCharacter.not_mem _ hg]
end WeilDeligneDictionary.WeilDeligneSpecial
namespace WeilDeligneDictionary
open LocalCorrespondence LocalCorrespondence.LF
theorem parameterSpecialCompat_of_tensorCompat : Flat → LocalCorrespondence.WeilDeligneParameterBijection → ParameterIrreducibleCompat → LocalCorrespondence.ParameterTensorCompat → ParameterSpecialCompat := by
  intro hF _ hR hT x M m n k V U a t hV
  have fl := hF x M
  obtain ⟨S, hS⟩ := (fl.2 (k + 1)).2 (WeilDeligneSpecial.spW M.pt k) (WeilDeligneSpecial.specialRep_frobeniusSemisimple _ k)
  have hSN : S.N = WeilDeligneTheory.JordanBlock₄ (k + 1) ℂ := (congrArg WeilDeligneTheory.WeilDeligneRep₂.N hS).trans (WeilDeligneSpecial.specialRep_monodromy _ _)
  have hSρ : ∀ w, S.ρ w = Matrix.diagonal fun i : Fin (k + 1) => nrm ((k : ℂ) / 2 - i.val) w := fun w => by
    have e := congrArg (fun T : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ (k + 1) => T.ρ (M.θ w)) hS
    simp only [WeilDeligneSpecial.specialRep_rho, fl.1] at e
    simpa [LocalFieldModel.fl] using e
  have hpar : M.par S = {((WeilDeligneTheory.trivialIrreducibleWeilCharacter M.pt.k M.pt.P, k), 0)} := (congrArg WeilDeligneTheory.WeilDeligneRep₂.par hS).trans (WeilDeligneSpecial.specialRep_par _ _)
  have hne : ∀ (s : ℂ) (w : x.W), nrm s w ≠ 0 := fun s w => by
    rw [← fl.1]; exact WeilDeligneTheory.nrm_ne WeilDeligneTheory.weil M.pt _ _
  have hcmp : ∀ (w : x.W) (l : Fin (k + 1)), nrm 1 w ^ (k - l.val) * nrm (-k / 2) w =
      nrm ((k : ℂ) / 2 - l.val) w := fun w l => by
    have hl := l.2
    rw [← fl.1, ← fl.1, ← fl.1, ← WeilDeligneTheory.nrm_nat WeilDeligneTheory.weil M.pt]
    refine (congrFun (WeilDeligneTheory.nrm_add WeilDeligneTheory.weil M.pt _ _) _).symm.trans ?_
    congr 1
    rw [Nat.cast_sub (by omega)]
    ring
  have irr : V.Irr := (hR x M m V).2 ⟨a, t, hV⟩
  have hVN := WeilDeligneSpecial.N_zero V irr (hne 1)
  rw [← WeilDeligneSpecial.tenP_irr0_param M a k t, ← hV, ← hpar, ← hT x M m (k + 1) n V S U]
  constructor
  · rintro ⟨hn, j, hsp, hρ⟩
    exact WeilDeligneSpecial.isTen_of_range_top_of_pow_eq_zero hVN hSN hSρ hcmp hn j hsp hρ (WeilDeligneSpecial.top_zero U.nil irr.1 hn
      (WeilDeligneSpecial.inj_of irr _ (hne _) hρ (hne 1)))
  · exact WeilDeligneSpecial.isSpecial_of_isTensor hVN hSN hSρ
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
namespace WeilDeligneTempered
variable {x : LF} {n : ℕ}
theorem inv_top (V : WD x n) : V.inv = ⊤ ↔ ∀ w, deg w = 0 → V.ρ w = 1 := by
  constructor
  · intro h w hw
    refine sub_eq_zero.1 ?_
    ext i j
    have m : (Pi.single j 1 : Fin n → ℂ) ∈ V.inv := h ▸ Submodule.mem_top
    have m2 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m w) hw
    have := congrFun (LinearMap.mem_ker.1 m2) i
    simpa [Matrix.one_apply, Pi.single_apply] using this
  · intro h
    refine eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
    simp [h w hw]
theorem unr_iff (M : LocalFieldModel x) (V : WD x n) : V.Unr ↔ (M.fl V).N = 0 ∧
    ∀ g : M.pt.W, (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P → (M.fl V).ρ g = 1 := by
  have key : ∀ g : M.pt.W, (g : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P ↔ deg (M.θ.symm g) = 0 := fun g => by
    have := M.deg (M.θ.symm g)
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]
    exact ((WeilDeligneTheory.weil.ker M.pt g g.2).1).symm
  refine ⟨fun h => ⟨h.1, fun g hg => ?_⟩, fun h => ⟨h.1, (inv_top V).2 fun w hw => ?_⟩⟩
  · exact (inv_top V).1 h.2 _ ((key g).1 hg)
  · have := h.2 (M.θ w) ((key _).2 (by simpa using hw))
    simpa [LocalFieldModel.fl] using this
theorem nrm_zero (w : x.W) : nrm 0 w = 1 := by simp [nrm]
theorem enum {α : Type} (m : Multiset α) : ∃ (k : ℕ) (a : Fin k → α), m = ∑ i, {a i} := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp⟩
  | cons b m ih =>
    obtain ⟨k, a, rfl⟩ := ih
    exact ⟨k + 1, Fin.cons b a, by simp [Fin.sum_univ_succ, Multiset.singleton_add]⟩
theorem split (I : LocalCorrespondence.WeilDeligneParameterBijection) (S : LocalCorrespondence.PSum) (M : LocalFieldModel x) (V : WD x n) :
    ∃ (k : ℕ) (d : Fin k → ℕ) (U : ∀ i, WD x (d i)) (a : Fin k → WeilDeligneTheory.IrrF M.pt × ℝ),
      (∀ i, M.par (U i) = {a i}) ∧ (∀ i, a i ∈ M.par V) ∧ WD.IsSum U 0 V := by
  obtain ⟨k, a, e⟩ := enum (M.par V)
  have hU := fun i => (I x M (parameterDim ({a i} : WeilDeligneTheory.Par M.pt))).2 {a i} rfl
  choose U hU using hU
  refine ⟨k, _, U, a, hU, fun i => ?_, ?_⟩
  · rw [e]
    exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  · have := (S x M (Fin k) _ U (fun _ => 0) n V).2 (by
      rw [e]
      exact Finset.sum_congr rfl fun i _ => by simp [hU, shift])
    have e0 : (fun i : Fin k => (((fun _ => 0 : Fin k → ℝ) i : ℝ) : ℂ)) = 0 := by
      funext i; simp
    rwa [e0] at this
theorem ent_mul {l m r : Type} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m r ℂ) {C D : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ C) (hB : ∀ i j, ‖B i j‖ ≤ D) (i : l) (j : r) :
    ‖(A * B) i j‖ ≤ Fintype.card m * (C * D) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (C * D) fun k _ => ?_).trans (by simp)
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))
theorem ent_fix {l m : Type} [Fintype l] [Fintype m] (A : Matrix l m ℂ) : ∃ C, ∀ i j, ‖A i j‖ ≤ C :=
  ⟨∑ i, ∑ j, ‖A i j‖, fun i j =>
    (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))⟩
def bdS (V : WD x n) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∃ C : ℝ, ∀ w k, ‖(V.ρ w *ᵥ v) k‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun w k => ?_⟩
    rw [Matrix.mulVec_add]
    exact (norm_add_le _ _).trans (add_le_add (hC w k) (hD w k))
  smul_mem' := by
    rintro c a ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun w k => ?_⟩
    rw [Matrix.mulVec_smul, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC w k) (norm_nonneg _)
theorem bdd_of_top (V : WD x n) (h : bdS V = ⊤) : ∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C := by
  have m : ∀ l : Fin n, ∃ C : ℝ, ∀ w k, ‖(V.ρ w *ᵥ Pi.single l 1) k‖ ≤ C := fun l =>
    (h ▸ Submodule.mem_top : (Pi.single l 1 : Fin n → ℂ) ∈ bdS V)
  choose C hC using m
  refine ⟨∑ l, |C l|, fun w i j => ?_⟩
  have := hC j w i
  rw [Matrix.mulVec_single_one] at this
  exact this.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
theorem bdd_sum {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (V : WD x n) (h : WD.IsSum U 0 V)
    (hb : ∀ i, ∃ C, ∀ w a b, ‖(U i).ρ w a b‖ ≤ C) : ∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C := by
  obtain ⟨-, j, h1, h2⟩ := h
  refine bdd_of_top V (eq_top_iff.2 (h1 ▸ iSup_le fun i => ?_))
  rintro _ ⟨u, rfl⟩
  obtain ⟨C, hC⟩ := hb i
  obtain ⟨A, hA⟩ := ent_fix (j i)
  obtain ⟨B, hB⟩ := ent_fix (Matrix.replicateCol Unit u)
  refine ⟨(Fintype.card (Fin (d i)) : ℝ) * (((Fintype.card (Fin (d i)) : ℝ) * (A * C)) * B), fun w k => ?_⟩
  have e : (V.ρ w *ᵥ (j i).mulVecLin u) k = ((j i * (U i).ρ w) * Matrix.replicateCol Unit u) k () := by
    have := (h2 i).2 w
    rw [Pi.zero_apply, nrm_zero, one_smul] at this
    rw [← this, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]
  exact ent_mul _ _ (ent_mul _ _ hA (hC w)) hB k ()
end WeilDeligneTempered
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary
namespace WeilDeligneTempered
variable {x : LF} {n : ℕ}
theorem bdd_irr (P : LocalCorrespondence.PSp) (M : LocalFieldModel x) (V : WD x n) (c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter M.pt.k M.pt.P)
    (h : M.par V = {((c, 0), 0)}) : ∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C := by
  have hI := ((P x M).1 n V).2 ⟨c, 0, h⟩
  have ir : WeilDeligneTheory.Irred (M.fl V).ρ := ⟨hI.1, fun S hS => hI.2 S fun w a ha => by
    simpa [LocalFieldModel.fl] using hS (M.θ w) a ha⟩
  have e1 : WeilDeligneTheory.ch (M.fl V).ρ = c.1 := by
    rw [← WeilDeligneTheory.P.character_par (M.fl V)]
    show WeilDeligneTheory.chP M.pt (M.par V) = _
    rw [h]
    funext g
    show (Multiset.map (fun a : WeilDeligneTheory.IrrF M.pt × ℝ => (a.1.1.1 * WeilDeligneTheory.seg M.pt a.1.2 a.2 : CharactersWithLocalConditions.G → ℂ))
      ({((c, 0), 0)} : Multiset (WeilDeligneTheory.IrrF M.pt × ℝ))).sum g = _
    rw [Multiset.map_singleton, Multiset.sum_singleton]
    simp [WeilDeligneTheory.seg]
  obtain ⟨m, ρ, -, i0, ⟨C, hC⟩, e⟩ := c.2
  obtain ⟨A, B, h1, -, h3⟩ := WeilDeligneTheory.bn ℂ M.pt.W n m (M.fl V).ρ ρ ir i0 fun g => by
    have := congrFun (e1.trans e) g
    simpa [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ g.2] using this
  obtain ⟨a, ha⟩ := ent_fix A
  obtain ⟨b, hb⟩ := ent_fix B
  refine ⟨(m : ℝ) * (((m : ℝ) * (a * C)) * b), fun w i j => ?_⟩
  have e2 : V.ρ w = A * ρ (M.θ w) * B := by
    have := congrArg (· * B) (h3 (M.θ w))
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one] at this
    rw [← Matrix.mul_assoc] at this
    simpa [LocalFieldModel.fl] using this
  rw [e2]
  simpa using ent_mul _ _ (ent_mul _ _ ha (hC (M.θ w))) hb i j
theorem mem_sup {y : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par y) (h : ∀ a ∈ sup φ, a.2 = 0) : ∀ a ∈ φ, a.1.2 = 0 ∧ a.2 = 0 := by
  intro a ha
  have m : ∀ i : ℕ, i ≤ a.1.2 → a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) = 0 := fun i hi =>
    h _ (Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩⟩)
  have m0 := m 0 (Nat.zero_le _)
  have m1 := m _ le_rfl
  push_cast at m0 m1
  have e : (a.1.2 : ℝ) = 0 := by linarith
  exact ⟨by exact_mod_cast e, by rw [e] at m0; linarith⟩
theorem parameterCharacter_eq_sum_of_length_zero {y : WeilDeligneTheory.Pt} (ψ : WeilDeligneTheory.Par y) (h : ∀ a ∈ ψ, a.1.2 = 0) : WeilDeligneTheory.chP y ψ =
    ((ψ.map fun a => (a.1.1, a.2)).map fun c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter y.k y.P × ℝ => c.1.1 * WeilDeligneTheory.nrm y.k y.P c.2).sum := by
  rw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha => ?_)
  funext g
  simp [WeilDeligneTheory.seg, h a ha]
theorem sup_zero (M : LocalFieldModel x) (V : WD x n) (hb : ∃ C, ∀ w i j, ‖V.ρ w i j‖ ≤ C) :
    ∀ a ∈ sup (M.par V), a.2 = 0 := by
  obtain ⟨C, hC⟩ := hb
  have hB : WeilDeligneTheory.Bdd (M.fl V).ρ := ⟨C, fun g i j => hC _ i j⟩
  have e0 := WeilDeligneTheory.character_decomposition.ex0 M.pt n (M.fl V).ρ (M.fl V).smooth hB
  have e1 : WeilDeligneTheory.chP M.pt (sup (M.par V)) = WeilDeligneTheory.ch (M.fl V).ρ :=
    (LocalLanglandsCorrespondence.recs.paramChar_support _).trans (WeilDeligneTheory.P.character_par (M.fl V))
  have h0 : ∀ a ∈ sup (M.par V), a.1.2 = 0 := fun a ha => by
    obtain ⟨b, -, hb⟩ := Multiset.mem_bind.1 ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
    rfl
  rw [parameterCharacter_eq_sum_of_length_zero _ h0] at e1
  have e2 : (((WeilDeligneTheory.boundedConstituents M.pt.k M.pt.P (WeilDeligneTheory.ch (M.fl V).ρ)).map fun a => (a, (0 : ℝ))).map
      fun c : WeilDeligneTheory.BoundedIrreducibleWeilCharacter M.pt.k M.pt.P × ℝ => c.1.1 * WeilDeligneTheory.nrm M.pt.k M.pt.P c.2).sum = WeilDeligneTheory.ch (M.fl V).ρ := by
    rw [Multiset.map_map]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)) e0
    funext g
    simp
  have e3 := WeilDeligneTheory.character_decomposition.inj M.pt (e1.trans e2.symm)
  intro a ha
  have m : (a.1.1, a.2) ∈ (WeilDeligneTheory.boundedConstituents M.pt.k M.pt.P (WeilDeligneTheory.ch (M.fl V).ρ)).map fun a => (a, (0 : ℝ)) :=
    e3 ▸ Multiset.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 m
  exact (congrArg Prod.snd hb).symm
end WeilDeligneTempered
theorem parameterTemperedCompat_of_flat : Flat → LocalCorrespondence.WeilDeligneParameterBijection → LocalCorrespondence.PSum → LocalCorrespondence.PSp → ParameterTemperedCompat := by
  intro _ I S P x M n V
  refine ⟨⟨?_, fun h => ?_⟩, ⟨WeilDeligneTempered.sup_zero M V, fun h => ?_⟩⟩
  · rintro ⟨k, d, U, hE, hS⟩ a ha
    have e0 : (fun i : Fin k => (((fun _ => 0 : Fin k → ℝ) i : ℝ) : ℂ)) = 0 := by
      funext i; simp
    have e := (S x M (Fin k) d U (fun _ => 0) n V).1 (by rwa [e0])
    rw [e] at ha
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb⟩ := ((P x M).2.2 _ (U i) 0).1 (hE i)
    rw [hb] at hi
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hi
    obtain rfl := Multiset.mem_singleton.1 hc
    simp
  · obtain ⟨k, d, U, a, h1, h2, h3⟩ := WeilDeligneTempered.split I S M V
    exact ⟨k, d, U, fun i => ((P x M).2.2 _ (U i) 0).2 ⟨(a i).1, by
      rw [h1]; exact congrArg _ (Prod.ext rfl (h _ (h2 i)))⟩, h3⟩
  · have h' := WeilDeligneTempered.mem_sup _ h
    obtain ⟨k, d, U, a, h1, h2, h3⟩ := WeilDeligneTempered.split I S M V
    refine WeilDeligneTempered.bdd_sum U V h3 fun i => WeilDeligneTempered.bdd_irr P M (U i) (a i).1.1 ?_
    rw [h1]
    exact congrArg _ (Prod.ext (Prod.ext rfl (h' _ (h2 i)).1) (h' _ (h2 i)).2)
theorem pUnr : Flat → LocalCorrespondence.WeilDeligneParameterBijection → ParameterUnramifiedCompat := by
  intro _ _ x M n V
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h Φ hΦ => ?_⟩
  · obtain ⟨h0, h1⟩ := (WeilDeligneTempered.unr_iff M V).1 h
    exact (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of (M.fl V) h0 h1).1
  · exact (WeilDeligneTempered.unr_iff M V).2 (AutomorphicRepresentationsGL.GaloisRepresentationBasics.of_unr (M.fl V) h)
  · obtain ⟨h0, h1⟩ := (WeilDeligneTempered.unr_iff M V).1 h
    have c := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of (M.fl V) h0 h1).2
    have r := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (M.fl V).ρ h1 (M.θ Φ)
    rw [M.deg, hΦ, neg_neg, zpow_one] at r
    have e : (M.fl V).ρ (M.θ Φ) = V.ρ Φ := by simp [LocalFieldModel.fl]
    rw [e] at r
    rw [r]
    refine (congrArg Polynomial.roots c).trans ?_
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneLFactor
variable {x : LF} {n : ℕ}

theorem detOn_congr {A B : Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : ∀ a ∈ S, A *ᵥ a = B *ᵥ a) :
    LocalCorrespondence.detOn A S = LocalCorrespondence.detOn B S := by
  have key : ∀ {A B : Mat n}, (∀ a ∈ S, A *ᵥ a = B *ᵥ a) → (∀ a ∈ S, A.mulVecLin a ∈ S) →
      ∀ a ∈ S, B.mulVecLin a ∈ S := fun {A B} e hA a ha => by
    have := hA a ha
    simp only [Matrix.mulVecLin_apply] at this ⊢
    rwa [← e a ha]
  unfold LocalCorrespondence.detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hB := key h hA
    rw [dif_pos hA, dif_pos hB]
    congr 1
    refine LinearMap.ext fun a => Subtype.ext ?_
    simp [LinearMap.restrict_apply, h a.1 a.2]
  · have hB : ¬ ∀ a ∈ S, B.mulVecLin a ∈ S := fun hB => hA (key (fun a ha => (h a ha).symm) hB)
    rw [dif_neg hA, dif_neg hB]

theorem detOn_eq (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) : LocalCorrespondence.detOn A S = WeilDeligneTheory.detOn A S := rfl

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := by
  simp [deg]

theorem deg_inv (a : x.W) : deg a⁻¹ = -deg a := by
  simp [deg]

theorem deg_iff (M : LocalFieldModel x) (w : x.W) : deg w = 0 ↔ (M.θ w : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := by
  rw [← M.deg w]
  exact (WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1

theorem inertiaInvariants_flat (M : LocalFieldModel x) (V : WD x n) : (M.fl V).inv = V.inv := by
  ext a
  simp only [WeilDeligneTheory.WeilDeligneRep₂.inv, WD.inv, Submodule.mem_iInf]
  constructor
  · intro h w hw
    have := h (M.θ w) ((deg_iff M w).1 hw)
    simpa [LocalFieldModel.fl] using this
  · intro h σ hσ
    have hd : deg (M.θ.symm σ) = 0 := (deg_iff M _).2 (by simpa using hσ)
    simpa [LocalFieldModel.fl] using h _ hd

theorem inertiaInvariantsKerN_flat (M : LocalFieldModel x) (V : WD x n) : (M.fl V).invN = V.inertiaInvariantsKerMonodromy := by
  simp only [WeilDeligneTheory.WeilDeligneRep₂.invN, WD.inertiaInvariantsKerMonodromy, inertiaInvariants_flat]
  rfl

def modelFrobenius (M : LocalFieldModel x) : x.W := M.θ.symm ⟨WeilDeligneTheory.Phi M.pt.k M.pt.P, (WeilDeligneTheory.weil.phi M.pt).1⟩

theorem deg_modelFrobenius (M : LocalFieldModel x) : deg (modelFrobenius M) = -1 := by
  rw [← M.deg (modelFrobenius M)]
  simpa [modelFrobenius] using (WeilDeligneTheory.weil.phi M.pt).2.1

theorem frobenius_flat (M : LocalFieldModel x) (V : WD x n) : (M.fl V).Fr = V.ρ (modelFrobenius M) := by
  simp [WeilDeligneTheory.WeilDeligneRep₂.Fr, WeilDeligneTheory.subgroupExtendByZero₃, (WeilDeligneTheory.weil.phi M.pt).1, LocalFieldModel.fl, modelFrobenius]

theorem rho_agree (M : LocalFieldModel x) (V : WD x n) {Φ : x.W} (h : deg Φ = -1) {a : Fin n → ℂ} (ha : a ∈ V.inv) :
    V.ρ Φ *ᵥ a = (M.fl V).Fr *ᵥ a := by
  have hd : deg ((modelFrobenius M)⁻¹ * Φ) = 0 := by rw [deg_mul, deg_inv, deg_modelFrobenius, h]; norm_num
  have hk : ((V.ρ ((modelFrobenius M)⁻¹ * Φ) - 1).mulVecLin) a = 0 := by
    simp only [WD.inv, Submodule.mem_iInf] at ha
    exact ha _ hd
  have hs : V.ρ ((modelFrobenius M)⁻¹ * Φ) *ᵥ a = a := by
    simpa [Matrix.sub_mulVec, sub_eq_zero] using hk
  have e : Φ = modelFrobenius M * ((modelFrobenius M)⁻¹ * Φ) := by group
  rw [frobenius_flat]
  conv_lhs => rw [e, map_mul, ← Matrix.mulVec_mulVec, hs]

end WeilDeligneDictionary.WeilDeligneLFactor
namespace WeilDeligneDictionary
open WeilDeligneDictionary.WeilDeligneLFactor

theorem pEps : Flat → EpsilonDetFrobeniusIndependence := by
  intro _ x M n V Φ s h
  rw [inertiaInvariants_flat, inertiaInvariantsKerN_flat, M.q]
  have e : ∀ S : Submodule ℂ (Fin n → ℂ), S ≤ V.inv →
      LocalCorrespondence.detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) S = WeilDeligneTheory.detOn (-(x.q : ℂ) ^ (-s) • (M.fl V).Fr) S := fun S hS =>
    (detOn_congr fun a ha => by
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, rho_agree M V h (hS ha)]).trans (detOn_eq _ _)
  exact ⟨e _ le_rfl, e _ inf_le_left⟩

theorem pLE : Flat → LocalCorrespondence.ParameterLFactorCompat := by
  intro _ x M n V Φ s h
  refine Eq.trans ?_ (WeilDeligneTheory.P.parFacts.L M.pt n (M.fl V) s).symm
  simp only [WD.WeilDeligneLFactorInv, WeilDeligneTheory.WeilDeligneRep₂.InverseLFactor₂]
  rw [inertiaInvariantsKerN_flat]
  have hq : GaloisComparison.qq M.pt.k M.pt.P = x.q := M.q
  rw [hq]
  exact (detOn_congr fun a ha => by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, rho_agree M V h (inf_le_left (a := V.inv) ha)]).trans (detOn_eq _ _)

end WeilDeligneDictionary
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF IsDedekindDomain WeilDeligneTheory.F
open scoped Topology Valued WithZeroTopology
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneExtensionRestriction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma liesOver_under₃ (w : RamanujanSelberg.Pl K) : PlaceLiesOverAlong₂ (algebraMap F K) (w.under (𝓞 F)) w := rfl

theorem ex_ext (w : RamanujanSelberg.Pl K) : ∃ e : Ext (lf (w.under (𝓞 F))) (lf w), e.Over := by
  obtain ⟨f, hf⟩ := (liesOver_under₃ (F := F) w).ex
  let := f.toAlgebra
  have : Module.Finite (FinitePlaceCompletion (w.under (𝓞 F))) (FinitePlaceCompletion w) := hf.fin
  have : Algebra.IsAlgebraic (FinitePlaceCompletion (w.under (𝓞 F))) (FinitePlaceCompletion w) := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (FinitePlaceCompletion (w.under (𝓞 F))) (AlgebraicClosure (FinitePlaceCompletion w)) :=
    Algebra.IsAlgebraic.trans _ (FinitePlaceCompletion w) _
  have : IsAlgClosure (FinitePlaceCompletion (w.under (𝓞 F))) (AlgebraicClosure (FinitePlaceCompletion w)) := ⟨inferInstance, inferInstance⟩
  let b := IsAlgClosure.equiv (FinitePlaceCompletion (w.under (𝓞 F))) (AlgebraicClosure (FinitePlaceCompletion (w.under (𝓞 F)))) (AlgebraicClosure (FinitePlaceCompletion w))
  refine ⟨⟨f, hf.1, b.toRingEquiv, fun a => ?_⟩, fun a => hf.2 a⟩
  exact b.commutes a

lemma pow_small {x g : WithZero (Multiplicative ℤ)} (hx : x < 1) (hg : g ≠ 0) : ∃ n : ℕ, x ^ n < g :=
  exists_pow_lt₀ hx (Units.mk0 g hg)

theorem le_of_ext {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : Ext (lf v) (lf w)) (he : e.Over) (a : 𝓞 F)
    (ha : a ∈ v.asIdeal) : algebraMap (𝓞 F) (𝓞 K) a ∈ w.asIdeal := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F a) < 1 := (v.valuation_lt_one_iff_mem a).2 ha
  have hs : (e.f ⁻¹' {z | Valued.v z < 1}) ∈ 𝓝 (0 : FinitePlaceCompletion v) := by
    have : IsOpen {z : FinitePlaceCompletion w | Valued.v z < 1} := isOpen_Iio.preimage (cont_val w)
    refine (this.preimage e.cont).mem_nhds ?_
    simp
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  obtain ⟨n, hn⟩ := pow_small h1 (g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val) (by simp)
  have h2 : Valued.v (e.f (algebraMap F (FinitePlaceCompletion v) (algebraMap (𝓞 F) F a) ^ n)) < 1 := by
    refine hγ ?_
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, map_pow, val_alg]
    exact hn
  rw [map_pow, he, map_pow] at h2
  change Valued.v (algebraMap K (FinitePlaceCompletion w) _) ^ n < 1 at h2
  rw [val_alg] at h2
  have h3 : w.valuation K (algebraMap F K (algebraMap (𝓞 F) F a)) < 1 := by
    by_contra h
    exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 h)))
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K] at h3
  exact (w.valuation_lt_one_iff_mem _).1 h3

theorem under_eq {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (e : Ext (lf v) (lf w)) (he : e.Over) : w.under (𝓞 F) = v := by
  have h : v.asIdeal ≤ (w.under (𝓞 F)).asIdeal := fun a ha => le_of_ext e he a ha
  exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le (w.under (𝓞 F)).isPrime.ne_top h)).symm
end WeilDeligneDictionary.WeilDeligneExtensionRestriction
end
end
