import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.KrasnerGlobalisation
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section

open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace LocalCorrespondence
variable {x y : LF} {l m n : ℕ}
def Irr.rp (σ : Irr x n) : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v) := ⟨σ.V, σ.π⟩
structure LocalFieldModel (x : LF) where
  pt : WeilDeligneTheory.Pt
  c : pt.K ≃+* x.K
  tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c
  ι : Qb →+* x.Kb
  alg : ∀ a : pt.k, ι a = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K a))
  ind : ∀ z : Zb, z ∈ pt.P ↔ spectralNorm x.K x.Kb (ι z) < 1
  θ : x.W ≃* pt.W
  eq : ∀ w z, ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι z)
  deg : ∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = deg w
  q : pt.q = x.q
  sm : ∀ n (ρ : x.W →* Mat n), IsOpen {w | ρ w = 1} ↔ WeilDeligneTheory.Smooth (ρ.comp θ.symm.toMonoidHom)
def LocalFieldModel.fl (M : LocalFieldModel x) (V : WD x n) : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n where
  ρ := V.ρ.comp M.θ.symm.toMonoidHom
  N := V.N
  smooth := (M.sm n V.ρ).1 V.smooth
  nil := V.nil
  rel w := by
    have h := V.rel (M.θ.symm w)
    have d := M.deg (M.θ.symm w)
    rw [MulEquiv.apply_symm_apply] at d
    rw [nrm, mul_one, ← d, ← M.q, Complex.cpow_intCast] at h
    exact h
abbrev LocalFieldModel.par (M : LocalFieldModel x) (V : WD x n) : WeilDeligneTheory.Par M.pt := (M.fl V).par
def LocalFieldModel.ch (M : LocalFieldModel x) (t : x.W → ℂ) : CharactersWithLocalConditions.G → ℂ := WeilDeligneTheory.subgroupExtendByZero₃ fun w : M.pt.W => t (M.θ.symm w)
def ModelExistsAtPoint : Prop := ∀ (x : LF) (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c), ∃ M : LocalFieldModel x, ∃ h : M.pt = pt, h ▸ M.c = c
def ModelNonempty : Prop := ∀ x : LF, Nonempty (LocalFieldModel x)
def CompatibleModelsExist : Prop := ∀ (x y : LF) (e : Ext x y), ∃ (M : LocalFieldModel x) (M' : LocalFieldModel y), M.pt.IsLocalExtension M'.pt ∧ (∀ z, e.b (M.ι z) = M'.ι z) ∧
  e.deg = M'.pt.W.relIndex M.pt.W ∧ (∀ b, e.tr (M'.c b) = M.c (M.pt.tr M'.pt b)) ∧
  ∀ w' w, e.Im w' w ↔ (M.θ w : CharactersWithLocalConditions.G) = M'.θ w'
def MOD : Prop := ∀ a ε r, IsLocalLanglandsData a ε r → ∀ (x : LF) (M : LocalFieldModel x), (∀ w, (a x w : x.K) = M.c (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w))) ∧
  (∀ (D : Ms x) n (V : WD x n), ε x D.ψ V.tr =
    WeilDeligneTheory.deligneEpsilon M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ)) (M.ch V.tr)) ∧
  ∀ n (σ : Irr x n), M.par (r x n σ) = AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)
def WeilDeligneParameterBijection : Prop := ∀ (x : LF) (M : LocalFieldModel x) n, (∀ V U : WD x n, V.Iso U ↔ M.par V = M.par U) ∧
  ∀ φ : WeilDeligneTheory.Par M.pt, parameterDim φ = n → ∃ V : WD x n, M.par V = φ
def PSum : Prop := ∀ (x : LF) (M : LocalFieldModel x) (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, WD x (d i)) (s : ι → ℝ) n (U : WD x n),
  WD.IsSum V (fun i => s i) U ↔ M.par U = ∑ i, shift (s i) (M.par (V i))
def ParameterTensorCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n m l (V : WD x n) (V' : WD x m) (U : WD x l),
  V.IsTensorProductWD V' U ↔ M.par U = tenP (M.par V) (M.par V')
def WeilDeligneParameterDual : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V U : WD x n), V.IsDual U ↔ M.par U = dualP (M.par V)
def WeilDeligneParameterSymPower : Prop := ∀ (x : LF) (M : LocalFieldModel x) k (V : WD x 2) (U : WD x (k + 1)), TotallyRealAndCMFunctoriality.IsSymPowerFinitePlace M.pt k (M.par V) (M.par U) → V.IsSym k U
def PSp : Prop := ∀ (x : LF) (M : LocalFieldModel x), (∀ n (V : WD x n), V.Irr ↔ ∃ a t, M.par V = {((a, 0), t)}) ∧
  (∀ m n k (V : WD x m) (U : WD x n) a t, M.par V = {((a, 0), t)} → (V.IsSpecialTwist k U ↔ M.par U = {((a, k), t)})) ∧
  ∀ n (U : WD x n) t, U.IsEssentiallyDiscreteParameter t ↔ ∃ a, M.par U = {(a, t)}
def ModelLiesOver (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y) (s : CharactersWithLocalConditions.G) : Prop :=
  M.pt.k ≤ M'.pt.k ∧ s ∈ Gal M.pt.k ∧ ∀ z, e.b (M.ι z) = M'.ι (s z)
def ParameterRestrictionCompat : Prop := ∀ x y (e : Ext x y) M M' s, ModelLiesOver e M M' s → ∀ n (V : WD x n) (U : WD y n),
  WD.IsRes e V U ↔ M'.par U = AutomorphicRepresentationsGL.resP M.pt M'.pt s (M.par V)
def ParameterInductionCompat : Prop := ∀ x (M : LocalFieldModel x) (ι : Type) [Fintype ι] (y : ι → LF) (e : ∀ i, Ext x (y i)) (M' : ∀ i, LocalFieldModel (y i)) (s : ι → CharactersWithLocalConditions.G),
  (∀ i, ModelLiesOver (e i) M (M' i) (s i)) → ∀ m n (V : ∀ i, WD (y i) m) (U : WD x n),
  WD.IsInd e V U ↔ M.par U = ∑ i, AutomorphicRepresentationsGL.indP M.pt (M' i).pt (s i) ((M' i).par (V i))
def ParameterLFactorCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n) Φ s, deg Φ = -1 → V.WeilDeligneLFactorInv Φ s = ParameterLFactorInv (M.par V) s
end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise IntermediateField
noncomputable section
namespace LocalCorrespondence
variable {x y : LF} {l m n : ℕ}
structure Pre (x : LF) (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K) (ι : Qb →+* x.Kb) : Prop where
  tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c
  alg : ∀ a : pt.k, ι a = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K a))
  ind : ∀ z : Zb, z ∈ pt.P ↔ spectralNorm x.K x.Kb (ι z) < 1
theorem LocalFieldModel.pre (M : LocalFieldModel x) : Pre x M.pt M.c M.ι := ⟨M.tp, M.alg, M.ind⟩
def Ext.self (x : LF) : Ext x x := ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩
abbrev Ext.up (e : Ext x y) (ι : Qb →+* x.Kb) : Qb →+* y.Kb := e.b.toRingHom.comp ι
abbrev Ext.dn (e : Ext x y) (ι : Qb →+* y.Kb) : Qb →+* x.Kb := e.b.symm.toRingHom.comp ι
def EmbeddingsConjugate : Prop := ∀ (x : LF) (ι ι' : Qb →+* x.Kb), ∃ s : CharactersWithLocalConditions.G, ∀ z, ι z = ι' (s z)
def COF : Prop := ∀ (x : LF) (ι : Qb →+* x.Kb) (L : IntermediateField x.K x.Kb), FiniteDimensional x.K L →
  ∃ β : Qb, L = x.K⟮ι β⟯
def GaloisDecompositionGroupIso : Prop := ∀ x pt c ι, Pre x pt c ι → ∃ res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D,
  (∀ g z, ι ((res g : CharactersWithLocalConditions.G) z) = g (ι z)) ∧ Continuous res ∧ Continuous res.symm
def FrobeniusComparison : Prop := ∀ x pt c ι, Pre x pt c ι → pt.q = x.q ∧ ∀ (g : x.Kb ≃ₐ[x.K] x.Kb) (h : CharactersWithLocalConditions.G), (∀ z, ι (h z) = g (ι z)) →
  ((∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g ζ = ζ ^ x.q) ↔ IsFrob pt.k pt.P h)
def WeilGroupIso : Prop := ∀ x pt c ι, Pre x pt c ι → ∃ θ : x.W ≃* pt.W, (∀ w z, ι ((θ w : CharactersWithLocalConditions.G) z) = w.1.1 (ι z)) ∧
  (∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = deg w) ∧ pt.q = x.q ∧
  ∀ n (ρ : x.W →* Mat n), IsOpen {w | ρ w = 1} ↔ WeilDeligneTheory.Smooth (ρ.comp θ.symm.toMonoidHom)
def Pre.toModel₂ (H : WeilGroupIso) {pt c ι} (h : Pre x pt c ι) : LocalFieldModel x where
  pt := pt
  c := c
  tp := h.tp
  ι := ι
  alg := h.alg
  ind := h.ind
  θ := (H x pt c ι h).choose
  eq := (H x pt c ι h).choose_spec.1
  deg := (H x pt c ι h).choose_spec.2.1
  q := (H x pt c ι h).choose_spec.2.2.1
  sm := (H x pt c ι h).choose_spec.2.2.2
def PremodelExistence : Prop := (∀ (x : LF) (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c → ∃ ι, Pre x pt c ι) ∧
  ∀ x : LF, ∃ (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c
def PremodelTransport : Prop := ∀ x pt c ι (ι' : Qb →+* x.Kb), Pre x pt c ι → ∃ pt' s σ F, WeilDeligneTheory.A.Tp pt pt' s σ F ∧
  (∀ z, ι z = ι' (s z)) ∧ Pre x pt' (F.symm.trans c) ι'
def TPe : Prop := ∀ (x y : LF) (f : x.K ≃+* y.K), Continuous f → AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso f
def EXn : Prop := ∀ x y (e : Ext x y) z, spectralNorm y.K y.Kb (e.b z) < 1 ↔ spectralNorm x.K x.Kb z < 1
def PointAboveIsExtension : Prop := ∀ x pt c ι (z : WeilDeligneTheory.Pt), Pre x pt c ι → pt.IsLocalExtension z →
  ∃ e : Ext x (lf z.v), Pre (lf z.v) z (RingEquiv.refl _) (e.up ι)
def FiniteExtensionFromPoint : Prop := ∀ x pt c ι (L : IntermediateField x.K x.Kb), Pre x pt c ι → FiniteDimensional x.K L → ∃ z : WeilDeligneTheory.Pt, pt.IsLocalExtension z ∧
  ∃ e : Ext x (lf z.v), Pre (lf z.v) z (RingEquiv.refl _) (e.up ι) ∧ ∀ u, u ∈ L ↔ ∃ a : (lf z.v).K, e.b u = algebraMap _ _ a
def EXc : Prop := ∀ x y (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y), M.pt.IsLocalExtension M'.pt → (∀ z, e.b (M.ι z) = M'.ι z) →
  (∀ f, M.pt.IsExt M'.pt f → ∀ a, e.f (M.c a) = M'.c (f a)) ∧ e.deg = M'.pt.W.relIndex M.pt.W ∧
  (∀ b, e.tr (M'.c b) = M.c (M.pt.tr M'.pt b)) ∧ ∀ w' w, e.Im w' w ↔ (M.θ w : CharactersWithLocalConditions.G) = M'.θ w'
def EXz : Prop := ∀ x y (e : Ext x y) pt c ι pt' c', Pre x pt c ι → Pre y pt' c' (e.up ι) → ∃ (z : WeilDeligneTheory.Pt) (c'' : z.K ≃+* y.K),
  pt.IsLocalExtension z ∧ pt'.IsLocalExtension z ∧ pt'.D = z.D ∧ Pre y z c'' (e.up ι) ∧ ∀ f, pt'.IsExt z f → ∀ a, c'' (f a) = c' a
def PremodelUnderIsomorphism : Prop := ∀ x y (e : Ext x y) pt c' ι', e.deg = 1 → Pre y pt c' ι' →
  ∃ c : pt.K ≃+* x.K, (∀ a, e.f (c a) = c' a) ∧ Pre x pt c (e.dn ι')
def EXo : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (w : RamanujanSelberg.Pl K),
  ∃ e : Ext (lf (w.under (𝓞 F))) (lf w), e.Over
def PadicFieldIsLocalField : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ (x : LF) (c : x.K ≃+* ℚ_[p]), Continuous c
def Cor (M : LocalFieldModel x) (z : WeilDeligneTheory.Pt) (L : IntermediateField x.K x.Kb) : Prop := M.pt.IsLocalExtension z ∧ FiniteDimensional x.K L ∧
  (∀ w : x.W, (∀ u ∈ L, w.1.1 u = u) ↔ (M.θ w : CharactersWithLocalConditions.G) ∈ z.D) ∧
  (∀ a : M.pt.Kˣ, (∃ b : L, M.c a = Algebra.norm x.K b) ↔ a ∈ M.pt.LocalNormGroup z) ∧ (IsAbelianGalois x.K L ↔ M.pt.Ab z)
def ARc : Prop := ∀ x (M : LocalFieldModel x), (∀ z, M.pt.IsLocalExtension z → ∃ L, Cor M z L) ∧ ∀ L : IntermediateField x.K x.Kb,
  FiniteDimensional x.K L → ∃ z, Cor M z L
def ArtinMapAgrees (a : ArtinMapFamily) (M : LocalFieldModel x) : Prop := ∀ w, (a x w : x.K) = M.c (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w))
abbrev LocalFieldModel.e0 (M : LocalFieldModel x) (ψ : AddChar x.K Circle) (t : x.W → ℂ) : ℂ :=
  WeilDeligneTheory.deligneEpsilon M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) (WeilDeligneTheory.sd M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ)) (M.ch t)
def AgE (ε : EpsilonFactorFunction) (M : LocalFieldModel x) : Prop := ∀ (D : Ms x) n (V : WD x n), ε x D.ψ V.tr = M.e0 D.ψ V.tr
abbrev LocalFieldModel.rc (M : LocalFieldModel x) (σ : Irr x n) : WeilDeligneTheory.Par M.pt := AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)
def AgR (r : Rec) (M : LocalFieldModel x) : Prop := ∀ n (σ : Irr x n), M.par (r x n σ) = M.rc σ
theorem mod_iff : MOD ↔ ∀ a ε r, IsLocalLanglandsData a ε r → ∀ (x : LF) (M : LocalFieldModel x), ArtinMapAgrees a M ∧ AgE ε M ∧ AgR r M := Iff.rfl
def ARe : Prop := ∀ a : ArtinMapFamily, (∀ x, ∃ M : LocalFieldModel x, ArtinMapAgrees a M) → IsArt a
def ARu : Prop := ∀ a : ArtinMapFamily, IsArt a → ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M
def EpsilonModelIndependence : Prop := ∀ x (M M' : LocalFieldModel x) (ψ : AddChar x.K Circle) n (V : WD x n), Continuous ψ → ψ ≠ 1 → M.e0 ψ V.tr = M'.e0 ψ V.tr
def Flat : Prop := ∀ (x : LF) (M : LocalFieldModel x), (∀ s w, WeilDeligneTheory.nrm M.pt.k M.pt.P s (M.θ w) = nrm s w) ∧ ∀ n,
  (∀ V : WD x n, (M.fl V).IsFrobeniusSemisimple ∧ parameterDim (M.par V) = n ∧ WeilDeligneTheory.chP M.pt (M.par V) = M.ch V.tr ∧ WeilDeligneTheory.ch (M.fl V).ρ = M.ch V.tr) ∧
  ∀ V' : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n, V'.IsFrobeniusSemisimple → ∃ V : WD x n, M.fl V = V'
def ParameterTwistCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V U : WD x n) (χ : M.pt.Kˣ →* ℂˣ), Continuous χ →
  ((∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧
    ∀ w, U.ρ w * X.val = (χ (WeilDeligneTheory.weilReciprocityMap M.pt (M.θ w)) : ℂ) • (X.val * V.ρ w)) ↔ M.par U = tenP (M.par V) (WeilDeligneTheory.parameterOfQuasicharacter M.pt χ))
def ModelEpsilonDetCompat : Prop := ∀ (x : LF) (M : LocalFieldModel x) n (V : WD x n) Φ (s : ℂ), deg Φ = -1 →
  detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv = WeilDeligneTheory.detOn (-(M.pt.q : ℂ) ^ (-s) • (M.fl V).Fr) (M.fl V).inv ∧
  detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy = WeilDeligneTheory.detOn (-(M.pt.q : ℂ) ^ (-s) • (M.fl V).Fr) (M.fl V).invN
def ResInj : Prop := ∀ (x : LF) (ι : Qb →+* x.Kb) (g : x.Kb ≃ₐ[x.K] x.Kb), (∀ z, g (ι z) = ι z) → g = 1
def ModelExtensionCompat : Prop := ∀ x y (e : Ext x y) (M : LocalFieldModel x) (M' : LocalFieldModel y) s, ModelLiesOver e M M' s → WeilDeligneTheory.Ov M.pt M'.pt s ∧
  e.deg = M'.pt.W.relIndex (WeilDeligneTheory.WW M.pt.k M'.pt.P) ∧ ∀ w' w, e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹
def Indep : Prop := (∀ (L : Type) [Field L] (ι ι' : Qb →+* L), ∃ s : CharactersWithLocalConditions.G, ∀ z, ι z = ι' (s z)) ∧
  (∀ (x y : WeilDeligneTheory.Pt) s s', WeilDeligneTheory.Ov x y s → WeilDeligneTheory.Ov x y s' → AutomorphicRepresentationsGL.resP x y s = AutomorphicRepresentationsGL.resP x y s' ∧ AutomorphicRepresentationsGL.indP x y s = AutomorphicRepresentationsGL.indP x y s') ∧
  ∀ (x : WeilDeligneTheory.Pt) φ, AutomorphicRepresentationsGL.resP x x 1 φ = φ
end LocalCorrespondence
end
end
section
open NumberField CharactersWithLocalConditions Polynomial IsDedekindDomain
open scoped IntermediateField Classical
set_option backward.isDefEq.respectTransparency false
namespace LocalCorrespondence.KrasnerRootRange

theorem mem_range {L : Type*} [Field L] [CharZero L] (ι : Qb →+* L) {b : L} (hb : IsAlgebraic ℚ b) :
    ∃ y : Qb, ι y = b := by
  have hi : IsIntegral ℚ b := hb.isIntegral
  set f := minpoly ℚ b
  have e : (f.map (algebraMap ℚ Qb)).map ι = f.map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  have f0 : f.map (algebraMap ℚ L) ≠ 0 := (Polynomial.map_ne_zero (minpoly.ne_zero hi))
  have hm : b ∈ ((f.map (algebraMap ℚ Qb)).map ι).roots := by
    rw [e, Polynomial.mem_roots f0, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ b
  rw [(IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hm
  obtain ⟨y, -, h⟩ := hm
  exact ⟨y, h⟩

theorem charZero (x : LF) : CharZero x.K :=
  charZero_of_injective_algebraMap (algebraMap x.F x.K).injective

theorem emb_aux {L : Type*} [Field L] [CharZero L] (ι ι' : Qb →+* L) : ∃ s : CharactersWithLocalConditions.G, ∀ z, ι z = ι' (s z) := by
  have hr : ∀ z, ι z ∈ ι'.range := fun z => by
    obtain ⟨y, h⟩ := mem_range ι' (b := ι z) ((isAlgebraic_algHom_iff ι.toRatAlgHom ι.injective).2 (Algebra.IsAlgebraic.isAlgebraic z))
    exact ⟨y, h⟩
  let e : Qb ≃+* ι'.range := RingEquiv.ofBijective ι'.rangeRestrict
    ⟨fun a b h => ι'.injective (congrArg Subtype.val h), ι'.rangeRestrict_surjective⟩
  let f : Qb →+* Qb := e.symm.toRingHom.comp (ι.codRestrict ι'.range hr)
  have hf : ∀ z, ι z = ι' (f z) := fun z => by
    have := e.apply_symm_apply (ι.codRestrict ι'.range hr z)
    exact (congrArg Subtype.val this).symm
  exact ⟨AlgEquiv.ofBijective f.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _), hf⟩

theorem root_range (x : LF) (ι : Qb →+* x.Kb) {g : x.F[X]} (h0 : g ≠ 0) {b : x.Kb}
    (hb : aeval b (g.map (algebraMap x.F x.K)) = 0) : ∃ y : Qb, ι y = b := by
  have := charZero x
  have hF : IsAlgebraic x.F b := ⟨g, h0, by rwa [aeval_map_algebraMap] at hb⟩
  exact mem_range ι (hF.restrictScalars ℚ)

theorem krasner (x : LF) (ι : Qb →+* x.Kb) (a : x.Kb) : ∃ y : Qb, x.K⟮a⟯ = x.K⟮ι y⟯ := by
  let K := x.K
  let Ω := x.Kb
  let _ : NontriviallyNormedField Ω := spectralNorm.nontriviallyNormedField K Ω
  let _ : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω
  have : IsKrasner K Ω := IsKrasner.of_completeSpace K Ω
  have hi : ∀ u : Ω, IsIntegral K u := fun u => Algebra.IsIntegral.isIntegral u
  set P := minpoly K a with hPdef
  have hm : P.Monic := minpoly.monic (hi a)
  have hP : Irreducible P := minpoly.irreducible (hi a)
  have hn : 0 < P.natDegree := minpoly.natDegree_pos (hi a)
  have hα : aeval a P = 0 := minpoly.aeval K a
  let R := (P.aroots Ω).toFinset.erase a
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ α' ∈ R, δ ≤ ‖a - α'‖ := by
    by_cases hR : R.Nonempty
    · refine ⟨R.inf' hR fun α' => ‖a - α'‖, (Finset.lt_inf'_iff hR).2 fun α' h => norm_pos_iff.2
        (sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm), fun α' h => Finset.inf'_le _ h⟩
    · exact ⟨1, one_pos, fun α' h => (hR ⟨α', h⟩).elim⟩
  obtain ⟨ε, hε0, hε⟩ := SimpleTraceFormula.BrauerLocalSplitting.small_eps (d := P.natDegree) hn hδ0 (lt_max_of_lt_right one_pos : (0:ℝ) < max ‖a‖ 1)
  obtain ⟨g₀, hg₀m, hg₀d, hg₀c⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := x.F) (L := K) (HeightOneSpectrum.denseRange_algebraMap x.F x.v) hm hε0
  set g := g₀.map (algebraMap x.F K)
  have hgm : g.Monic := hg₀m.map _
  have hgd : g.natDegree = P.natDegree := by rw [natDegree_map, hg₀d]
  obtain ⟨β, hβ, hαβ⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε0 hα hm hgm hgd hg₀c
    (IsAlgClosed.splits _)
  have hβg : aeval β g = 0 := (mem_aroots.1 hβ).2
  have hαK : a ∈ K⟮β⟯ := IsKrasner.krasner (by rw [← hPdef]; exact hP.separable) (IsAlgClosed.splits _) (hi β)
    fun α' hc hne => by
      have h1 : aeval α' P = 0 := by rw [hPdef, hc]; exact minpoly.aeval K α'
      have h2 : α' ∈ R := Finset.mem_erase.2 ⟨Ne.symm hne, Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hm.ne_zero, h1⟩)⟩
      exact (hαβ.trans hε).trans_le (hδ α' h2)
  obtain ⟨y, rfl⟩ := root_range x ι hg₀m.ne_zero hβg
  refine ⟨y, ?_⟩
  have := IntermediateField.adjoin.finiteDimensional (hi (ι y))
  refine IntermediateField.eq_of_le_of_finrank_le (IntermediateField.adjoin_simple_le_iff.2 hαK) ?_
  rw [IntermediateField.adjoin.finrank (hi _), IntermediateField.adjoin.finrank (hi _), ← hPdef, ← hgd]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hβg) hgm.ne_zero

end LocalCorrespondence.KrasnerRootRange
namespace LocalCorrespondence

theorem emb : LocalCorrespondence.EmbeddingsConjugate := fun x ι ι' => by
  have := KrasnerRootRange.charZero x
  exact KrasnerRootRange.emb_aux ι ι'

theorem cof : LocalCorrespondence.COF := fun x ι L _ => by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element x.K L
  obtain ⟨y, h⟩ := KrasnerRootRange.krasner x ι (a : x.Kb)
  refine ⟨y, ?_⟩
  rw [← h, ← IntermediateField.lift_adjoin_simple, ha, IntermediateField.lift_top]

theorem resInj : LocalCorrespondence.ResInj := fun x ι g hg => by
  ext u
  have hi : IsIntegral x.K u := Algebra.IsIntegral.isIntegral u
  have := IntermediateField.adjoin.finiteDimensional hi
  obtain ⟨β, h⟩ := cof x ι x.K⟮u⟯ this
  have hu : u ∈ x.K⟮ι β⟯ := h ▸ IntermediateField.mem_adjoin_simple_self x.K u
  have e : (AlgEquiv.toAlgHom g).comp (x.K⟮ι β⟯).val = (x.K⟮ι β⟯).val :=
    IntermediateField.adjoin_algHom_ext _ fun b hb => by
      obtain rfl : b = ι β := hb
      exact hg β
  exact DFunLike.congr_fun e ⟨u, hu⟩

end LocalCorrespondence
end
section
open NumberField LocalCorrespondence CharactersWithLocalConditions
noncomputable section
namespace LocalCorrespondence.SpectralNormOfPrime
variable {x : LF}
theorem nmul (a b : x.Kb) :
    spectralNorm x.K x.Kb (a * b) = spectralNorm x.K x.Kb a * spectralNorm x.K x.Kb b := by
  let _ := spectralNorm.nontriviallyNormedField x.K x.Kb
  exact norm_mul a b
theorem npow (a : x.Kb) (n : ℕ) : spectralNorm x.K x.Kb (a ^ n) = spectralNorm x.K x.Kb a ^ n := by
  let _ := spectralNorm.nontriviallyNormedField x.K x.Kb
  exact norm_pow a n
theorem spectralNorm_add_le_max (a b : x.Kb) :
    spectralNorm x.K x.Kb (a + b) ≤ max (spectralNorm x.K x.Kb a) (spectralNorm x.K x.Kb b) :=
  isNonarchimedean_spectralNorm a b
theorem nneg (a : x.Kb) : spectralNorm x.K x.Kb (-a) = spectralNorm x.K x.Kb a :=
  spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)
theorem spectralNorm_algebraMap_eq (a : x.K) : spectralNorm x.K x.Kb (algebraMap x.K x.Kb a) = ‖a‖ := spectralNorm_extends a
theorem spectralNorm_galois_eq (g : x.Kb ≃ₐ[x.K] x.Kb) (a : x.Kb) : spectralNorm x.K x.Kb (g a) = spectralNorm x.K x.Kb a :=
  (spectralNorm_eq_of_equiv g a).symm
theorem spectralNorm_closure_nonneg (a : x.Kb) : 0 ≤ spectralNorm x.K x.Kb a := spectralNorm_nonneg a
def InducesPlace (ι : Qb →+* x.Kb) (P : Ideal Zb) : Prop := ∀ z : Zb, z ∈ P ↔ spectralNorm x.K x.Kb (ι z) < 1
theorem spectralNorm_intCast_le_one (n : ℤ) : spectralNorm x.K x.Kb (n : x.Kb) ≤ 1 := by
  let _ := spectralNorm.nontriviallyNormedField x.K x.Kb
  have : IsUltrametricDist x.Kb :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  exact IsUltrametricDist.norm_intCast_le_one x.Kb n
theorem spectralNorm_sum_le₂ (s : Finset ℕ) (f : ℕ → x.Kb) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, spectralNorm x.K x.Kb (f i) ≤ C) :
    spectralNorm x.K x.Kb (∑ i ∈ s, f i) ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa [spectralNorm_zero] using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (spectralNorm_add_le_max _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
theorem norm_int (ι : Qb →+* x.Kb) (z : Zb) : spectralNorm x.K x.Kb (ι z) ≤ 1 := by
  obtain ⟨f, fm, hf⟩ := map_isIntegral_int ι (NumberField.RingOfIntegers.isIntegral_coe z)
  change spectralNorm x.K x.Kb (ι (algebraMap (𝓞 Qb) Qb z)) ≤ 1
  generalize ι (algebraMap (𝓞 Qb) Qb z) = y at hf ⊢
  by_contra H
  rw [not_le] at H
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, fm.coeff_natDegree, map_one, one_mul] at hf
  have hb : spectralNorm x.K x.Kb (y ^ f.natDegree) < spectralNorm x.K x.Kb y ^ f.natDegree := by
    rw [eq_neg_of_add_eq_zero_right hf, nneg]
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · simp [h0, spectralNorm_zero]
    refine lt_of_le_of_lt (spectralNorm_sum_le₂ _ _ (C := spectralNorm x.K x.Kb y ^ (f.natDegree - 1)) (by positivity)
      fun i hi => ?_) (pow_lt_pow_right₀ H (by omega))
    rw [nmul, npow, eq_intCast]
    have h1 := spectralNorm_intCast_le_one (x := x) (f.coeff i)
    have h2 : spectralNorm x.K x.Kb y ^ i ≤ spectralNorm x.K x.Kb y ^ (f.natDegree - 1) :=
      pow_le_pow_right₀ H.le (by simp at hi; omega)
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (spectralNorm_closure_nonneg y) i)).trans (by rw [one_mul]; exact h2)
  rw [npow] at hb
  exact lt_irrefl _ hb
theorem norm_unit {ι : Qb →+* x.Kb} {P : Ideal Zb} (h : InducesPlace ι P) {z : Zb} (hz : z ∉ P) :
    spectralNorm x.K x.Kb (ι z) = 1 :=
  le_antisymm (norm_int ι z) (not_lt.1 fun a => hz ((h z).2 a))
theorem exists_spectralNorm_pow_eq_prime_zpow {P : Ideal Zb} {p : ℕ} (hP : P.IsMaximal) (hp : p.Prime) (hpP : (p : Zb) ∈ P) {y : Qb}
    (y0 : y ≠ 0) : ∃ e : ℕ, e ≠ 0 ∧ ∃ k : ℤ, ∀ ι : Qb →+* x.Kb, InducesPlace ι P →
      spectralNorm x.K x.Kb (ι y) ^ e = spectralNorm x.K x.Kb (p : x.Kb) ^ k := by
  have := fd_adjoin y
  obtain ⟨e, he, H⟩ := LarsenPink.unit_form hP hp hpP (IntermediateField.adjoin ℚ {y})
  obtain ⟨k, A, B, hA, hB, E⟩ := H y (IntermediateField.mem_adjoin_simple_self ℚ y) y0
  refine ⟨e, he, k, fun ι h => ?_⟩
  let _ := spectralNorm.nontriviallyNormedField x.K x.Kb
  have a1 : ‖ι A‖ = 1 := norm_unit h hA
  have b1 : ‖ι B‖ = 1 := norm_unit h hB
  change ‖ι y‖ ^ e = ‖(p : x.Kb)‖ ^ k
  have p0 : (p : x.Kb) ≠ 0 := by exact_mod_cast hp.ne_zero
  have := congrArg (fun t => ‖ι t‖) E
  simp only [map_mul, norm_mul, a1, b1, map_div₀, map_pow, map_zpow₀,
    map_natCast, norm_div, norm_pow, norm_zpow, mul_one] at this
  rwa [div_eq_one_iff_eq (zpow_ne_zero k (norm_ne_zero_iff.2 p0))] at this
theorem norm_eq {P : Ideal Zb} (hP : P.IsMaximal) {ι ι' : Qb →+* x.Kb} (h : InducesPlace ι P) (h' : InducesPlace ι' P)
    (y : Qb) : spectralNorm x.K x.Kb (ι y) = spectralNorm x.K x.Kb (ι' y) := by
  by_cases y0 : y = 0
  · simp [y0]
  have := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  obtain ⟨e, he, k, H⟩ := exists_spectralNorm_pow_eq_prime_zpow (x := x) hP hp hpP y0
  exact (pow_left_inj₀ (spectralNorm_closure_nonneg _) (spectralNorm_closure_nonneg _) he).1 ((H ι h).trans (H ι' h').symm)
end LocalCorrespondence.SpectralNormOfPrime
end
end
section
open NumberField LocalCorrespondence CharactersWithLocalConditions LocalCorrespondence.SpectralNormOfPrime
open scoped TensorProduct
noncomputable section
namespace LocalCorrespondence.GaloisRestrictionContinuity
variable {x : LF} {pt : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {ι : Qb →+* x.Kb}
def phi (ι : Qb →+* x.Kb) : x.K ⊗[ℚ] Qb →ₐ[x.K] x.Kb :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) ι.toRatAlgHom fun _ _ => .all _ _
theorem phi_tmul (ι : Qb →+* x.Kb) (a : x.K) (z : Qb) : phi ι (a ⊗ₜ z) = algebraMap _ _ a * ι z :=
  Algebra.TensorProduct.lift_tmul ..
theorem phi_surj (h1 : COF) (ι : Qb →+* x.Kb) : Function.Surjective (phi ι) := fun y => by
  obtain ⟨β, hβ⟩ := h1 x ι (IntermediateField.adjoin x.K {y})
    (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y))
  have hy : y ∈ IntermediateField.adjoin x.K {ι β} := hβ ▸ IntermediateField.mem_adjoin_simple_self _ y
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)] at hy
  refine (Algebra.adjoin_le (S := (phi ι).range) ?_) hy
  rintro _ rfl
  exact ⟨1 ⊗ₜ β, by simp [phi_tmul]⟩
theorem approx (hc : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) (a : x.K) {ε : ℝ} (he : 0 < ε) :
    ∃ b : pt.k, ‖a - c (algebraMap pt.k pt.K b)‖ < ε := by
  obtain ⟨b, hb⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap pt.k pt.v).exists_dist_lt
    (c.symm a) he
  refine ⟨b, ?_⟩
  rw [dist_eq_norm] at hb
  have : a - c (algebraMap pt.k pt.K b) = c (c.symm a - algebraMap pt.k pt.K b) := by simp
  rwa [this, hc.nrm]
theorem spectralNorm_add_sub_add_le_max (a b d e : x.Kb) : spectralNorm x.K x.Kb (a + b - (d + e)) ≤
    max (spectralNorm x.K x.Kb (a - d)) (spectralNorm x.K x.Kb (b - e)) := by
  rw [add_sub_add_comm]; exact spectralNorm_add_le_max _ _
theorem phi_approx (hc : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {ι ι' : Qb →+* x.Kb}
    (hι : ∀ b : pt.k, ι b = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K b)))
    (hι' : ∀ b : pt.k, ι' b = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K b))) (t : x.K ⊗[ℚ] Qb) :
    ∀ ε > 0, ∃ z, spectralNorm x.K x.Kb (phi ι t - ι z) < ε ∧ spectralNorm x.K x.Kb (phi ι' t - ι' z) < ε := by
  induction t using TensorProduct.induction_on with
  | zero => exact fun ε h => ⟨0, by simpa [spectralNorm_zero] using h, by simpa [spectralNorm_zero] using h⟩
  | add s t hs ht =>
    intro ε h
    obtain ⟨z, a, b⟩ := hs ε h
    obtain ⟨w, d, e⟩ := ht ε h
    refine ⟨z + w, ?_, ?_⟩ <;> rw [map_add, map_add]
    · exact (spectralNorm_add_sub_add_le_max _ _ _ _).trans_lt (max_lt a d)
    · exact (spectralNorm_add_sub_add_le_max _ _ _ _).trans_lt (max_lt b e)
  | tmul a z =>
    intro ε h
    set C := spectralNorm x.K x.Kb (ι z) + spectralNorm x.K x.Kb (ι' z) + 1
    have C0 : 0 < C := by have := spectralNorm_closure_nonneg (ι z); have := spectralNorm_closure_nonneg (ι' z); linarith
    obtain ⟨b, hb⟩ := approx hc a (ε := ε / C) (by positivity)
    have key : ∀ i : Qb →+* x.Kb, (∀ b : pt.k, i b = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K b))) →
        spectralNorm x.K x.Kb (i z) ≤ C →
        spectralNorm x.K x.Kb (phi i (a ⊗ₜ z) - i ((b : Qb) * z)) < ε := fun i hi hC => by
      rw [phi_tmul, map_mul, hi, ← sub_mul, ← map_sub, nmul, spectralNorm_algebraMap_eq]
      rw [lt_div_iff₀ C0] at hb
      exact (mul_le_mul_of_nonneg_left hC (norm_nonneg _)).trans_lt hb
    exact ⟨(b : Qb) * z, key ι hι (by linarith [spectralNorm_closure_nonneg (ι' z)]), key ι' hι' (by linarith [spectralNorm_closure_nonneg (ι z)])⟩
theorem indP (h : Pre x pt c ι) : InducesPlace ι pt.P := h.ind
theorem on_k (h : Pre x pt c ι) (b : pt.k) : ι b = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K b)) := h.alg b
theorem exists_gal (h1 : COF) (h : Pre x pt c ι) {s : G} (hs : s ∈ pt.D) :
    ∃ g : x.Kb ≃ₐ[x.K] x.Kb, ∀ z, g (ι z) = ι (s z) := by
  obtain ⟨hd, hg⟩ := Subgroup.mem_inf.1 hs
  set ι' : Qb →+* x.Kb := ι.comp (s : Qb →+* Qb)
  have i' : InducesPlace ι' pt.P := fun z => by
    rw [← smul_mem_iff_of_Dec hd, h.ind]
    rfl
  have k' : ∀ b : pt.k, ι' b = algebraMap x.K x.Kb (c (algebraMap pt.k pt.K b)) := fun b => by
    change ι (s b) = _
    rw [mem_Gal.1 hg _ b.2, on_k h]
  have hk : RingHom.ker (phi ι).toRingHom ≤ RingHom.ker (phi ι').toRingHom := fun t ht => by
    have ht : phi ι t = 0 := ht
    change phi ι' t = 0
    by_contra H
    have e := spectralNorm_zero_lt (K := x.K) H (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨z, a, b⟩ := phi_approx h.tp (on_k h) k' t _ e
    rw [ht, zero_sub, nneg, norm_eq pt.max (indP h) i'] at a
    have := (spectralNorm_add_le_max (phi ι' t - ι' z) (ι' z)).trans_lt (max_lt b a)
    simp at this
  let f := AlgHom.liftOfSurjective _ (phi_surj h1 ι) _ hk
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun z => ?_⟩
  simpa [phi_tmul, ι'] using AlgHom.liftOfSurjective_apply _ (phi_surj h1 ι) _ hk (1 ⊗ₜ z)
def sOf (h2 : EmbeddingsConjugate) (ι : Qb →+* x.Kb) (g : x.Kb ≃ₐ[x.K] x.Kb) : G :=
  (h2 x ((g : x.Kb →+* x.Kb).comp ι) ι).choose
theorem sOf_spec (h2 : EmbeddingsConjugate) (ι : Qb →+* x.Kb) (g : x.Kb ≃ₐ[x.K] x.Kb) (z : Qb) :
    g (ι z) = ι (sOf h2 ι g z) :=
  (h2 x ((g : x.Kb →+* x.Kb).comp ι) ι).choose_spec z
theorem sOf_mem (h2 : EmbeddingsConjugate) (h : Pre x pt c ι) (g : x.Kb ≃ₐ[x.K] x.Kb) : sOf h2 ι g ∈ pt.D := by
  refine Subgroup.mem_inf.2 ⟨mem_Dec_of fun z => ?_, mem_Gal.2 fun b hb => ι.injective ?_⟩
  · rw [h.ind, h.ind, coe_smul, ← sOf_spec, spectralNorm_galois_eq]
  · rw [← sOf_spec, on_k h ⟨b, hb⟩, g.commutes]
def galoisToDecompositionHom (h2 : EmbeddingsConjugate) (h : Pre x pt c ι) : (x.Kb ≃ₐ[x.K] x.Kb) →* pt.D where
  toFun g := ⟨sOf h2 ι g, sOf_mem h2 h g⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun z => ι.injective (by rw [← sOf_spec]; rfl))
  map_mul' g g' := Subtype.ext (AlgEquiv.ext fun z => ι.injective (by
    change ι (sOf h2 ι (g * g') z) = ι (sOf h2 ι g (sOf h2 ι g' z))
    rw [← sOf_spec, ← sOf_spec, ← sOf_spec]; rfl))
theorem galoisToDecompositionHom_bijective (h1 : COF) (h2 : EmbeddingsConjugate) (h3 : ResInj) (h : Pre x pt c ι) :
    Function.Bijective (galoisToDecompositionHom h2 h) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => h3 x ι g fun z => ?_, fun s => ?_⟩
  · have e : sOf h2 ι g = 1 := congrArg Subtype.val hg
    rw [sOf_spec h2 ι g z, e]; rfl
  · obtain ⟨g, hg⟩ := exists_gal h1 h s.2
    exact ⟨g, Subtype.ext (AlgEquiv.ext fun z => ι.injective ((sOf_spec h2 ι g z).symm.trans (hg z)))⟩
def res (h1 : COF) (h2 : EmbeddingsConjugate) (h3 : ResInj) (h : Pre x pt c ι) : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D :=
  MulEquiv.ofBijective (galoisToDecompositionHom h2 h) (galoisToDecompositionHom_bijective h1 h2 h3 h)
theorem prim {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] (N : IntermediateField K L)
    [FiniteDimensional K N] : ∃ a, N = IntermediateField.adjoin K {a} := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K N
  exact ⟨a, by rw [← IntermediateField.lift_adjoin_simple, ha, IntermediateField.lift_top]⟩
theorem continuous_galoisToDecompositionHom (h2 : EmbeddingsConjugate) (h : Pre x pt c ι) : Continuous (galoisToDecompositionHom h2 h) := by
  refine continuous_induced_rng.2 ?_
  let F : (x.Kb ≃ₐ[x.K] x.Kb) →* G := pt.D.subtype.comp (galoisToDecompositionHom h2 h)
  change Continuous F
  refine continuous_of_continuousAt_one F fun S hS => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hS
  obtain ⟨N, fd, hN⟩ := hS
  obtain ⟨a, e⟩ := prim N
  refine (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨IntermediateField.adjoin x.K {ι a},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), fun g hg => hN ?_⟩
  change sOf h2 ι g ∈ Gal N
  rw [e, mem_Gal_adjoin]
  exact ι.injective ((sOf_spec h2 ι g a).symm.trans
    (hg ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩))
end LocalCorrespondence.GaloisRestrictionContinuity
end
theorem LocalCorrespondence.dw1 (h1 : COF) (h2 : EmbeddingsConjugate) (h3 : ResInj) : GaloisDecompositionGroupIso := by
  intro x pt c ι h
  let r := LocalCorrespondence.GaloisRestrictionContinuity.res h1 h2 h3 h
  have hc : Continuous r := LocalCorrespondence.GaloisRestrictionContinuity.continuous_galoisToDecompositionHom h2 h
  refine ⟨r, fun g z => (LocalCorrespondence.GaloisRestrictionContinuity.sOf_spec h2 ι g z).symm, hc, ?_⟩
  exact (hc.homeoOfEquivCompactToT2 (f := r.toEquiv)).symm.continuous
end
section
open NumberField Polynomial CharactersWithLocalConditions
noncomputable section
namespace LocalCorrespondence
namespace RootsOfXPowQSubX

theorem root_eq {R : Type} [CommRing R] [IsDomain R] (P : Ideal R) (hP : P.IsPrime) (Q : ℕ) (hQ : (Q : R) ∈ P) (a b : R)
    (ha : a ^ Q = a) (hb : b ^ Q = b) (h : a - b ∈ P) : a = b := by
  by_contra ne
  have e := (Commute.all a b).geom_sum₂_mul Q
  rw [ha, hb] at e
  have e1 : ∑ i ∈ Finset.range Q, a ^ i * b ^ (Q - 1 - i) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 ne) (by rw [e, one_mul])
  have e2 : Ideal.Quotient.mk P a = Ideal.Quotient.mk P b := Ideal.Quotient.eq.2 h
  have := congrArg (Ideal.Quotient.mk P) e1
  simp only [map_sum, map_mul, map_pow, e2, map_one] at this
  rw [Finset.sum_congr rfl (g := fun _ => Ideal.Quotient.mk P b ^ (Q - 1)) fun i hi => by
    rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega] at this
  have q0 : (Q : R ⧸ P) = 0 := by simpa using Ideal.Quotient.eq_zero_iff_mem.2 hQ
  simp [q0] at this

theorem monic_f {A : Type} [CommRing A] [Nontrivial A] {Q : ℕ} (hQ : 2 ≤ Q) : (X ^ Q - X : A[X]).Monic :=
  monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < Q))

theorem int_of_pow {Q : ℕ} (hQ : 2 ≤ Q) (a : Qb) (h : a ^ Q = a) : IsIntegral ℤ a :=
  ⟨X ^ Q - X, monic_f hQ, by simp [h]⟩

theorem surj {L : Type} [Field L] (ι : Qb →+* L) {Q : ℕ} (hQ : 2 ≤ Q) (ζ : L) (h : ζ ^ Q = ζ) :
    ∃ ξ : Zb, ι ξ = ζ := by
  classical
  have hd : (X ^ Q - X : Qb[X]).natDegree = Q := FiniteField.X_pow_card_sub_X_natDegree_eq Qb (by omega)
  have hle := Polynomial.map_roots_le_of_injective (X ^ Q - X : Qb[X]) ι.injective
  have hcard : (Polynomial.map ι (X ^ Q - X : Qb[X])).roots.card ≤ ((X ^ Q - X : Qb[X]).roots.map ι).card := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree (k := Qb)]
    exact (Polynomial.card_roots' _).trans Polynomial.natDegree_map_le
  have heq := Multiset.eq_of_le_of_card_le hle hcard
  have hmem : ζ ∈ (Polynomial.map ι (X ^ Q - X : Qb[X])).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_monic_ne_zero (monic_f hQ))]
    simp [h]
  rw [← heq, Multiset.mem_map] at hmem
  obtain ⟨a, ha, rfl⟩ := hmem
  have hr : a ^ Q = a := by
    have := (Polynomial.mem_roots (monic_f hQ).ne_zero).1 ha
    simpa [sub_eq_zero] using this
  exact ⟨⟨a, int_of_pow hQ a hr⟩, rfl⟩

theorem split {P : Ideal Zb} (hP : P.IsPrime) {Q : ℕ} (hQ : 2 ≤ Q) (z : Zb) (hz : z ^ Q - z ∈ P) :
    ∃ ζ : Zb, ζ ^ Q = ζ ∧ z - ζ ∈ P := by
  classical
  have hm : (X ^ Q - X : Qb[X]).Monic := monic_f hQ
  have hroot : ∀ a ∈ (X ^ Q - X : Qb[X]).roots, a ^ Q = a := fun a ha => by
    have := (Polynomial.mem_roots hm.ne_zero).1 ha
    simpa [sub_eq_zero] using this
  let φ : Qb → Zb := fun a => if h : IsIntegral ℤ a then ⟨a, h⟩ else 0
  have hφ : ∀ a ∈ (X ^ Q - X : Qb[X]).roots, ((φ a : Zb) : Qb) = a := fun a ha => by
    have e : φ a = (⟨a, int_of_pow hQ a (hroot a ha)⟩ : Zb) := dif_pos (int_of_pow hQ a (hroot a ha))
    rw [e]; rfl
  have he : (((X ^ Q - X : Qb[X]).roots.map fun a => (z : Qb) - a).prod) = (z : Qb) ^ Q - z := by
    have := congrArg (Polynomial.eval (z : Qb))
      (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree)
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map] using this
  have he2 : (((X ^ Q - X : Qb[X]).roots.map fun a => z - φ a).prod) = z ^ Q - z := by
    apply RingOfIntegers.coe_injective
    have := map_multiset_prod (algebraMap Zb Qb) ((X ^ Q - X : Qb[X]).roots.map fun a => z - φ a)
    refine this.trans ?_
    rw [Multiset.map_map]
    refine Eq.trans ?_ (he.trans (by simp))
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply, map_sub]
    exact congrArg (algebraMap Zb Qb z - ·) (hφ a ha)
  rw [← he2] at hz
  obtain ⟨p, hp, hpP⟩ := (hP.multiset_prod_mem_iff_exists_mem _).1 hz
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
  refine ⟨φ a, ?_, hpP⟩
  apply RingOfIntegers.coe_injective
  rw [map_pow]
  exact (congrArg (· ^ Q) (hφ a ha)).trans ((hroot a ha).trans (hφ a ha).symm)

theorem card_eq (pt : WeilDeligneTheory.Pt) : Nat.card (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) = pt.q := rfl

theorem q_mem (pt : WeilDeligneTheory.Pt) : (pt.q : Zb) ∈ pt.P := by
  have e : ((pt.q : ℕ) : 𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) = 0 := by
    rw [← card_eq, ← nsmul_one]; exact card_nsmul_eq_zero'
  have e2 : Ideal.Quotient.mk (pt.P.under (𝓞 pt.k)) (pt.q : 𝓞 pt.k) = 0 := by rw [map_natCast]; exact e
  have := Ideal.Quotient.eq_zero_iff_mem.1 e2
  simpa using (Ideal.mem_comap.1 this)

theorem exists_pow (pt : WeilDeligneTheory.Pt) (z : Zb) : ∃ m, 0 < m ∧ z ^ pt.q ^ m - z ∈ pt.P := by
  classical
  have := pt.fd
  have := pt.max
  have hM : (pt.P.under (𝓞 pt.k)).IsMaximal := by rw [pt.ov]; exact pt.v.isMaximal
  letI : Field (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) := Ideal.Quotient.field _
  letI : Field (Zb ⧸ pt.P) := Ideal.Quotient.field _
  haveI : Finite (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) :=
    Nat.finite_of_card_ne_zero (by rw [card_eq]; have := (WeilDeligneTheory.weil.phi pt).2.2.1; omega)
  set zb : Zb ⧸ pt.P := Ideal.Quotient.mk _ z
  have hi : IsIntegral (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) zb := Algebra.IsIntegral.isIntegral zb
  haveI : FiniteDimensional (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}) :=
    IntermediateField.adjoin.finiteDimensional hi
  haveI : Finite (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}) :=
    Module.finite_of_finite (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k))
  letI : Fintype (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}) := Fintype.ofFinite _
  have hc : Fintype.card (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}) =
      pt.q ^ Module.finrank (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}) := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := 𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)), card_eq]
  refine ⟨Module.finrank (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) (IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb}),
    Module.finrank_pos, ?_⟩
  have := FiniteField.pow_card_pow 1
    (⟨zb, IntermediateField.mem_adjoin_simple_self _ zb⟩ : IntermediateField.adjoin (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) {zb})
  rw [pow_one, hc] at this
  have e := congrArg Subtype.val this
  simp only [IntermediateField.coe_pow] at e
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
  exact e

theorem pre_q {x : LF} {pt : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {ι : Qb →+* x.Kb} (H : Pre x pt c ι) : pt.q = x.q := by
  have h1 := (WeilDeligneTheory.weil.phi pt).2.2.2
  have := H.tp.q
  simp only [SymplecticTransfer.qv] at this
  rw [h1, LF.q]; exact_mod_cast this

theorem inv_P {x : LF} {pt : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {ι : Qb →+* x.Kb} (H : Pre x pt c ι)
    {g : x.Kb ≃ₐ[x.K] x.Kb} {h : G} (hh : ∀ z, ι (h z) = g (ι z)) (z : Zb) : h • z ∈ pt.P ↔ z ∈ pt.P := by
  rw [H.ind, H.ind]
  change spectralNorm x.K x.Kb (ι (h (z : Qb))) < 1 ↔ _
  rw [hh, ← spectralNorm_eq_of_equiv]

end RootsOfXPowQSubX
open RootsOfXPowQSubX

theorem dw2 (h2 : EmbeddingsConjugate) : FrobeniusComparison := by
  intro x pt c ι H
  have hq : pt.q = x.q := pre_q H
  refine ⟨hq, fun g h hh => ?_⟩
  have hG : h ∈ Gal pt.k := mem_Gal.2 fun a ha => ι.injective (by
    rw [hh]
    have e := H.alg ⟨a, ha⟩
    simp only at e
    rw [e, AlgEquiv.commutes])
  have hc : Nat.card (𝓞 pt.k ⧸ pt.P.under (𝓞 pt.k)) = x.q := hq
  have q2 : 2 ≤ x.q := hq ▸ (WeilDeligneTheory.weil.phi pt).2.2.1
  have hqP : (x.q : Zb) ∈ pt.P := hq ▸ q_mem pt
  constructor
  · intro hz
    refine ⟨hG, fun z => ?_⟩
    rw [hc]
    obtain ⟨m, m0, hm⟩ := exists_pow pt z
    rw [hq] at hm
    obtain ⟨ζ, hζ, hzζ⟩ := split pt.max.isPrime (le_trans q2 (Nat.le_self_pow m0.ne' _)) z hm
    have e : h • ζ = ζ ^ x.q := by
      apply RingOfIntegers.coe_injective
      apply ι.injective
      change ι (h (ζ : Qb)) = ι ((ζ : Qb) ^ x.q)
      rw [hh, map_pow]
      refine hz (ι ζ) m m0 ?_
      rw [← map_pow]; congr 1; exact congrArg (fun t : Zb => (t : Qb)) hζ
    have h1 : h • z - h • ζ ∈ pt.P := by rw [← smul_sub]; exact (inv_P H hh _).2 hzζ
    have h3 : z ^ x.q - ζ ^ x.q ∈ pt.P := by
      obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow z ζ x.q
      rw [hd]; exact pt.P.mul_mem_right d hzζ
    have : h • z - z ^ x.q = (h • z - h • ζ) - (z ^ x.q - ζ ^ x.q) := by rw [e]; ring
    rw [this]; exact sub_mem h1 h3
  · rintro ⟨-, hF⟩ ζ m m0 hζ
    have hQ : 2 ≤ x.q ^ m := le_trans q2 (Nat.le_self_pow m0.ne' _)
    obtain ⟨ξ, rfl⟩ := surj ι hQ ζ hζ
    have hξ : ξ ^ x.q ^ m = ξ := by
      apply RingOfIntegers.coe_injective; apply ι.injective
      simpa using hζ
    have hQP : ((x.q ^ m : ℕ) : Zb) ∈ pt.P := by
      rw [Nat.cast_pow]; exact pt.P.pow_mem_of_mem hqP m m0
    have key : h • ξ = ξ ^ x.q := root_eq pt.P pt.max.isPrime _ hQP _ _
      (by rw [← smul_pow', hξ]) (by rw [← pow_mul, mul_comm, pow_mul, hξ]) (by rw [← hc]; exact hF ξ)
    rw [← hh]
    change ι ((h • ξ : Zb) : Qb) = _
    rw [key]; simp

end LocalCorrespondence

end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc Topology
noncomputable section
namespace LocalCorrespondence
namespace WeilGroupIsoSurjective
variable {x : LF} {pt : WeilDeligneTheory.Pt}

theorem deg_one : WeilDeligneTheory.deg pt.k pt.P 1 = 0 := by
  have h := WeilDeligneTheory.weil.mul pt 1 pt.W.one_mem 1 pt.W.one_mem
  rw [mul_one] at h
  omega

theorem deg_inv {a : CharactersWithLocalConditions.G} (ha : a ∈ pt.W) : WeilDeligneTheory.deg pt.k pt.P a⁻¹ = -WeilDeligneTheory.deg pt.k pt.P a := by
  have h := WeilDeligneTheory.weil.mul pt a ha a⁻¹ (pt.W.inv_mem ha)
  rw [mul_inv_cancel, deg_one] at h
  omega

abbrev Fr (g : x.Kb ≃ₐ[x.K] x.Kb) : Prop :=
  ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → g ζ = ζ ^ x.q

theorem mem_deg (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D)
    (fr : ∀ g, Fr g → IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G))
    {p : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ} (hp : p ∈ x.W) :
    (res p.1 : CharactersWithLocalConditions.G) ∈ pt.W ∧ WeilDeligneTheory.deg pt.k pt.P (res p.1 : CharactersWithLocalConditions.G) = p.2.toAdd := by
  refine Subgroup.closure_induction (p := fun p _ =>
    (res p.1 : CharactersWithLocalConditions.G) ∈ pt.W ∧ WeilDeligneTheory.deg pt.k pt.P (res p.1 : CharactersWithLocalConditions.G) = p.2.toAdd) ?_ ?_ ?_ ?_ hp
  · intro p hp
    have f := fr p.1 hp.2
    have m : (res p.1 : CharactersWithLocalConditions.G) ∈ pt.W := Subgroup.subset_closure f
    refine ⟨m, ?_⟩
    rw [hp.1]
    exact (WeilDeligneTheory.weil.ker pt _ m).2.2 f
  · simp only [Prod.fst_one, map_one, OneMemClass.coe_one, Prod.snd_one, toAdd_one]
    exact ⟨pt.W.one_mem, deg_one⟩
  · rintro a b - - ⟨ha, da⟩ ⟨hb, db⟩
    simp only [Prod.fst_mul, map_mul, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul]
    exact ⟨pt.W.mul_mem ha hb, by rw [WeilDeligneTheory.weil.mul pt _ ha _ hb, da, db]⟩
  · rintro a - ⟨ha, da⟩
    simp only [Prod.fst_inv, map_inv, InvMemClass.coe_inv, Prod.snd_inv, toAdd_inv]
    exact ⟨pt.W.inv_mem ha, by rw [deg_inv ha, da]⟩

def th (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D)
    (fr : ∀ g, Fr g → IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G)) : x.W →* pt.W where
  toFun w := ⟨res w.1.1, (mem_deg res fr w.2).1⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp

theorem th_inj (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D)
    (fr : ∀ g, Fr g → IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G)) : Function.Injective (th res fr) := by
  intro a b h
  have h0 : (res a.1.1 : CharactersWithLocalConditions.G) = res b.1.1 := congrArg (fun u : pt.W => (u : CharactersWithLocalConditions.G)) h
  have h1 : a.1.1 = b.1.1 := res.injective (Subtype.ext h0)
  have da := (mem_deg res fr a.2).2
  have db := (mem_deg res fr b.2).2
  rw [h0, db] at da
  exact Subtype.ext (Prod.ext h1 (Multiplicative.toAdd.injective da.symm))

theorem th_surj (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D)
    (fr : ∀ g, Fr g → IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G))
    (rf : ∀ g, IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G) → Fr g) : Function.Surjective (th res fr) := by
  have key : pt.W ≤ (th res fr).range.map pt.W.subtype := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    have m : g ∈ pt.W := Subgroup.subset_closure hg
    have d : g ∈ pt.D := (WeilDeligneTheory.weil.le pt).2 m
    have e : (res (res.symm ⟨g, d⟩) : CharactersWithLocalConditions.G) = g := by simp
    have f : Fr (res.symm ⟨g, d⟩) := rf _ (by rw [e]; exact hg)
    have w : ((res.symm ⟨g, d⟩, Multiplicative.ofAdd 1) :
        (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ x.W := Subgroup.subset_closure ⟨rfl, f⟩
    exact ⟨⟨g, m⟩, ⟨⟨_, w⟩, Subtype.ext e⟩, rfl⟩
  intro g
  obtain ⟨g', ⟨w, hw⟩, e⟩ := key g.2
  exact ⟨w, Subtype.ext (by rw [hw]; exact e)⟩

theorem open_iff (res : (x.Kb ≃ₐ[x.K] x.Kb) ≃* pt.D) (hc : Continuous res) (hs : Continuous res.symm)
    (θ : x.W ≃* pt.W) (h1 : ∀ w, (θ w : CharactersWithLocalConditions.G) = res w.1.1)
    (hd : ∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = deg w) (n : ℕ) (ρ : x.W →* Mat n) :
    IsOpen {w | ρ w = 1} ↔ WeilDeligneTheory.Smooth (ρ.comp θ.symm.toMonoidHom) := by
  constructor
  · intro ho
    have hn := ho.mem_nhds (show (1 : x.W) ∈ {w | ρ w = 1} from map_one ρ)
    obtain ⟨t, ht, hsub⟩ := (mem_nhds_subtype _ _ _).1 hn
    obtain ⟨t1, ht1, t2, ht2, hprod⟩ := mem_nhds_prod_iff.1 ht
    have hB : res.symm ⁻¹' t1 ∈ 𝓝 (1 : pt.D) :=
      hs.continuousAt.preimage_mem_nhds (by rw [map_one]; exact ht1)
    obtain ⟨O, hO, hsO⟩ := (mem_nhds_subtype _ _ _).1 hB
    obtain ⟨E, hE, hEO⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hO
    refine ⟨E, hE, fun g hI hN => ?_⟩
    have hw : θ (θ.symm g) = g := θ.apply_symm_apply g
    have d0 : (θ.symm g).1.2 = 1 := by
      apply Multiplicative.toAdd.injective
      have a := hd (θ.symm g)
      rw [hw, (WeilDeligneTheory.weil.ker pt _ g.2).1.2 hI] at a
      exact a.symm
    have dg : (g : CharactersWithLocalConditions.G) ∈ pt.D := (WeilDeligneTheory.weil.le pt).2 g.2
    have e : res (θ.symm g).1.1 = ⟨g, dg⟩ := Subtype.ext (by rw [← h1, hw])
    have a1 : (θ.symm g).1.1 ∈ t1 := by
      have b : (⟨g, dg⟩ : pt.D) ∈ Subtype.val ⁻¹' O := hEO hN
      have c := hsO b
      rw [← e] at c
      simpa using c
    have a2 : (θ.symm g).1.2 ∈ t2 := by rw [d0]; exact mem_of_mem_nhds ht2
    exact hsub (hprod ⟨a1, a2⟩)
  · rintro ⟨N, hN, h⟩
    have hG : ((Gal N : Subgroup CharactersWithLocalConditions.G) : Set CharactersWithLocalConditions.G) ∈ 𝓝 (1 : CharactersWithLocalConditions.G) :=
      (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨N, hN, subset_rfl⟩
    let U : Subgroup x.W :=
      { carrier := {w | ρ w = 1}
        mul_mem' := fun {a b} ha hb => by
          change ρ (a * b) = 1
          rw [map_mul, show ρ a = 1 from ha, show ρ b = 1 from hb, one_mul]
        one_mem' := map_one ρ
        inv_mem' := fun {a} ha => by
          have e : ρ a⁻¹ * ρ a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          rw [show ρ a = 1 from ha, mul_one] at e
          exact e }
    have cf : Continuous fun w : x.W => (res w.1.1 : CharactersWithLocalConditions.G) :=
      continuous_subtype_val.comp (hc.comp (continuous_fst.comp continuous_subtype_val))
    have hA : (fun w : x.W => (res w.1.1 : CharactersWithLocalConditions.G)) ⁻¹' (Gal N : Subgroup CharactersWithLocalConditions.G) ∈ 𝓝 (1 : x.W) :=
      cf.continuousAt.preimage_mem_nhds (by simpa using hG)
    have hB : (fun w : x.W => w.1.2) ⁻¹' {1} ∈ 𝓝 (1 : x.W) :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        ((isOpen_discrete _).mem_nhds rfl)
    refine U.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (Filter.inter_mem hA hB) ?_)
    rintro w ⟨a, b⟩
    have d0 : WeilDeligneTheory.deg pt.k pt.P (θ w) = 0 := by
      rw [hd w]
      have b' : w.1.2 = 1 := b
      change w.1.2.toAdd = 0
      rw [b']
      rfl
    have c := h (θ w) ((WeilDeligneTheory.weil.ker pt _ (θ w).2).1.1 d0) (by rw [h1]; exact a)
    have c' : ρ (θ.symm (θ w)) = 1 := c
    rw [θ.symm_apply_apply] at c'
    exact c'

end WeilGroupIsoSurjective

theorem dw3 (h1 : GaloisDecompositionGroupIso) (h2 : FrobeniusComparison) : WeilGroupIso := by
  intro x pt c ι h
  obtain ⟨res, hι, hc, hs⟩ := h1 x pt c ι h
  obtain ⟨hq, hf⟩ := h2 x pt c ι h
  have fr : ∀ g, WeilGroupIsoSurjective.Fr g → IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G) :=
    fun g a => (hf g _ (hι g)).1 a
  have rf : ∀ g, IsFrob pt.k pt.P (res g : CharactersWithLocalConditions.G) → WeilGroupIsoSurjective.Fr g :=
    fun g a => (hf g _ (hι g)).2 a
  let θ : x.W ≃* pt.W := MulEquiv.ofBijective (WeilGroupIsoSurjective.th res fr)
    ⟨WeilGroupIsoSurjective.th_inj res fr, WeilGroupIsoSurjective.th_surj res fr rf⟩
  have e : ∀ w, (θ w : CharactersWithLocalConditions.G) = res w.1.1 := fun _ => rfl
  have d : ∀ w, WeilDeligneTheory.deg pt.k pt.P (θ w) = deg w := fun w => (WeilGroupIsoSurjective.mem_deg res fr w.2).2
  exact ⟨θ, fun w z => by rw [e]; exact hι _ z, d, hq, WeilGroupIsoSurjective.open_iff res hc hs θ e d⟩

end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise IntermediateField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace LocalFieldPointExistence
variable {x : LF}
theorem nmul (a b : x.Kb) : spectralNorm x.K x.Kb (a * b) =
    spectralNorm x.K x.Kb a * spectralNorm x.K x.Kb b := map_mul (spectralMulAlgNorm x.K x.Kb) a b
theorem spectralNorm_add_le_max_norm (a b : x.Kb) : spectralNorm x.K x.Kb (a + b) ≤
    max (spectralNorm x.K x.Kb a) (spectralNorm x.K x.Kb b) := isNonarchimedean_spectralNorm a b
theorem spectralNorm_le_one_of_isIntegral {a : x.Kb} (h : IsIntegral ℤ a) : spectralNorm x.K x.Kb a ≤ 1 := by
  let : NormedField x.Kb := spectralNorm.normedField x.K x.Kb
  have : IsUltrametricDist x.Kb :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  let v : Valuation x.Kb NNReal := NormedField.valuation
  have hv : v.Integers v.valuationSubring := Valuation.valuationSubring.integers _
  have := hv.mem_of_integral h.tower_top
  exact this
theorem nzb (j : Qb →+* x.Kb) (z : Zb) : spectralNorm x.K x.Kb (j z) ≤ 1 :=
  spectralNorm_le_one_of_isIntegral (by convert map_isIntegral_int j z.2 <;> first | rfl | exact Subsingleton.elim _ _)
def ix (j : Qb →+* x.Kb) : Ideal Zb where
  carrier := {z | spectralNorm x.K x.Kb (j z) < 1}
  add_mem' {a b} ha hb := by
    replace ha : spectralNorm x.K x.Kb (j a) < 1 := ha
    replace hb : spectralNorm x.K x.Kb (j b) < 1 := hb
    change spectralNorm x.K x.Kb (j ((a + b : Zb) : Qb)) < 1
    have : ((a + b : Zb) : Qb) = a + b := rfl
    rw [this, map_add]
    exact (spectralNorm_add_le_max_norm _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    simp [spectralNorm_zero]
  smul_mem' c a ha := by
    replace ha : spectralNorm x.K x.Kb (j a) < 1 := ha
    change spectralNorm x.K x.Kb (j ((c • a : Zb) : Qb)) < 1
    have : ((c • a : Zb) : Qb) = c * a := rfl
    rw [this, map_mul, nmul]
    exact (mul_le_of_le_one_left (spectralNorm_nonneg _) (nzb j c)).trans_lt ha
theorem mem_inducedPrime_iff_spectralNorm_lt_one {j : Qb →+* x.Kb} {z : Zb} : z ∈ ix j ↔ spectralNorm x.K x.Kb (j z) < 1 := Iff.rfl
theorem isPrime_ideal_of_embedding (j : Qb →+* x.Kb) : (ix j).IsPrime where
  ne_top' h := by
    have : (1 : Zb) ∈ ix j := h ▸ Submodule.mem_top
    rw [mem_inducedPrime_iff_spectralNorm_lt_one] at this
    have e : (((1 : Zb)) : Qb) = 1 := rfl
    rw [e, map_one, spectralNorm_one] at this
    exact lt_irrefl _ this
  mem_or_mem' {a b} h := by
    rw [mem_inducedPrime_iff_spectralNorm_lt_one] at h
    have e : ((a * b : Zb) : Qb) = a * b := rfl
    rw [e, map_mul, nmul] at h
    by_contra c
    rw [not_or] at c
    have ha := le_antisymm (nzb j a) (not_lt.1 (fun k => c.1 (mem_inducedPrime_iff_spectralNorm_lt_one.2 k)))
    have hb := le_antisymm (nzb j b) (not_lt.1 (fun k => c.2 (mem_inducedPrime_iff_spectralNorm_lt_one.2 k)))
    rw [ha, hb] at h
    simp at h
theorem ex_pre (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) : ∃ ι, Pre x pt c ι := by
  let φ : pt.k →+* x.Kb := (algebraMap x.K x.Kb).comp (c.toRingHom.comp (algebraMap pt.k pt.K))
  let : Algebra pt.k x.Kb := φ.toAlgebra
  have : Module.IsTorsionFree pt.k x.Kb := Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rcases mul_eq_zero.1 (show φ r * m = 0 from h) with e | e
    · exact Or.inl ((map_eq_zero φ).1 e)
    · exact Or.inr e
  let j₀ : Qb →ₐ[pt.k] x.Kb := IsAlgClosed.lift
  let j : Qb →+* x.Kb := j₀.toRingHom
  have hj : ∀ a : pt.k, j a = φ a := fun a => j₀.commutes a
  have hn : ∀ a : pt.k, spectralNorm x.K x.Kb (φ a) = ‖algebraMap pt.k pt.K a‖ := fun a => by
    change spectralNorm x.K x.Kb (algebraMap x.K x.Kb (c (algebraMap pt.k pt.K a))) = _
    rw [spectralNorm_extends, tp.nrm]
  have hu : (ix j).under (𝓞 pt.k) = pt.v.asIdeal := by
    refine (pt.v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _ (H := isPrime_ideal_of_embedding j))) fun a ha => ?_).symm
    change spectralNorm x.K x.Kb (j ((algebraMap (𝓞 pt.k) Zb a : Zb) : Qb)) < 1
    have e : ((algebraMap (𝓞 pt.k) Zb a : Zb) : Qb) = ((a : pt.k) : Qb) := rfl
    rw [e, hj, hn]
    exact (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := pt.v) a).2 ha
  have := pt.max.isPrime
  have := isPrime_ideal_of_embedding j
  obtain ⟨s, hs, e⟩ := trans_primes pt.k (ix j) pt.P (hu.trans pt.ov.symm)
  refine ⟨j.comp (s⁻¹ : G).toAlgHom.toRingHom, tp, fun a => ?_, fun z => ?_⟩
  · have e1 : (s⁻¹ : G) (a : Qb) = a := mem_Gal.1 (inv_mem hs) a a.2
    change j ((s⁻¹ : G) a) = _
    rw [e1]
    exact hj a
  · rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
theorem ex_pt (x : LF) : ∃ (pt : WeilDeligneTheory.Pt) (c : pt.K ≃+* x.K), AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := by
  let e : x.F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let σ : e.fieldRange ≃+* x.F := (AlgEquiv.ofInjectiveField e).symm.toRingEquiv
  have : FiniteDimensional ℚ e.fieldRange := (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional
  have : NumberField e.fieldRange := { to_finiteDimensional := inferInstance }
  exact ⟨WeilDeligneTheory.ptV e.fieldRange (AutomorphicRepresentationsGL.plE σ x.v), AutomorphicRepresentationsGL.completionTransportEquiv σ x.v, AutomorphicRepresentationsGL.norm_completionTransportEquiv x.v, (AutomorphicRepresentationsGL.over_placeTransport σ x.v).residue_card_eq_of_over.symm⟩
end LocalFieldPointExistence
open LocalFieldPointExistence
theorem dw4 : PremodelExistence := ⟨fun _ pt c tp => ex_pre pt c tp, ex_pt⟩
theorem mv (h2 : EmbeddingsConjugate) : PremodelTransport := by
  intro x pt c ι ι' h
  obtain ⟨s, hs⟩ := h2 x ι ι'
  obtain ⟨pt', σ', F', t'⟩ := AutomorphicRepresentationsGL.Ld.ex_pull s⁻¹ pt
  have t := AutomorphicRepresentationsGL.Ld.tsymm t'
  rw [inv_inv] at t
  refine ⟨pt', s, σ'.symm, F'.symm, t, hs, ⟨⟨fun a => ?_, ?_⟩, fun a => ?_, fun z => ?_⟩⟩
  · change ‖c (F'.symm.symm a)‖ = ‖a‖
    rw [h.tp.nrm, (AutomorphicRepresentationsGL.Ld.tp t).symm.nrm]
  · exact (AutomorphicRepresentationsGL.Ld.tp t).q.symm.trans h.tp.q
  · have e1 : (a : Qb) = s (σ' a) := by simpa using t.res (σ' a)
    have e2 : algebraMap pt'.k pt'.K a = F'.symm (algebraMap pt.k pt.K (σ' a)) := by
      simpa using (t.ex.2 (σ' a)).symm
    rw [e1, ← hs, h.alg, e2]
    simp
  · rw [t.pl, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h.ind]
    have e : ((s⁻¹ • z : Zb) : Qb) = (s⁻¹ : G) z := rfl
    have e' : s ((s⁻¹ : G) (z : Qb)) = z := s.apply_symm_apply _
    rw [e, hs, e']
theorem modelNonempty_of_weilGroupIso (h3 : WeilGroupIso) : ModelNonempty := fun x => by
  obtain ⟨pt, c, tp⟩ := ex_pt x
  obtain ⟨ι, h⟩ := ex_pre pt c tp
  exact ⟨h.toModel₂ h3⟩
theorem modelExistsAtPoint_of_weilGroupIso (h3 : WeilGroupIso) : ModelExistsAtPoint := fun x pt c tp => by
  obtain ⟨ι, h⟩ := ex_pre pt c tp
  exact ⟨h.toModel₂ h3, rfl, rfl⟩
end LocalCorrespondence
end
end
section
open NumberField Polynomial LocalCorrespondence LocalCorrespondence.LF Filter Topology IsDedekindDomain
noncomputable section
namespace LocalCorrespondence
namespace ExtensionUniformizerNorm
set_option linter.unusedSectionVars false
variable {x y : LF}

theorem lt_one (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} (h : ‖a‖ < 1) : ‖f a‖ < 1 := by
  have h1 : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  have h2 : Tendsto (fun n : ℕ => f a ^ n) atTop (𝓝 0) := by
    have := (hf.tendsto 0).comp h1
    simpa [Function.comp_def, map_pow] using this
  by_contra h3
  have h4 := h2.norm
  rw [norm_zero] at h4
  obtain ⟨n, hn⟩ := (h4.eventually (gt_mem_nhds one_pos)).exists
  rw [norm_pow] at hn
  exact absurd hn (not_lt.2 (one_le_pow₀ (not_lt.1 h3)))

theorem le_one (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} (h : ‖a‖ ≤ 1) : ‖f a‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : x.K) 1).exists_bound_of_continuousOn hf.continuousOn
  by_contra h3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 h3)
  have := hC (a ^ n) (by simpa using pow_le_one₀ (norm_nonneg a) h)
  rw [map_pow, norm_pow] at this
  linarith

theorem le_iff (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} : ‖f a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  refine ⟨fun h => ?_, le_one f hf⟩
  by_contra h3
  have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at h3; exact h3 zero_le_one
  have := lt_one f hf (a := a⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 h3))
  rw [map_inv₀, norm_inv] at this
  have h5 : f a ≠ 0 := (map_ne_zero f).2 h0
  exact absurd ((inv_lt_one₀ (norm_pos_iff.2 h5)).1 this) (not_lt.2 h)

theorem lt_iff (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} : ‖f a‖ < 1 ↔ ‖a‖ < 1 := by
  refine ⟨fun h => ?_, lt_one f hf⟩
  by_contra h3
  have h3 := not_lt.1 h3
  have h0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at h3; linarith
  have h4 := le_one f hf (a := a⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h3)
  rw [map_inv₀, norm_inv] at h4
  have h5 : f a ≠ 0 := (map_ne_zero f).2 h0
  exact absurd ((one_lt_inv₀ (norm_pos_iff.2 h5)).2 h) (not_lt.2 h4)

section spec
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L]

theorem root_bound {g : K[X]} (hg : g.Monic) (hd : 0 < g.natDegree) {w : L} (h : aeval w g = 0) :
    ∃ i < g.natDegree, spectralNorm K L w ^ g.natDegree ≤ ‖g.coeff i‖ * spectralNorm K L w ^ i := by
  let _ := spectralNorm.normedField K L
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := K) (L := L))
  have e : w ^ g.natDegree = - ∑ i ∈ Finset.range g.natDegree, algebraMap K L (g.coeff i) * w ^ i := by
    have h1 := h
    rw [hg.as_sum] at h1
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h1
    exact eq_neg_of_add_eq_zero_left h1
  obtain ⟨i, hi, h2⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.range g.natDegree) (Finset.nonempty_range_iff.2 hd.ne') (fun i => algebraMap K L (g.coeff i) * w ^ i)
  refine ⟨i, Finset.mem_range.1 hi, ?_⟩
  have h3 : ‖w ^ g.natDegree‖ ≤ ‖algebraMap K L (g.coeff i) * w ^ i‖ := by rw [e, norm_neg]; exact h2
  rw [norm_pow, norm_mul, norm_pow] at h3
  have h4 : ‖algebraMap K L (g.coeff i)‖ = ‖g.coeff i‖ := spectralNorm_extends _
  rw [h4] at h3
  exact h3

theorem root_le {g : K[X]} (hg : g.Monic) (hd : 0 < g.natDegree) {w : L} (h : aeval w g = 0)
    (hc : ∀ i, ‖g.coeff i‖ ≤ 1) : spectralNorm K L w ≤ 1 := by
  by_contra h1
  have h1 := not_le.1 h1
  obtain ⟨i, hi, h2⟩ := root_bound hg hd h
  have h3 : spectralNorm K L w ^ i < spectralNorm K L w ^ g.natDegree := pow_lt_pow_right₀ h1 hi
  have h4 : ‖g.coeff i‖ * spectralNorm K L w ^ i ≤ 1 * spectralNorm K L w ^ i :=
    mul_le_mul_of_nonneg_right (hc i) (by positivity)
  linarith

theorem root_lt {g : K[X]} (hg : g.Monic) (hd : 0 < g.natDegree) {w : L} (h : aeval w g = 0)
    (hc : ∀ i < g.natDegree, ‖g.coeff i‖ < 1) : spectralNorm K L w < 1 := by
  by_contra h1
  have h1 := not_lt.1 h1
  obtain ⟨i, hi, h2⟩ := root_bound hg hd h
  have h3 : spectralNorm K L w ^ i ≤ spectralNorm K L w ^ g.natDegree := pow_le_pow_right₀ h1 hi.le
  have h5 : 0 < spectralNorm K L w ^ i := by positivity
  have h4 : ‖g.coeff i‖ * spectralNorm K L w ^ i < 1 * spectralNorm K L w ^ i :=
    mul_lt_mul_of_pos_right (hc i hi) h5
  linarith

theorem coeff_le {z : L} (h : spectralNorm K L z ≤ 1) (i : ℕ) : ‖(minpoly K z).coeff i‖ ≤ 1 :=
  (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral z))).1 h i

theorem coeff_lt {z : L} (h : spectralNorm K L z < 1) {i : ℕ} (hi : i < (minpoly K z).natDegree) :
    ‖(minpoly K z).coeff i‖ < 1 := by
  have h1 : spectralValueTerms (minpoly K z) i ≤ spectralNorm K L z :=
    le_ciSup (spectralValueTerms_bddAbove (minpoly K z)) i
  rw [spectralValueTerms_of_lt_natDegree _ hi] at h1
  have h2 : (0 : ℝ) < 1 / ((minpoly K z).natDegree - i : ℝ) := by
    have : (i : ℝ) < (minpoly K z).natDegree := by exact_mod_cast hi
    exact one_div_pos.2 (sub_pos.2 this)
  by_contra h3
  have h4 := Real.one_le_rpow (not_lt.1 h3) h2.le
  linarith

theorem spec_inv {z : L} (_ : z ≠ 0) : spectralNorm K L z⁻¹ = (spectralNorm K L z)⁻¹ := by
  let _ := spectralNorm.normedField K L
  exact norm_inv z

theorem spec_pos {z : L} (hz : z ≠ 0) : 0 < spectralNorm K L z := by
  let _ := spectralNorm.normedField K L
  exact norm_pos_iff.2 hz

end spec

theorem map_root (e : Ext x y) (z : x.Kb) : aeval (e.b z) ((minpoly x.K z).map e.f) = 0 := by
  have h1 : aeval z (minpoly x.K z) = 0 := minpoly.aeval _ _
  have h2 : (algebraMap y.K y.Kb).comp e.f = (e.b : x.Kb →+* y.Kb).comp (algebraMap x.K x.Kb) :=
    RingHom.ext fun a => (e.comm a).symm
  have h3 : eval₂ (algebraMap x.K x.Kb) z (minpoly x.K z) = 0 := h1
  have h4 := hom_eval₂ (minpoly x.K z) (algebraMap x.K x.Kb) (e.b : x.Kb →+* y.Kb) z
  rw [h3, map_zero] at h4
  rw [aeval_def, eval₂_map, h2]
  exact h4.symm

theorem deg_pos (z : x.Kb) : 0 < (minpoly x.K z).natDegree :=
  minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)

theorem fwd_le (e : Ext x y) {z : x.Kb} (h : spectralNorm x.K x.Kb z ≤ 1) :
    spectralNorm y.K y.Kb (e.b z) ≤ 1 := by
  have hm : (minpoly x.K z).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  refine root_le (hm.map _) (by rw [hm.natDegree_map]; exact deg_pos z) (map_root e z) fun i => ?_
  rw [coeff_map]
  exact le_one e.f e.cont (coeff_le h i)

theorem fwd_lt (e : Ext x y) {z : x.Kb} (h : spectralNorm x.K x.Kb z < 1) :
    spectralNorm y.K y.Kb (e.b z) < 1 := by
  have hm : (minpoly x.K z).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
  refine root_lt (hm.map _) (by rw [hm.natDegree_map]; exact deg_pos z) (map_root e z) fun i hi => ?_
  rw [hm.natDegree_map] at hi
  rw [coeff_map]
  exact lt_one e.f e.cont (coeff_lt h hi)

theorem nrm_one (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} (h : ‖a‖ = 1) : ‖f a‖ = 1 :=
  le_antisymm ((le_iff f hf).2 h.le) (not_lt.1 fun h' => by
    have := (lt_iff f hf).1 h'
    linarith)

theorem absNorm_eq_of_continuous_ringEquiv (f : x.K ≃+* y.K) (hf : Continuous f) :
    Ideal.absNorm x.v.asIdeal = Ideal.absNorm y.v.asIdeal := by
  have hg : Continuous (f : x.K →+* y.K) := hf
  have m1 : ∀ a : x.K, a ∈ x.v.adicCompletionIntegers x.F ↔ f a ∈ y.v.adicCompletionIntegers y.F := fun a => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
      ← Valued.toNormedField.norm_le_one_iff, ← Valued.toNormedField.norm_le_one_iff]
    exact (le_iff (f : x.K →+* y.K) hg).symm
  let φ : x.v.adicCompletionIntegers x.F ≃+* y.v.adicCompletionIntegers y.F :=
    { toFun := fun a => ⟨f a.1, (m1 _).1 a.2⟩
      invFun := fun b => ⟨f.symm b.1, (m1 _).2 (by simp)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have := Nat.card_congr (IsLocalRing.ResidueField.mapEquiv φ).toEquiv
  rwa [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at this

theorem le_inv {q t : ℝ} {k : ℤ} (hq : 1 < q) (h : t = q ^ k) (h1 : t < 1) : t ≤ q⁻¹ := by
  have h2 : k < 0 := (zpow_lt_one_iff_right₀ hq).1 (h ▸ h1)
  rw [h, ← zpow_neg_one]
  exact zpow_le_zpow_right₀ hq.le (by omega)

theorem unif_map (f : x.K ≃+* y.K) (hf : Continuous f) (hq : SymplecticTransfer.qv x.v = SymplecticTransfer.qv y.v) :
    ‖f (SymplecticTransfer.unif x.v).val‖ = (SymplecticTransfer.qv y.v)⁻¹ := by
  have hg : Continuous (f : x.K →+* y.K) := hf
  have q1 : 1 < SymplecticTransfer.qv y.v := SymplecticTransfer.one_lt_residueCard₇ y.v
  have hπ : ‖(SymplecticTransfer.unif x.v).val‖ = (SymplecticTransfer.qv y.v)⁻¹ := hq ▸ SymplecticTransfer.norm_unif x.v
  have hρ : ‖(SymplecticTransfer.unif y.v).val‖ = (SymplecticTransfer.qv y.v)⁻¹ := SymplecticTransfer.norm_unif y.v
  have lq : (SymplecticTransfer.qv y.v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ q1
  have hπ0 : (SymplecticTransfer.unif x.v).val ≠ 0 := (SymplecticTransfer.unif x.v).ne_zero
  have h1 : ‖f (SymplecticTransfer.unif x.v).val‖ < 1 := lt_one (f : x.K →+* y.K) hg (hπ ▸ lq)
  apply le_antisymm
  · obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow ((map_ne_zero f).2 hπ0)
    exact le_inv q1 hk h1
  set b := f.symm (SymplecticTransfer.unif y.v).val with hb
  have hfb : f b = (SymplecticTransfer.unif y.v).val := by simp [hb]
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hfb
    exact (SymplecticTransfer.unif y.v).ne_zero hfb.symm
  have hb1 : ‖b‖ < 1 := (lt_iff (f : x.K →+* y.K) hg).1 (by
    show ‖f b‖ < 1
    rw [hfb, hρ]
    exact lq)
  obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow hb0
  rw [hq] at hj
  have h2 : ‖b‖ ≤ (SymplecticTransfer.qv y.v)⁻¹ := le_inv q1 hj hb1
  have h3 : ‖b * (SymplecticTransfer.unif x.v).val⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, hπ, inv_inv]
    have : 0 < SymplecticTransfer.qv y.v := by linarith
    calc ‖b‖ * SymplecticTransfer.qv y.v ≤ (SymplecticTransfer.qv y.v)⁻¹ * SymplecticTransfer.qv y.v := mul_le_mul_of_nonneg_right h2 this.le
      _ = 1 := inv_mul_cancel₀ this.ne'
  have h4 := le_one (f : x.K →+* y.K) hg h3
  have h5 : (f : x.K →+* y.K) (b * (SymplecticTransfer.unif x.v).val⁻¹) = f b * (f (SymplecticTransfer.unif x.v).val)⁻¹ := by simp
  rw [h5, hfb, norm_mul, norm_inv, hρ] at h4
  have h6 : 0 < ‖f (SymplecticTransfer.unif x.v).val‖ := norm_pos_iff.2 ((map_ne_zero f).2 hπ0)
  rwa [← div_eq_mul_inv, div_le_one h6] at h4

theorem cont_ring {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [TopologicalSpace A] [TopologicalSpace B]
    {_ : Algebra R A} {_ : Algebra R B} (e : B ≃A[R] A) : ∃ c : A ≃+* B, Continuous c :=
  ⟨e.symm.toAlgEquiv.toRingEquiv, e.symm.continuous⟩

end ExtensionUniformizerNorm

theorem model_extension_aux_holds : EXn := by
  intro x y e z
  refine ⟨fun h => ?_, ExtensionUniformizerNorm.fwd_lt e⟩
  by_contra h1
  have h1 := not_lt.1 h1
  have hz : z ≠ 0 := by
    rintro rfl
    rw [spectralNorm_zero] at h1
    linarith
  have h2 : spectralNorm x.K x.Kb z⁻¹ ≤ 1 := by
    rw [ExtensionUniformizerNorm.spec_inv hz]
    exact inv_le_one_of_one_le₀ h1
  have h3 := ExtensionUniformizerNorm.fwd_le e h2
  rw [map_inv₀, ExtensionUniformizerNorm.spec_inv ((map_ne_zero e.b).2 hz)] at h3
  have h4 : 0 < spectralNorm y.K y.Kb (e.b z) := by
    exact ExtensionUniformizerNorm.spec_pos ((map_ne_zero e.b).2 hz)
  exact absurd ((one_lt_inv₀ h4).2 h) (not_lt.2 h3)

theorem model_aux_statement_holds : TPe := by
  intro x y f hf
  have hg : Continuous (f : x.K →+* y.K) := hf
  have hq : SymplecticTransfer.qv x.v = SymplecticTransfer.qv y.v := by
    show ((Ideal.absNorm x.v.asIdeal : ℕ) : ℝ) = ((Ideal.absNorm y.v.asIdeal : ℕ) : ℝ)
    rw [ExtensionUniformizerNorm.absNorm_eq_of_continuous_ringEquiv f hf]
  refine ⟨fun a => ?_, hq⟩
  have q1 : 1 < SymplecticTransfer.qv y.v := SymplecticTransfer.one_lt_residueCard₇ y.v
  have hπ : ‖(SymplecticTransfer.unif x.v).val‖ = (SymplecticTransfer.qv y.v)⁻¹ := hq ▸ SymplecticTransfer.norm_unif x.v
  have key := ExtensionUniformizerNorm.unif_map f hf hq
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow ha
  rw [hq] at hk
  have h1 : ‖a * (SymplecticTransfer.unif x.v).val ^ k‖ = 1 := by
    rw [norm_mul, norm_zpow, hπ, hk, inv_zpow, mul_inv_cancel₀]
    exact (zpow_pos (by linarith) _).ne'
  have h2 := ExtensionUniformizerNorm.nrm_one (f : x.K →+* y.K) hg h1
  have h3 : ‖f a‖ * ‖f (SymplecticTransfer.unif x.v).val‖ ^ k = 1 := by
    have : (f : x.K →+* y.K) (a * (SymplecticTransfer.unif x.v).val ^ k) = f a * f (SymplecticTransfer.unif x.v).val ^ k := by
      simp [map_zpow₀]
    rw [this, norm_mul, norm_zpow] at h2
    exact h2
  rw [key, inv_zpow] at h3
  rw [hk]
  have h4 : SymplecticTransfer.qv y.v ^ k ≠ 0 := (zpow_pos (by linarith) _).ne'
  field_simp at h3
  exact h3

theorem qp1 : PadicFieldIsLocalField := by
  intro p _
  let P : Nat.Primes := ⟨p, Fact.out⟩
  exact ⟨⟨ℚ, Rat.HeightOneSpectrum.primesEquiv.symm P⟩, ExtensionUniformizerNorm.cont_ring (Padic.adicCompletionEquiv (𝓞 ℚ) P)⟩

end LocalCorrespondence
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
noncomputable section
namespace LocalCorrespondence
namespace ExtensionDecompositionGroup
variable {x y : LF}

theorem fst (e : Ext x y) {pt pt' : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {c' : pt'.K ≃+* y.K} {ι ι'}
    (H : Pre x pt c ι) (H' : Pre y pt' c' ι') (h : pt.IsLocalExtension pt') (hb : ∀ z, e.b (ι z) = ι' z)
    {f : pt.K →+* pt'.K} (hf : pt.IsExt pt' f) (a : pt.K) : e.f (c a) = c' (f a) := by
  refine WeilDeligneTheory.F.dense_ext (f := fun a => e.f (c a)) (g := fun a => c' (f a))
    (e.cont.comp H.tp.cont) (H'.tp.cont.comp hf.1) (fun a0 => ?_) a
  have h1 := hf.2 a0 ⟨a0, h.1 a0.2⟩ rfl
  have h2 := H.alg a0
  have h3 := H'.alg ⟨a0, h.1 a0.2⟩
  refine (algebraMap y.K y.Kb).injective ?_
  show algebraMap y.K y.Kb (e.f (c _)) = algebraMap y.K y.Kb (c' (f _))
  rw [h1, ← e.comm, ← h3, ← hb]
  erw [← h2]

theorem trc (e : Ext x y) {pt pt' : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {c' : pt'.K ≃+* y.K}
    (h : pt.IsLocalExtension pt') {f : pt.K →+* pt'.K} (hf : pt.IsExt pt' f) (H : ∀ a, e.f (c a) = c' (f a)) (b : pt'.K) :
    e.tr (c' b) = c (pt.tr pt' b) := by
  rw [WeilDeligneTheory.F.tr_eq h.1 ((WeilDeligneTheory.F.isExt_iff h.1).1 hf), Ext.tr]
  let _ := f.toAlgebra
  let _ := e.f.toAlgebra
  rw [Algebra.trace_eq_of_equiv_equiv c c' (RingHom.ext H), c.apply_symm_apply]

theorem fix (h5 : GaloisDecompositionGroupIso) (e : Ext x y) {pt pt' : WeilDeligneTheory.Pt} {c : pt.K ≃+* x.K} {c' : pt'.K ≃+* y.K} {ι}
    (H : Pre x pt c ι) (H' : Pre y pt' c' (e.up ι)) : pt'.D ≤ Gal pt.k := by
  obtain ⟨res, r1, -⟩ := h5 y pt' c' _ H'
  intro g hg
  refine mem_Gal.2 fun a ha => (e.up ι).injective ?_
  have h1 := r1 (res.symm ⟨g, hg⟩) a
  rw [MulEquiv.apply_symm_apply] at h1
  refine h1.trans ?_
  have h2 := H.alg ⟨a, ha⟩
  have h3 : e.up ι a = algebraMap y.K y.Kb (e.f (c (algebraMap pt.k pt.K ⟨a, ha⟩))) := by
    rw [← e.comm, ← h2]; rfl
  rw [h3]
  exact AlgEquiv.commutes _ _

theorem surj1 {F E : Type} [Field F] [Field E] (f : F →+* E)
    (h : (letI := f.toAlgebra; Module.finrank F E) = 1) : Function.Surjective f := by
  letI := f.toAlgebra
  have bt : (⊥ : Subalgebra F E) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  intro u
  have hu : u ∈ (⊥ : Subalgebra F E) := bt ▸ Algebra.mem_top
  exact Algebra.mem_bot.1 hu
end ExtensionDecompositionGroup

theorem exc (h1 : ModelExtensionCompat) : EXc := by
  intro x y e M M' hl hb
  have ho : ModelLiesOver e M M' 1 := ⟨hl.1, one_mem _, fun z => by simpa using hb z⟩
  obtain ⟨-, h2, h3⟩ := h1 x y e M M' 1 ho
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ hl
  have H := fun f (hf : M.pt.IsExt M'.pt f) => ExtensionDecompositionGroup.fst e M.pre M'.pre hl hb hf
  refine ⟨fun f hf => H f hf, ?_, ExtensionDecompositionGroup.trc e hl hf (H f hf), fun w' w => ?_⟩
  · rw [h2]; show _ = M'.pt.W.relIndex (WeilDeligneTheory.WW M.pt.k M.pt.P); rw [hl.2]
  · rw [h3, one_mul, inv_one, mul_one]; exact eq_comm

theorem extension_statement_of_pointAboveIsExtension (h1 : PointAboveIsExtension) (h2 : EXc) (h3 : WeilGroupIso) (h4 : EXn) (h5 : GaloisDecompositionGroupIso) : EXz := by
  intro x y e pt c ι pt' c' H H'
  have hP : pt.P = pt'.P := by
    ext z
    rw [H.ind, H'.ind]; exact (h4 x y e _).symm
  have hfd : FiniteDimensional ℚ (pt.k ⊔ pt'.k : Fld) := by
    have := pt.fd; have := pt'.fd; exact IntermediateField.finiteDimensional_sup _ _
  let z := WeilDeligneTheory.ptP (pt.k ⊔ pt'.k) hfd pt'.P pt'.max
  have l1 : pt.IsLocalExtension z := ⟨le_sup_left, hP⟩
  have l2 : pt'.IsLocalExtension z := ⟨le_sup_right, rfl⟩
  have hD : pt'.D = z.D := by
    refine le_antisymm (fun g hg => ⟨hg.1, ?_⟩) (inf_le_inf_left _ (Gal_anti l2.1))
    show g ∈ Gal (pt.k ⊔ pt'.k)
    rw [Gal_sup]
    exact ⟨ExtensionDecompositionGroup.fix h5 e H H' hg, hg.2⟩
  obtain ⟨f, hf, hu⟩ := WeilDeligneTheory.F.ext _ _ l2
  let E := LocalLanglandsCorrespondence.tr.eqv l2 hD hf
  have tE : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E := LocalLanglandsCorrespondence.tr.tp l2 hD hf
  have hE : ∀ a, E a = f a := fun a => rfl
  let c'' : z.K ≃+* y.K := E.symm.trans c'
  have tc : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c'' := ⟨fun a => (H'.tp.nrm _).trans (tE.symm.nrm a), tE.symm.q.trans H'.tp.q⟩
  obtain ⟨e2, h6⟩ := h1 y pt' c' (e.up ι) z H' l2
  have h7 := (h2 y (lf z.v) e2 (H'.toModel₂ h3) (h6.toModel₂ h3) l2 (fun _ => rfl)).1 f hf
  refine ⟨z, c'', l1, l2, hD, ⟨tc, fun a => ?_, fun u => H'.ind u⟩, fun f' hf' a => ?_⟩
  · have i1 := h6.alg a
    have i2 : e2.f (c'' (algebraMap z.k z.K a)) = algebraMap z.k z.K a := by
      refine (h7 (E.symm _)).trans ?_
      exact E.apply_symm_apply _
    refine e2.b.injective ?_
    rw [e2.comm, i2]
    exact i1
  · rw [hu f' hf']
    show c' (E.symm (E a)) = c' a
    rw [E.symm_apply_apply]

theorem ex1 (h1 : TPe) (h2 : EXn) : PremodelUnderIsomorphism := by
  intro x y e pt c' ι' hd H
  have hs := ExtensionDecompositionGroup.surj1 e.f hd
  let E : x.K ≃+* y.K := RingEquiv.ofBijective e.f ⟨e.f.injective, hs⟩
  have tE : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso E := h1 x y E e.cont
  let c : pt.K ≃+* x.K := c'.trans E.symm
  have hc : ∀ a, e.f (c a) = c' a := fun a => E.apply_symm_apply _
  refine ⟨c, hc, ⟨⟨fun a => (tE.symm.nrm _).trans (H.tp.nrm a), H.tp.q.trans tE.symm.q⟩, fun a => ?_, fun z => ?_⟩⟩
  · show e.b.symm (ι' a) = _
    rw [H.alg, ← hc, ← e.comm, e.b.symm_apply_apply]
  · have h3 : e.b (e.dn ι' z) = ι' z := e.b.apply_symm_apply _
    rw [H.ind, ← h2 x y e, h3]

theorem exAll (h0 : PremodelExistence) (h1 : PremodelTransport) (h2 : EXz) (h3 : WeilGroupIso) (h4 : EXc) : CompatibleModelsExist := by
  intro x y e
  obtain ⟨pt', c', t'⟩ := h0.2 y
  obtain ⟨ι', H'⟩ := h0.1 y pt' c' t'
  obtain ⟨pt0, c0, t0⟩ := h0.2 x
  obtain ⟨ι0, H0⟩ := h0.1 x pt0 c0 t0
  obtain ⟨pt, s, σ, F, -, -, H⟩ := h1 x pt0 c0 ι0 (e.dn ι') H0
  have eι : e.up (e.dn ι') = ι' := RingHom.ext fun z => e.b.apply_symm_apply _
  rw [← eι] at H'
  obtain ⟨z, c'', l1, l2, -, Hz, -⟩ := h2 x y e pt _ _ pt' c' H H'
  have h5 := h4 x y e (H.toModel₂ h3) (Hz.toModel₂ h3) l1 (fun _ => rfl)
  exact ⟨H.toModel₂ h3, Hz.toModel₂ h3, l1, fun _ => rfl, h5.2.1, h5.2.2.1, h5.2.2.2⟩

theorem exIm (h : CompatibleModelsExist) : ∀ x y (e : Ext x y) w', ∃! w, e.Im w' w := by
  intro x y e w'
  obtain ⟨M, M', l, -, -, -, hI⟩ := h x y e
  have hm : (M'.θ w' : G) ∈ M.pt.W := by
    exact ((WeilDeligneTheory.weil.sub _ _ l).1.le (M'.θ w').2).1
  refine ⟨M.θ.symm ⟨_, hm⟩, ?_, fun w hw => ?_⟩
  · exact (hI _ _).2 (by rw [MulEquiv.apply_symm_apply])
  · refine M.θ.injective ?_
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext ((hI _ _).1 hw)
end LocalCorrespondence
end
end
section
open NumberField IsDedekindDomain LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.ArtinReciprocityMembership
open WeilDeligneTheory WeilDeligneTheory.F

theorem rec_mem (pt : WeilDeligneTheory.Pt) (w : pt.W) (z : WeilDeligneTheory.Pt) (hz : pt.Ab z) :
    (w : G) ∈ z.D ↔ weilReciprocityMap pt w ∈ pt.LocalNormGroup z := by
  have h := phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr pt
  have := (h.2 z hz).1 (weilReciprocityMap pt w) (weilGroupInclusion pt w)⁻¹ (by rw [localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, toAb_inv])
  rw [← this]
  exact (inv_mem_iff (x := (w : G))).symm

end LocalCorrespondence.ArtinReciprocityMembership
namespace LocalCorrespondence
open WeilDeligneTheory WeilDeligneTheory.F ArtinReciprocityMembership
theorem are (h : ARc) : ARe := by
  intro a ha x
  obtain ⟨M, hM⟩ := ha x
  refine ⟨fun u => ?_, fun w => ?_, fun L _ _ w => ?_⟩
  · obtain ⟨w, e⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity M.pt (Units.map M.c.symm.toRingHom.toMonoidHom u)
    refine ⟨M.θ.symm w, Units.ext ?_⟩
    rw [hM, MulEquiv.apply_symm_apply, e]
    simp
  · rw [hM, M.tp.nrm, SymplecticTransfer.norm_of_val M.pt.v (rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity _ _), M.deg, M.tp.q]
    rfl
  · obtain ⟨z, -, fd, hfix, hnm, hab⟩ := (h x M).2 L inferInstance
    have hz : M.pt.Ab z := hab.1 inferInstance
    rw [hfix, rec_mem _ _ z hz, ← hnm, hM]
end LocalCorrespondence
end
end
