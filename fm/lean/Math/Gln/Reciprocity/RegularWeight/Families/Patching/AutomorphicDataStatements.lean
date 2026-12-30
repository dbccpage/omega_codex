import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFunctors
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.PatchedFibre
import Gln.Reciprocity.RegularWeight.Families.Patching.OccurrenceComparison
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)
set_option linter.unusedVariables false

noncomputable section
namespace ChangeOfWeight
namespace CharpolyCoefficientIndex
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

structure AuxiliaryLevelData (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r) (K' : Subgroup (W.LA.G LB.m)) : Type 2 where
  P : HeckeMonoidDatum (GLq L Rank.r) (W.LA.G LB.m) Unit
  𝔇 : PatchedFunctor (PS E hA) P.Δ Unit U
  φ : ∀ n, MvPolynomial Unit (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) ≃+* 𝔇.H n
  ε : ∀ n (a : FiniteCoefficientModule (PS E hA) P.Δ) i, (cyC (Y := GLLines L Rank.r) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp
    (indRep P (W.Pk.𝒟.F n) (restrictFiniteModule₂ (MulEquiv.refl P.Δ).toMonoidHom a))).X i ≃+ (𝔇.D n a).X i
  hK : P.K = K'
  hΔ : (P.Δ : Set (W.LA.G LB.m)) = K'
  generalLinearAtP₂ : GeneralLinearAtP l W.j J' P
  pat : IsPatchedFunctor (Y := GLLines L Rank.r) W.Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇 φ ε
  hI : 𝔇.I = maximalIdeal (PS E hA)
variable {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {J' : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)}
def HasAuxiliaryCochainPackage (T : AuxiliaryLevelData W J' K') (𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) : Prop :=
    ∃ (Pkb : CochainPackage 𝒬b (maximalIdeal (PS E hA)) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) W.η (cStd (OE E) q Rank.r))
      (ρR : ∀ n, 𝒬.R (maximalIdeal (PS E hA)) n →+* 𝒬b.R (maximalIdeal (PS E hA)) n)
      (ρ : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n →+* 𝒬b.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (τ : _) (τ' : _),
      (∀ n i, ρR n (𝒬.op _ n i) = 𝒬b.op _ n (ιb n i)) ∧ (∀ n a, ρR n (𝒬.o _ n a) = 𝒬b.o _ n a) ∧
      (∀ n z, ρR n (𝒬.δ (maximalIdeal (PS E hA)) n z).val = (𝒬b.δ (maximalIdeal (PS E hA)) n z).val ∧
        ρR n (𝒬.t (maximalIdeal (PS E hA)) n z).val = (𝒬b.t (maximalIdeal (PS E hA)) n z).val) ∧
      (∀ n r, InvariantRing.val _ _ (ρ n r) = ρR n (InvariantRing.val _ _ r)) ∧
      SemilinearNatMap W.Pk.𝒟 Pkb.𝒟 (fun n r r' => r' = ρ n r) τ ∧ SemilinearNatMap Pkb.𝒟 W.Pk.𝒟 (fun n r' r => r' = ρ n r) τ' ∧
      (∀ n X v, τ' n X (τ n X v) = v) ∧
      (∃ Dt : ℕ, ∀ j, Dt < j → KillsAllFiniteCohomology (Y := GLLines L Rank.r) Pkb.ℰ T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j 1) ∧
      ∃ (𝔇b : PatchedFunctor (PS E hA) T.P.Δ Unit U) (φb : _) (εb : _),
        IsPatchedFunctor (Y := GLLines L Rank.r) Pkb.𝒟 T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (MulEquiv.refl _) 𝔇b φb εb ∧ 𝔇b.I = maximalIdeal (PS E hA)
def thR (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* 𝔇.Tr l :=
  (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l)).comp
    (RingHom.pi fun n => ((W.φ n).toRingHom.comp C).comp (Pi.evalRingHom _ n))
def KillsPatchedAnnihilator (T : AuxiliaryLevelData W J' K') (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) (z₀ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l) : Prop :=
  ∀ r : ∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n, (fun n => T.φ n (C (r n))) ∈ T.𝔇.PatchedCohomologyAnnihilator₂ V₂ → z₀ r = 0
def IsActionExtension [Algebra O' (PS E hA)] (T : AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) : Prop :=
  ∃ (V' : ProfiniteCoefficientModule (PS E hA) LB.UniformiserPowerDetMonoid) (ev : V.X ≃ₗ[PS E hA] V'.X) (nv : LB.IwahoriTorusMonoid → O') (e₂ : V'.X ≃ₗ[PS E hA] V₂.X),
    (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) ∧ (∀ δ : LB.IwahoriTorusMonoid, δ.1 ∈ LB.UniformiserPowerDetMonoid) ∧
    (∀ (δ : LB.IwahoriTorusMonoid) (h : δ.1 ∈ LB.UniformiserPowerDetMonoid) x, V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O' (PS E hA) (nv δ) • ev (V.act δ x)) ∧
    (∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) ∧ nv 1 = 1 ∧
    (∀ (δ : LB.IwahoriTorusMonoid) (d : Fin LB.m → LB.Op) (k : LB.Emb → Fin LB.m → ℕ), δ.1 = Matrix.diagonal d →
      (∀ e i, ∃ u : O'ˣ, LB.τ e (d i) = u * LB.τ e LB.ϖp ^ k e i) →
      nv δ = ∏ e, ∏ i, LB.τ e LB.ϖp ^ ((lam e i.rev - MinorMonomialLattice.wDet (lam e)).toNat * k e i)) ∧
    (∀ (z : LB.Op) (h : Matrix.diagonal (fun _ => z) ∈ LB.UniformiserPowerDetMonoid), ∃ (c : O') (N : ℕ), c ∣ ((l : ℕ) : O') ^ N ∧
      ∀ x, V'.act ⟨_, h⟩ x = algebraMap O' (PS E hA) c • x) ∧
    (∀ i x, e₂ x ∈ V₂.F i ↔ x ∈ V'.F i) ∧
    ∀ (δ : T.P.Δ) (g : LB.UniformiserPowerDetMonoid), (∀ v a b, ((δ : W.LA.G LB.m) v).val a b = (W.D.op (g.1 a b) v : W.LA.K v)) →
      ∀ x, V₂.act δ (e₂ x) = e₂ (V'.act g x)
def IsReducedLattice (T : AuxiliaryLevelData W J' K') (I : Ideal (PS E hA)) {d : ℕ} (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E))
    (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) : Prop :=
  (∀ i, V₂.F i = maximalIdeal (PS E hA) ^ i • ⊤) ∧ ∃ eV : V₂.X ≃ₗ[PS E hA] (Fin d → PS E hA ⧸ I),
    ∀ (γ : levelArithmeticSubgroup l J') (h : W.j (rationalToAdelicGL₅ L Rank.r γ) ∈ T.P.Δ) x, eV (V₂.act ⟨_, h⟩ x) =
      ((Wm γ).map ((algebraMap (PS E hA) (PS E hA ⧸ I)).comp (algebraMap (OE E) (PS E hA)))).mulVec (eV x)
end

def FrInf : Prop := ∀ (L : Fld) [NumberField L] (w : AdelicSymplecticBasics.Pl L), {γ : G | ∃ P, TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹}.Infinite
def IntegersUltrafilterCompact : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (U : Ultrafilter ℕ) (o : ℕ → OE E), FiniteDimensional ℚ_[l] E →
  ∃ x : OE E, Tendsto (fun n => (o n : Ql l)) (U : Filter ℕ) (nhds (x : Ql l))
def PowerSeriesGenerated : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (hA : ℕ) [IsLocalRing (PS E hA)] (e : ℕ) (x : PS E hA),
  ∃ p ∈ Algebra.adjoin (OE E) (Set.range fun i : Fin hA => (MvPowerSeries.X i : PS E hA)), x - p ∈ maximalIdeal (PS E hA) ^ e
def SupportPointLimit : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [IsLocalRing A] [Algebra (OE E) A]
  (Δ Tp : Type) [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule A Δ))
  (M : ProfiniteCoefficientModule A Δ) (j : ℕ) (z : 𝔇.Tr l →+* Ql l), 𝔇.I = maximalIdeal A → (l : A) ∈ maximalIdeal A → IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ →
  (∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j M, f • v = 0) → z f = 0) → (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) A o)) = o) →
  (∀ f : ∀ n, 𝔇.H n, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) f) = 0) ∧
  ∀ (o : ℕ → OE E) (x : OE E), Tendsto (fun n => (o n : Ql l)) (U : Filter ℕ) (nhds (x : Ql l)) →
    z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr l) fun n => 𝔇.s n (algebraMap (OE E) A (o n))) = x
def DlpEx : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (lam : LB.Emb → Fin LB.m → ℤ),
  ∃ dl : MvPolynomial LB.IwahoriDoubleCoset₃ (OE E), ∀ val : LB.IwahoriDoubleCoset₃ → Ql l,
    eval₂ (algebraMap (OE E) (Ql l)) val dl ≠ 0 ↔ IsGenericOperatorValues W lam val
def WtLat : Prop := T.StdExt → T.StdLat → ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (s₀ : ℕ) (ϖ : O') (hL : LocalHypotheses₂ LB s₀ ϖ)
  (eb : LB.Emb ≃ (L →+* Ql l)) (ι : Ql l ≃+* ℂ) (lam : LB.Emb → Fin LB.m → ℤ) (hlam : ∀ e, Antitone (lam e))
  (I : Ideal (PS E hA)) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (B : ℕ), FiniteDimensional ℚ_[l] E →
  ((J' = J ∧ K' = W.LA.SemilocalIwahoriSubgroup LB.m) ∨ (J' = hyperspecialAtResidueCharLevel l J ∧ K' = hyperspecialSubgroup W.LA LB.m)) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = AutomorphicRepresentationsGL.Iw w Rank.r) → (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) →
  (∀ e (x : L), eb e x = ((W.LA.τ (W.D.em e) ((W.κa _).symm (algebraMap L _ x)) : E) : Ql l)) →
  (∃ e : ℕ, 0 < e ∧ ∃ w : O'ˣ, ((l : ℕ) : O') = ϖ ^ e * w) → hL.IsStd lam hlam I V → (∀ e a, |lam e a| ≤ B) →
  ∃ (d : ℕ) (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E)) (ρC : Representation ℂ (GLq L Rank.r) (Fin d → ℂ))
    (wt : (L →+* ℂ) → Fin Rank.r → ℤ) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ),
    (∀ τ i, |wt τ i| ≤ B) ∧ (∀ τ, Antitone (wt τ)) ∧ AutomorphicCohomology.IsWt wt ρC ∧ LatOf ι ρC Wm ∧ IsReducedLattice T I Wm V₂ ∧ IsActionExtension T lam V V₂ ∧
    ∀ e i, wt ((ι : Ql l →+* ℂ).comp (eb e)) i = lam e (i.cast W.rk.symm)
def KillingIwahoriToHyperspecial : Prop := T.IwahoriHyperspecialComparison → ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ)
  (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (j : ℕ)
  (z : 𝔇.Tr l →+* Ql l), FiniteDimensional ℚ_[l] E → 0 < Rank.r → 𝔇.I = maximalIdeal (PS E hA) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → (∀ e, Antitone (lam e)) → IsActionExtension T lam V V₂ →
  IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ → (∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j V, f • v = 0) → z f = 0) →
  (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o) →
  K' = hyperspecialSubgroup W.LA LB.m → IsGenericOperatorValues W lam (fun s => z (𝔇.utT l s)) → KillsPatchedAnnihilator T V₂ (z.comp (thR W))
def KillingIwahoriToIwahori : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ)
  (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) (𝒦₀ : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)) (j : ℕ)
  (z : 𝔇.Tr l →+* Ql l), FiniteDimensional ℚ_[l] E → 0 < Rank.r → 𝔇.I = maximalIdeal (PS E hA) →
  (∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x) → (∀ e, Antitone (lam e)) → IsActionExtension T lam V V₂ →
  IsAnchoredToPlainComplexes 𝔇 l 𝒦₀ → (∀ f : 𝔇.Tr l, (∀ v : 𝒦₀.K j V, f • v = 0) → z f = 0) →
  (∀ o : OE E, z (𝔇.alg l (algebraMap (OE E) (PS E hA) o)) = o) →
  K' = W.LA.SemilocalIwahoriSubgroup LB.m → KillsPatchedAnnihilator T V₂ (z.comp (thR W))
def TorsionPointAllOperators : Prop := T.BigTw → T.TorHs → NormFunctor.TopFin → ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ)
  (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)) (J : LvJ L Rank.r) (hA : ℕ)
  [IsLocalRing (PS E hA)] (O' : Subring E) [IsLocalRing O'] [Algebra O' (PS E hA)] (LB : LocalDataAtP O')
  (𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U) (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (J' : LvJ L Rank.r)
  (K' : Subgroup (W.LA.G LB.m)) (T : AuxiliaryLevelData W J' K') (𝒬b : GlobalLevelData Λ Rank.r (GLa L Rank.r))
  (ixb : ∀ n, 𝒬b.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (ιb : ∀ n, 𝒬.I n → 𝒬b.I n) (S : Finset (AdelicSymplecticBasics.Pl L)) (ι : Ql l ≃+* ℂ)
  (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Y : ∀ n, TaylorWilesLevelData E L Rank.r q n (GLa L Rank.r) (levelAwayFromPrime l J') (sphericalHeckeMultiset Rank.r S))
  (ιx : ∀ n, (Y n).I → 𝒬b.I n) (Iw : Set (AdelicSymplecticBasics.Pl L)) (d s N₁ : ℕ) (Wm : levelArithmeticSubgroup l J' →* Matrix (Fin d) (Fin d) (OE E))
  (I : Ideal (PS E hA)) (V₂ : ProfiniteCoefficientModule (PS E hA) T.P.Δ) (b : ℕ → ℕ) (g : ∀ n, MvPolynomial (Y n).I (OE E))
  (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (z₀ : (∀ n, 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) →+* Ql l),
  FiniteDimensional ℚ_[l] E → 0 < Rank.r → IsHyperspecialOutsideLevel l J' S → (J' = J ∨ J' = hyperspecialAtResidueCharLevel l J) → GeneralLinearGlobalData 𝒬b J ixb → HasAuxiliaryCochainPackage T 𝒬b ιb →
  (∀ a, W.η a ∈ maximalIdeal (PS E hA)) →
  (∀ n, TwOf (Y n) (Q n) Iw ∧ (Y n).w = Λ.w n ∧ HEq (Y n).ϖ (Λ.π n) ∧ HEq (Y n).u (Λ.u n) ∧
    (∀ a, ixb n (ιx n a) = (((Y n).inj a).1.1, ((Y n).inj a).2.val + 1, true)) ∧
    ∀ f ∈ (Ideal.span {rename Sum.inl (g n)} * ∏ i, 𝔍 n i) ^ N₁, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ (arithmeticSubgroupEmbedding l J') Wm (IntegersModPrimePow E (b n)) j f) →
  Tendsto b (U : Filter ℕ) atTop → IsReducedLattice T I Wm V₂ → KillsPatchedAnnihilator T V₂ z₀ →
  (∀ o : OE E, z₀ (fun n => W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) = o) →
  ∃ (zz : (∀ n, (Y n).PP) →+* Ql l) (Rel : ∀ n, Subring ((Y n).PP × 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)),
    (∀ f r, (∀ n, (f n, r n) ∈ Rel n) → zz f = z₀ r) ∧
    (∀ n (o : OE E), (C (MvPowerSeries.C o), W.Pk.𝒟.s n (algebraMap (OE E) (PS E hA) o)) ∈ Rel n) ∧
    (∀ n i, (C (etaVariable E i), W.Pk.𝒟.s n (W.η i)) ∈ Rel n) ∧
    (∀ n y a, ιx n y = ιb n a → (X (Sum.inl y), 𝒬.tW _ n (X a)) ∈ Rel n) ∧
    (∀ n (v : Fin q × Fin Rank.r) x, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) x → (X (Sum.inr v), x) ∈ Rel n) ∧
    (zz (fun n => (Y n).up (g n)) ≠ 0 →
      (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → zz f = 0) ∧ ∃ i, TorPt Y U (fun n => 𝔍 n i) zz)
def Asm : Prop := FrInf → IntegersUltrafilterCompact → PowerSeriesGenerated → SupportPointLimit → DlpEx → WtLat → KillingIwahoriToHyperspecial → KillingIwahoriToIwahori → TorsionPointAllOperators →
  T.IwahoriHyperspecialComparison → T.BigTw → T.TorHs → NormFunctor.C.GalStepE → T.StdExt → T.StdLat → NormFunctor.TopFin → T.AutDatEx
end CharpolyCoefficientIndex
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅)
open FramedDeformation (GlobalLiftingData)

noncomputable section
namespace ChangeOfWeight

def piConstPolynomial (O : Type) [CommRing O] (I : ℕ → Type) : O →+* ∀ n, MvPolynomial (I n) O := RingHom.pi fun _ => C
def upP {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ)
    {PP R : ℕ → Type} [∀ n, CommRing (PP n)] [∀ n, CommRing (R n)] (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
    (β : ∀ n, PP n →+* R n) : (∀ n, PP n) →+* 𝔇.Tr p :=
  (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp
    (RingHom.pi fun n => (((φ n).toRingHom.comp C).comp (β n)).comp (Pi.evalRingHom PP n))
def RedBy {A Δ : Type} [CommRing A] [Monoid Δ] (𝔞 : Ideal A) (V M₀ : ProfiniteCoefficientModule A Δ) : Prop :=
  ∃ g : V.X →ₗ[A] M₀.X, Function.Surjective g ∧ LinearMap.ker g = 𝔞 • ⊤ ∧ ∀ δ v, g (V.act δ v) = M₀.act δ (g v)

namespace T
def CmpOf : Prop := PatchedFibreOccurrence → PlainLimitFinite → ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m q d hA : ℕ)
  [IsLocalRing (PS E hA)] [IsNoetherianRing (PS E hA)] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U) (𝒬 : GlobalLevelData Λ m (GLa L m))
  (J : LvJ L m) (S : Finset (AdelicSymplecticBasics.Pl L)) (ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool) (η : Fin q → PS E hA)
  (Pk : CochainPackage 𝒬 (maximalIdeal (PS E hA)) (GLq L m) (AdelicGLBiSet L m) η (cStd (OE E) q m))
  (𝒢 Δ Tp : Type) [Group 𝒢] [Monoid Δ] [One Tp] (jp : GLa L m →* 𝒢) (P : HeckeMonoidDatum (GLq L m) 𝒢 Tp) (e : P.Δ ≃* Δ)
  (𝔇 : PatchedFunctor (PS E hA) Δ Tp U) (φ : ∀ n, MvPolynomial Tp (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) ≃+* 𝔇.H n) ε
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (f : PS E hA →ₐ[OE E] OE E) (V : ProfiniteCoefficientModule (PS E hA) Δ)
  (eV : V.X ≃+ (Fin d → OE E)) (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (β : ∀ n, MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E) →+* 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)
  (dn : ∀ n, 𝒬.I n ⊕ Fin q × Fin m → IxS m S) (𝒦 : DeltaFunctor (𝔇.Tr l) (ProfiniteCoefficientModule (PS E hA) Δ)),
  FiniteDimensional ℚ_[l] E → 0 < m → (U : Filter ℕ) ≤ atTop → IsHyperspecialOutsideLevel l J S → GeneralLinearGlobalData 𝒬 J ix → GeneralLinearAtP l jp J P →
  IsPatchedFunctor (Y := GLLines L m) Pk.𝒟 P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp e 𝔇 φ ε → IsSys a₀ (sphericalHeckeMultiset m S) → (∀ D ≥ m ^ 2 * Module.finrank ℚ L,
    FinAt E (arithmeticSubgroupEmbedding l J) W (levelAwayFromPrime l J) D) →
  (∀ a, f (η a) = 0) → (∀ x v, eV (x • v) = f x • eV v) → (∀ i, V.F i = maximalIdeal (PS E hA) ^ i • ⊤) →
  (∀ (γ : levelArithmeticSubgroup l J) (h : jp (rationalToAdelicGL₅ L m γ) ∈ P.Δ) x, eV (V.act (e ⟨_, h⟩) x) = (W γ).mulVec (eV x)) →
  (∀ n, (∀ o, InvariantRing.val _ _ (β n (C o)) = 𝒬.o _ n (algebraMap (OE E) (PS E hA) o)) ∧
    (∀ a, β n (X (Sum.inl a)) = 𝒬.tW _ n (X a) ∧
      ix n a = ((dn n (Sum.inl a)).1.1, (dn n (Sum.inl a)).2.val + 1, true)) ∧
    ∀ v : Fin q × Fin m, 𝒬.IsElementarySymmetricInvariant _ n v.1 (v.2.val + 1) (β n (X (Sum.inr v))) ∧
      (dn n (Sum.inr v)).1.1 = Λ.w n v.1 ∧ (dn n (Sum.inr v)).2 = v.2) →
  Finite (PS E hA ⧸ maximalIdeal (PS E hA)) → IsAdicComplete (maximalIdeal (PS E hA)) (PS E hA) → IsAnchoredToPlainComplexes 𝔇 l 𝒦 →
  KillerComparison 𝒦 V ((𝔇.alg l).comp (algebraMap (OE E) (PS E hA))) a₀ (arithmeticSubgroupEmbedding l J) W U
    (fun n => MvPolynomial (𝒬.I n ⊕ Fin q × Fin m) (OE E)) (fun n => (rename (dn n)).toRingHom)
    (piConstPolynomial (OE E) fun n => 𝒬.I n ⊕ Fin q × Fin m) (upP 𝔇 l φ β)
def CmpFib : Prop := PhFin → CoefficientFiniteIdeal → Fin0 → PlainLimitFinite → AnchoredAnnihilation →
  ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type} [CommRing A]
  [IsLocalRing A] [IsNoetherianRing A] [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp)
  (aug : F.S.R →ₐ[OE E] OE E) (M₀ : ProfiniteCoefficientModule A Δ) {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (PP : ℕ → Type) [∀ n, CommRing (PP n)]
  (β : ∀ n, PP n →+* MvPolynomial I₀ (OE E)) (σ : OE E →+* ∀ n, PP n) (Ψ : (∀ n, PP n) →+* F.𝒜.𝔇.Tr l),
  IsAnchoredToPlainComplexes F.𝒜.𝔇 l F.𝒜.𝒦 → (∀ a b c, ProfiniteCoefficientModule.ShortExactExists a b c → F.𝒜.𝒦.Ses a b c) →
  Finite (A ⧸ maximalIdeal A) → IsAdicComplete (maximalIdeal A) A → Module.Finite A F.V.X →
  (∀ a : A, ∃ s : F.S.R, ∀ v : F.V.X, (a - F.sA s) • v = 0) →
  RedBy ((RingHom.ker aug).map F.sA) F.V M₀ → (∀ i, M₀.F i = maximalIdeal A ^ i • ⊤) →
  KillerComparison F.𝒜.𝒦 M₀ ((F.𝒜.𝔇.alg l).comp (algebraMap (OE E) A)) a₀ ι W U PP β σ Ψ →
  (∃ I₀, IsFiniteKilledBy F.𝒜.𝒦 I₀ (F.Phi (maximalIdeal A) (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug))) ∧ QuotientIntegralAwayFrom F.ιS I₀ l) ∧
  (∀ s ∈ RingHom.ker aug, Kills F.𝒜.𝒦 (F.ιS s) (F.Phi (maximalIdeal A) (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug)))) ∧
  KillerComparison F.𝒜.𝒦 (F.Phi (maximalIdeal A) (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug)))
    (F.ιS.comp (algebraMap (OE E) F.S.R)) a₀ ι W U PP β σ Ψ
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D in
def StdRed : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type) [CommRing A] [IsLocalRing A]
  [Algebra O A] (I 𝔞 : Ideal A) (V M₀ : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (n : ℕ), Nonempty (Module.Basis (Fin n) O (classicalSpace lam s Finset.univ)) →
  hL.IsStd lam hlam I V → hL.IsStd lam hlam (I ⊔ 𝔞) M₀ → RedBy 𝔞 V M₀
open ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D in
def StdPhi : Prop := ∀ (F : Type) [Field F] (O : Subring F) [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (ϖ : O)
  (hL : LocalHypotheses₂ L s ϖ) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e)) (A : Type) [CommRing A] [IsLocalRing A]
  [Algebra O A] (I : Ideal A) (V : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (n : ℕ) (S : Type) [CommRing S] (sA : S →+* A),
  Nonempty (Module.Basis (Fin n) O (classicalSpace lam s Finset.univ)) → hL.IsStd lam hlam I V →
  Function.Bijective ((Ideal.Quotient.mk I).comp sA) →
  Module.Finite A V.X ∧ (∀ a : A, ∃ x : S, ∀ v : V.X, (a - sA x) • v = 0) ∧
    (letI := sA.toAlgebra; Module.Flat S (KillingAfterLocalization.RestrictedScalarsCarrier S V))
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace T
def LinearPointsDense : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (S : CompleteNoetherianLocalAlgebra E) (T : Type) [CommRing T] (s : S.R →+* T)
  (I P : Ideal T) (f : T), FiniteDimensional ℚ_[l] E → P.IsPrime → I ≤ P → IsUnit (l : T) → QuotientIntegralAwayFrom s I l → f ∉ P →
  ∃ z : T →+* Ql l, P ≤ RingHom.ker z ∧ z f ≠ 0 ∧ ∀ o : OE E, z (s (algebraMap (OE E) S.R o)) = (o : Ql l)
def PatchedNakayama : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ Tp : Type)
  [Monoid Δ] [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V V₀ : ProfiniteCoefficientModule A Δ) (q : ℕ)
  (η : Fin q → A) (z₀ : (∀ n, 𝔇.H n) →+* Ql p),
  Finite (A ⧸ maximalIdeal A) → IsAdicComplete (maximalIdeal A) A → 𝔇.I = maximalIdeal A → IsAnchoredToPlainComplexes 𝔇 p 𝒦 →
  (∀ a c d, ProfiniteCoefficientModule.ShortExactExists a c d → 𝒦.Ses a c d) → (∀ (x : A) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → 𝒦.SesX (𝔇.alg p x) a c) →
  Module.Finite A V.X → (∀ i, V.F i = maximalIdeal A ^ i • ⊤) → (∀ i, V₀.F i = maximalIdeal A ^ i • ⊤) →
  RingTheory.Sequence.IsWeaklyRegular V.X (List.ofFn η) → RedBy (Ideal.span (Set.range η)) V V₀ →
  𝔇.PatchedCohomologyAnnihilator₂ V ≤ RingHom.ker z₀ → (∀ i, z₀ (fun n => 𝔇.s n (η i)) = 0) →
  ∃ z : 𝔇.Tr p →+* Ql p, (∀ f, z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) f) = z₀ f) ∧
    ∃ j, lgP (RingHom.ker z) (𝒦.K j V₀) ≠ 0
end T
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring

theorem not_dvd_absNorm_of_not_mem {L : Fld} [NumberField L] {l : ℕ} [Fact l.Prime] (w : AdelicSymplecticBasics.Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) :
    ¬ l ∣ Ideal.absNorm w.asIdeal := by
  intro hd
  apply hw
  show (l : 𝓞 L) ∈ w.asIdeal
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have hc : l ∣ Nat.card (𝓞 L ⧸ w.asIdeal) := by
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ w.asIdeal) l hc
  have hx0 : x ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hx; exact (Fact.out : l.Prime).one_lt.ne hx
  have h1 : (l : 𝓞 L ⧸ w.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have h2 : (l : 𝓞 L ⧸ w.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right hx0
  rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2

theorem unit_norm {L F : Fld} [NumberField L] [NumberField F] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ}
    {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {E : Cf l} {hA : ℕ} (J : Ideal (PS E hA)) (n : ℕ)
    (w : AdelicSymplecticBasics.Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : 𝒬.WeylInvariantLevelRing J n) := by
  have h := (TameTaylorWilesSystems.UnitaryFormTowers.card_unit E (not_dvd_absNorm_of_not_mem w hw)).map
    ((𝒬.tW J n).comp (MvPolynomial.C.comp ((Ideal.Quotient.mk _).comp (algebraMap (OE E) (PS E hA)))))
  simpa using h

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open Classicality IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring

theorem unit_mul_generator_mem_and_inv_mem {R : Type} [CommRing R] (T : Subring R) (Sr : Set R) (hS : Sr ⊆ T)
    (hI : {y | ∃ x ∈ Sr, x * y = 1} ⊆ T) {c c' t : R} (hc : c ∈ T) (hc' : c' ∈ T) (hcc : c * c' = 1) (ht : t ∈ Sr) :
    c * t ∈ T ∧ ∀ y, c * t * y = 1 → y ∈ T := by
  refine ⟨T.mul_mem hc (hS ht), fun y hy => ?_⟩
  have h1 : c * y ∈ T := hI ⟨t, ht, by rw [← hy]; ring⟩
  have : y = c' * (c * y) := by rw [← mul_assoc, mul_comm c' c, hcc, one_mul]
  rw [this]; exact T.mul_mem hc' h1

theorem inv_nil {R : Type} [CommRing R] (T : Subring R) {x y : R} (k : ℕ) (hx : x ^ k = 0) (hxy : x * y = 1) : y ∈ T := by
  have h : (1 : R) = 0 := by rw [← one_pow k, ← hxy, mul_pow, hx, zero_mul]
  have : y = 0 := by rw [← mul_one y, h, mul_zero]
  rw [this]; exact T.zero_mem

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {O : Type} [CommRing O] [Algebra O A] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem tw_s (Pk : CochainPackage 𝒬 J Γ Z η c) (n : ℕ) (a : A) :
    𝒬.tW J n (MvPolynomial.C (Ideal.Quotient.mk (J ^ Λ.κ n) a)) = Pk.𝒟.s n a := by
  apply Subtype.ext
  have h1 := Pk.hD.hs n a
  rw [Pk.hE.s, Pk.hC.s] at h1
  exact h1.symm

theorem s_inv [IsLocalRing A] (Pk : CochainPackage 𝒬 (maximalIdeal A) Γ Z η c) (n : ℕ) (T : Subring (𝒬.WeylInvariantLevelRing (maximalIdeal A) n))
    (hs : ∀ a, Pk.𝒟.s n a ∈ T) (a : A) (y : 𝒬.WeylInvariantLevelRing (maximalIdeal A) n)
    (hy : 𝒬.tW _ n (MvPolynomial.C (Ideal.Quotient.mk (maximalIdeal A ^ Λ.κ n) a)) * y = 1) : y ∈ T := by
  rw [tw_s Pk] at hy
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have : y = Pk.𝒟.s n (u⁻¹ : Aˣ) := by
      have e : Pk.𝒟.s n (u : A) * Pk.𝒟.s n (u⁻¹ : Aˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      calc y = Pk.𝒟.s n (u⁻¹ : Aˣ) * (Pk.𝒟.s n (u : A) * y) := by rw [← mul_assoc, mul_comm _ (Pk.𝒟.s n (u : A)), e, one_mul]
        _ = _ := by rw [hy, mul_one]
    rw [this]; exact hs _
  · have hm : a ∈ maximalIdeal A := (mem_maximalIdeal a).2 ha
    refine inv_nil T (x := Pk.𝒟.s n a) (Λ.κ n) ?_ hy
    rw [← tw_s Pk, ← map_pow, ← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hm _),
      map_zero, map_zero]
end

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : NormFunctor.LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem neg_one_mem {R : Type} [CommRing R] (T : Subring R) (k : ℕ) : ((-1 : R) ^ k) ∈ T :=
  T.pow_mem (T.neg_mem T.one_mem) k

theorem neg_one_sq {R : Type} [CommRing R] (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]; simp

theorem unit_A (w : AdelicSymplecticBasics.Pl L) (hw : w ∉ UnitaryTraceFormula.ovP L l) : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : PS E hA) := by
  simpa using (TameTaylorWilesSystems.UnitaryFormTowers.card_unit E (not_dvd_absNorm_of_not_mem w hw)).map (algebraMap (OE E) (PS E hA))

theorem op_form (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (Dn : ℕ → Set G)
    (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (n : ℕ)
    (T : Subring (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n)) (hsT : ∀ a, W.Pk.𝒟.s n a ∈ T)
    (hG : GeneralLinearGlobalData 𝒬 J ix) (hinj : Function.Injective (ix n)) (hix : ∀ a, (ix n a).2.2 = true ∧ 0 < (ix n a).2.1)
    (hH : ∀ a, ∃ γ ∈ Dn n, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ)) (i : 𝒬.I n) :
    ∃ c c' t, c ∈ T ∧ c' ∈ T ∧ c * c' = 1 ∧ (∃ γ ∈ Dn n, ∃ e < Rank.r, t = thn n γ e) ∧
      𝒬.tW _ n (MvPolynomial.X i) = c * t := by
  obtain ⟨γ, hγ, -, a', ha', hx, -, -⟩ := hH i
  have hk := (hG.ops n i).2.2.2.1
  obtain ⟨hb, hpos⟩ := hix i
  let k : Fin Rank.r := ⟨(ix n i).2.1 - 1, by omega⟩
  have hai : a' k = i := hinj (by
    rw [ha' k]
    ext
    · rfl
    · show (ix n i).2.1 - 1 + 1 = (ix n i).2.1; omega
    · exact hb.symm)
  obtain ⟨u, hu⟩ := unit_A (E := E) (hA := hA) (ix n i).1 (hG.ops n i).1
  have hN : W.Pk.𝒟.s n (u⁻¹ : (PS E hA)ˣ) * (Ideal.absNorm (ix n i).1.asIdeal : 𝒬.WeylInvariantLevelRing _ n) = 1 := by
    rw [← map_natCast (W.Pk.𝒟.s n), ← hu, ← map_mul, Units.inv_mul, map_one]
  have hN' : W.Pk.𝒟.s n (u⁻¹ : (PS E hA)ˣ) * W.Pk.𝒟.s n (u : PS E hA) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  set p := (k.val + 1) * k.val / 2
  refine ⟨(-1) ^ (k.val + 1) * W.Pk.𝒟.s n (u⁻¹ : (PS E hA)ˣ) ^ p, (-1) ^ (k.val + 1) * W.Pk.𝒟.s n (u : PS E hA) ^ p,
    thn n γ (Rank.r - (k.val + 1)), T.mul_mem (neg_one_mem T _) (T.pow_mem (hsT _) _),
    T.mul_mem (neg_one_mem T _) (T.pow_mem (hsT _) _), ?_, ⟨γ, hγ, _, by omega, rfl⟩, ?_⟩
  · calc _ = ((-1) ^ (k.val + 1) * (-1) ^ (k.val + 1)) * (W.Pk.𝒟.s n (u⁻¹ : (PS E hA)ˣ) * W.Pk.𝒟.s n (u : PS E hA)) ^ p := by ring
      _ = 1 := by rw [neg_one_sq, hN', one_pow, one_mul]
  · rw [hx k, hai]
    calc _ = ((-1) ^ (k.val + 1) * (-1) ^ (k.val + 1)) * (W.Pk.𝒟.s n (u⁻¹ : (PS E hA)ˣ) * (Ideal.absNorm (ix n i).1.asIdeal : 𝒬.WeylInvariantLevelRing _ n)) ^ p *
          𝒬.tW _ n (MvPolynomial.X i) := by rw [neg_one_sq, hN, one_pow, one_mul, one_mul]
      _ = _ := by ring

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : NormFunctor.LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem esymm_eq_one_or_sign_mul_heckeCoeff (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G) (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (n : ℕ)
    (hE : ∀ i, ((Q n).φ i)⁻¹ ∈ Dn n ∧ ∀ k : Fin Rank.r,
      𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1))))
    (i : Fin q) (k : ℕ) (hk : k ≤ Rank.r) (y : 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (hy : 𝒬.IsElementarySymmetricInvariant _ n i k y) :
    y = 1 ∨ ∃ e : ℕ, ∃ γ ∈ Dn n, ∃ e' < Rank.r, y = (-1) ^ e * thn n γ e' := by
  rcases k with _ | k
  · left
    have h0 : InvariantRing.val _ _ y = 1 := by
      unfold GlobalLevelData.IsElementarySymmetricInvariant at hy; rw [hy]; simp [NormFunctor.elementarySymmetricValue]
    exact Subtype.ext h0
  · right
    have h2 := (hE i).2 ⟨k, by omega⟩
    unfold GlobalLevelData.IsElementarySymmetricInvariant at hy h2
    refine ⟨k + 1, _, (hE i).1, Rank.r - (k + 1), by omega, ?_⟩
    apply Subtype.ext
    exact hy.trans h2.symm

theorem gen_rw (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (Dn : ℕ → Set G)
    (thn : ∀ n, G → ℕ → 𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) (n : ℕ)
    (hG : GeneralLinearGlobalData 𝒬 J ix) (hinj : Function.Injective (ix n)) (hix : ∀ a, (ix n a).2.2 = true ∧ 0 < (ix n a).2.1)
    (hH : ∀ a, ∃ γ ∈ Dn n, FrI (ix n a).1 γ ∧ HkP ix n (ix n a).1 (thn n γ))
    (hE : ∀ i, ((Q n).φ i)⁻¹ ∈ Dn n ∧ ∀ k : Fin Rank.r,
      𝒬.IsElementarySymmetricInvariant _ n i (k.val + 1) ((-1) ^ (k.val + 1) * thn n ((Q n).φ i)⁻¹ (Rank.r - (k.val + 1)))) :
    let Sr : Set (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) := {x | ∃ γ ∈ Dn n, ∃ e < Rank.r, x = thn n γ e}
    let S : Set (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hA)) n) :=
      Set.range (𝒬.tW (maximalIdeal (PS E hA)) n ∘ MvPolynomial.C ∘ Ideal.Quotient.mk (maximalIdeal (PS E hA) ^ Λ.κ n)) ∪
      Set.range (fun i => 𝒬.tW (maximalIdeal (PS E hA)) n (MvPolynomial.X i)) ∪
      {y | ∃ i k, k ≤ Rank.r ∧ 𝒬.IsElementarySymmetricInvariant (maximalIdeal (PS E hA)) n i k y}
    Subring.closure (S ∪ {y | ∃ x ∈ S, x * y = 1}) ≤
      Subring.closure (Set.range (W.Pk.𝒟.s n) ∪ Sr ∪ {y | ∃ x ∈ Sr, x * y = 1}) := by
  intro Sr S
  set T := Subring.closure (Set.range (W.Pk.𝒟.s n) ∪ Sr ∪ {y | ∃ x ∈ Sr, x * y = 1})
  have hsT : ∀ a, W.Pk.𝒟.s n a ∈ T := fun a => Subring.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
  have hS : Sr ⊆ T := fun x hx => Subring.subset_closure (Or.inl (Or.inr hx))
  have hI : {y | ∃ x ∈ Sr, x * y = 1} ⊆ T := fun y hy => Subring.subset_closure (Or.inr hy)
  have key : ∀ x ∈ S, x ∈ T ∧ ∀ y, x * y = 1 → y ∈ T := by
    rintro x ((⟨a, rfl⟩ | ⟨i, rfl⟩) | ⟨i, k, hk, hy⟩)
    · refine ⟨?_, fun y hy => s_inv W.Pk n T hsT a y hy⟩
      show 𝒬.tW _ n (MvPolynomial.C (Ideal.Quotient.mk _ a)) ∈ T
      rw [tw_s W.Pk]; exact hsT a
    · obtain ⟨c, c', t, hc, hc', hcc, ht, e⟩ := op_form W ix Dn thn n T hsT hG hinj hix hH i
      show 𝒬.tW _ n (MvPolynomial.X i) ∈ T ∧ ∀ y, 𝒬.tW _ n (MvPolynomial.X i) * y = 1 → y ∈ T
      rw [e]; exact unit_mul_generator_mem_and_inv_mem T Sr hS hI hc hc' hcc ht
    · rcases esymm_eq_one_or_sign_mul_heckeCoeff Q Dn thn n hE i k hk x hy with rfl | ⟨e, γ, hγ, e', he', rfl⟩
      · exact ⟨T.one_mem, fun y h => by rw [one_mul] at h; rw [h]; exact T.one_mem⟩
      · exact unit_mul_generator_mem_and_inv_mem T Sr hS hI (neg_one_mem T e) (neg_one_mem T e) (neg_one_sq e) ⟨γ, hγ, e', he', rfl⟩
  rw [Subring.closure_le]
  rintro y (hy | ⟨x, hx, hxy⟩)
  · exact (key y hy).1
  · exact (key x hx).2 y hxy

end ActionThroughSubring
end ChangeOfWeight
end
end
section

open scoped Classical
open Classicality CategoryTheory

noncomputable section
namespace ChangeOfWeight
namespace ActionThroughSubring

theorem smul_C_eq {A R Γ 𝒢 σ Y : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
    (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (r x : R)
    (h : ∀ v : (F.obj (ModuleCat.of A M.X)).V, r • v = x • v) (j : ℕ) (w : (cyC 𝒜 ℬ (indRep P F M)).X j) :
    (MvPolynomial.C r : MvPolynomial σ R) • w = (MvPolynomial.C x : MvPolynomial σ R) • w := by
  apply Subtype.ext
  funext y
  show (MvPolynomial.C r : MvPolynomial σ R) • w.1 y = (MvPolynomial.C x : MvPolynomial σ R) • w.1 y
  apply Subtype.ext
  funext g
  show (indA P F M (MvPolynomial.C r) (w.1 y)).1 g = (indA P F M (MvPolynomial.C x) (w.1 y)).1 g
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  exact h _

end ActionThroughSubring
end ChangeOfWeight
end
end
