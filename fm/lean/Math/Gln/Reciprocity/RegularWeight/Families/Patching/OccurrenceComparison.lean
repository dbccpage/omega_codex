import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PolydiscDifferentialForms
import Gln.Reciprocity.RegularWeight.Families.Patching.AnnihilatorPullback
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial Topology
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ prodGL)
open FramedDeformation (TaylorWilesPrimes CyclotomicTowerGroup GlobalLiftingData)
open NormFunctor

noncomputable section
namespace ChangeOfWeight

def KillerComparison {l : ℕ} [Fact l.Prime] {E : Cf l} {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (M : Ob)
    (o : OE E →+* T) {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
    (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
    (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (U : Ultrafilter ℕ) (PP : ℕ → Type) [∀ n, CommRing (PP n)]
    (β : ∀ n, PP n →+* MvPolynomial I₀ (OE E)) (σ : OE E →+* ∀ n, PP n) (Ψ : (∀ n, PP n) →+* T) : Prop :=
  (∀ c n, β n (σ c n) = C c) ∧ (∀ c, Kills 𝒦 (Ψ (σ c) - o c) M) ∧
  (∀ j (b : ∀ n, PP n), (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (β n (b n))) →
    ∀ v : 𝒦.K j M, Ψ b • v = 0) ∧
  ∀ j (b : ∀ n, PP n), (∀ v : 𝒦.K j M, Ψ b • v = 0) → ∃ N : ℕ, ∀ r, ∀ᶠ n in (U : Filter ℕ),
    AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((l : MvPolynomial I₀ (OE E)) ^ N * β n (b n))

namespace T
def SupportToBaseSystem : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (M : Ob)
  (o : OE E →+* T) {𝒢 Γ I₀ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ}
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)) (U : Ultrafilter ℕ) (PP : ℕ → Type) [∀ n, CommRing (PP n)]
  (β : ∀ n, PP n →+* MvPolynomial I₀ (OE E)) (σ : OE E →+* ∀ n, PP n) (Ψ : (∀ n, PP n) →+* T) (D j : ℕ)
  (z : T →+* Ql l), FiniteDimensional ℚ_[l] E → FinAt E ι W K D → KillerComparison 𝒦 M o a₀ ι W U PP β σ Ψ →
  (∀ c, z (o c) = c) → lgP (RingHom.ker z) (𝒦.K j M) ≠ 0 →
  ∃ θ : MvPolynomial I₀ (OE E) →+* Ql l, (∀ c, θ (C c) = c) ∧ (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) ∧
    ∀ b t, (∀ᶠ n in (U : Filter ℕ), β n (b n) = t) → θ t = z (Ψ b)
def InitialPointOccurrence : Prop := NormFunctor.C.EigenclassOfCuspForm → AutomorphicCohomology.A2i → NormFunctor.TorsionSystemsToEigenclasses → NormFunctor.TopFin → NormFunctor.C.IrreducibleEigenclassIsCuspidal → AutomorphicCohomology.A2o → NormFunctor.GalAe →
  ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {A Δ Tp : Type} [CommRing A]
  [Algebra (OE E) A] [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A Δ Tp) (Φ : ModuleCat.{0} F.S.R → ProfiniteCoefficientModule A Δ)
  (aug : F.S.R →ₐ[OE E] OE E) (I₀ : Ideal (F.𝒜.𝔇.Tr l))
  (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (π' : Cusp L (Fin m))
  (J : LvJ L m) (S : Finset (Pl L)) (R' : Rep m (Ol l)) (E₀ L₁ : Fld) (c d : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρC : Representation ℂ (GLq L m) V) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
  (a₀ : (Level.triv (OE E) (levelAwayFromPrime l J)).Act (MvPolynomial (IxS m S) (OE E)))
  (aC : (Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS m S) ℂ)) (PP : ℕ → Type) [∀ n, CommRing (PP n)]
  (β : ∀ n, PP n →+* MvPolynomial (IxS m S) (OE E)) (σ : OE E →+* ∀ n, PP n) (Ψ : (∀ n, PP n) →+* F.𝒜.𝔇.Tr l)
  (hm : 0 < m), FiniteDimensional ℚ_[l] E → SeedAt ι wt π' J S R' → AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W →
  IsSys a₀ (sphericalHeckeMultiset m S) → IsSys aC (sphericalHeckeMultiset m S) → (∀ x : IxS m S, AutomorphicCohomology.ActsAsSphericalHeckeOperator aC x.1.1 (x.2.val + 1) (X x)) →
  IsCyclotomicCongruenceField l m c L E₀ L₁ → (∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E) →
  Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  IsFiniteKilledBy F.𝒜.𝒦 I₀ (Φ (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug))) → QuotientIntegralAwayFrom F.ιS I₀ l →
  (∀ s ∈ RingHom.ker aug, Kills F.𝒜.𝒦 (F.ιS s) (Φ (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug)))) →
  KillerComparison F.𝒜.𝒦 (Φ (ModuleCat.of F.S.R (F.S.R ⧸ RingHom.ker aug))) (F.ιS.comp (algebraMap (OE E) F.S.R)) a₀ (arithmeticSubgroupEmbedding l J) W U
    PP β σ Ψ →
  (∀ w ∈ heckeComparisonPlaces₂ l c E₀ L, ∀ hw : w ∉ S, ∃ b : ∀ n, PP n, ∀ᶠ n in (U : Filter ℕ), β n (b n) = X (⟨w, hw⟩, ⟨0, hm⟩)) →
  ∃ θ' : IxS m S → OE E, (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) ∧ ∃ z : F.𝒜.𝔇.Tr l →+* Ql l,
    F.OccursInFibreSupport Φ (RingHom.ker aug) (AutomorphicCohomology.cohomologyBottomDegree L m) (AutomorphicCohomology.lz L m) z ∧ (∀ s, z (F.ιS s) = (aug s : Ql l)) ∧
    ∀ b : ∀ n, PP n, Tendsto (fun n => ((aeval θ' (β n (b n)) : OE E) : Ql l)) (U : Filter ℕ) (𝓝 (z (Ψ b)))
end T
end ChangeOfWeight
end
end
section

open EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp : Type} [CommRing A] [Monoid Δ] [One Tp] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ)
  (m : ℕ) {Pl : Type} (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))
  (v : Pl)

open Classical in
def singlePlaceKernel (b : GL (Fin m) (K v) → A) : 𝒢 → A := fun g =>
  if ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m then b (ω g v) else 0

def singlePlaceShiftElement [DecidableEq Pl] : 𝒢 := ω.symm (Pi.mulSingle v (uniformizerCocharacter (L v) m m))

open Classical in
def kS [DecidableEq Pl] (b : GL (Fin m) (K v) → A) : ℕ :=
  if h : ∃ k, ∀ g, singlePlaceKernel m K L ω v b g ≠ 0 → singlePlaceShiftElement m K L ω v ^ k * g ∈ Mi then Nat.find h else 0

theorem p_H0 (n : ℕ) : ((p : ℕ) : ∀ n, 𝔇.H n) n ∈ 𝔇.H0 n := by
  rw [show ((p : ℕ) : ∀ n, 𝔇.H n) n = 𝔇.s n (p : A) by simp]
  exact 𝔇.s0 n _

def opB [DecidableEq Pl] (b : GL (Fin m) (K v) → A) : LocalizedLimitCohomology p 𝔇 V j →+ LocalizedLimitCohomology p 𝔇 V j :=
  awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n)
    (hkL 𝔇 gI V Mi ac hac (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ kS Mi m K L ω v b) j)
    (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇))

open Classical in
def invertPrimeNumerator (N : ℕ) (y : Ap A p) : A :=
  if y = 0 then 0 else if h : ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * y then h.choose else 0

open Classical in
def commonDenomExponent (f : GL (Fin m) (K v) → Ap A p) : ℕ :=
  if h : ∃ N, ∀ x, ∃ a : A, algebraMap A (Ap A p) a = ((p : ℕ) : Ap A p) ^ N * f x then Nat.find h else 0

def scale₃ [DecidableEq Pl] (ci : Ap A p) (f : GL (Fin m) (K v) → Ap A p) : Ap A p :=
  ci ^ kS Mi m K L ω v (fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x)) *
    (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ commonDenomExponent p m K v f

def additiveKernelOperator [DecidableEq Pl] (ci : Ap A p) (f : GL (Fin m) (K v) → Ap A p) : LocalizedLimitCohomology p 𝔇 V j →+ LocalizedLimitCohomology p 𝔇 V j :=
  (DistribMulAction.toAddMonoidHom (LocalizedLimitCohomology p 𝔇 V j) (apM p (𝔇.alg p) (alg_p_unit p 𝔇) (scale₃ p Mi m K L ω v ci f))).comp
    (opB p 𝔇 gI V Mi ac hac j m K L ω v fun x => invertPrimeNumerator p (commonDenomExponent p m K v f) (f x))

open Classical in
def placeKernelOperator₂ [DecidableEq Pl] (ci : Ap A p) (f : GL (Fin m) (K v) → Ap A p) :
    letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
    letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
    Module.End (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) :=
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  if h : GoodK (iwahoriSubgroup (L v) m) f ∧ ∀ (r : Ap A p) (y : LocalizedLimitCohomology p 𝔇 V j),
      additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f (apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • y) =
      apM p (𝔇.alg p) (alg_p_unit p 𝔇) r • additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f y then
    { toFun := additiveKernelOperator p 𝔇 gI V Mi ac hac j m K L ω v ci f
      map_add' := map_add _
      map_smul' := h.2 }
  else 0

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

def PaA : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ)
  (gI : 𝒢 ≃* 𝔇.Gp) (cv : Pl → A) (civ : Pl → Ap A p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ integralGL₂ (L v) m) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → ∀ (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i),
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x) →
  (∀ v, ∃ N : ℕ, cv v ∣ (p : A) ^ N) → (∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1) →
  (∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) → (∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  (∀ v, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) 1) = 1) ∧
  (∀ v f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L v) m) g →
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (f + g) = placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f + placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) g) ∧
  (∀ v (c : Ap A p) f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (c • f) x =
    apM p (𝔇.alg p) (alg_p_unit p 𝔇) c • placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f x) ∧
  (∀ v f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L v) m) g →
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (cosetKernelConvolution₂ (iwahoriSubgroup (L v) m) f g) = placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f * placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) g) ∧
  (∀ v, ∀ k ≤ m, ∀ x, placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (doubleCosetIndicator₃ (iwahoriSubgroup (L v) m) (uniformizerCocharacter (L v) m k)) x =
    (𝔇.alg p (nv (P.t (tU v k))) * 𝔇.utT p (tU v k)) • x) ∧
  (∀ v w, v ≠ w → ∀ f g, GoodK (iwahoriSubgroup (L v) m) f → GoodK (iwahoriSubgroup (L w) m) g →
    Commute (placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f) (placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω w (civ w) g)) ∧
  ∀ (r : ∀ n, R n) v f, GoodK (iwahoriSubgroup (L v) m) f → ∀ x,
    placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • x) =
      (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) • placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) f x

def PaB : Prop := ∀ (p : ℕ) [Fact p.Prime] (A Γ 𝒢 Δ Tp Δ' Tp' Y : Type) [CommRing A] [IsLocalRing A] [Group Γ] [Group 𝒢]
  [Monoid Δ] [One Tp] [Monoid Δ'] [One Tp'] [MulAction Γ Y] (U : Ultrafilter ℕ) (R : ℕ → Type) [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (P' : HeckeMonoidDatum Γ 𝒢 Tp') (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (e' : P'.Δ ≃* Δ')
  (𝔇 : PatchedFunctor A Δ Tp U) (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n) ε
  (𝔇' : PatchedFunctor A Δ' Tp' U) (φ' : ∀ n, MvPolynomial Tp' (R n) ≃+* 𝔇'.H n) ε'
  (m : ℕ) (Pl : Type) [Fintype Pl] [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (tU : Pl → ℕ → Tp) (Mi : Submonoid 𝒢)
  (V : ProfiniteCoefficientModule A Δ) (V' : ProfiniteCoefficientModule A Δ') (ev : V.X ≃ₗ[A] V'.X) (ac : Mi →* Module.End A V.X) (nv : P.Δ → A) (j : ℕ)
  (gI : 𝒢 ≃* 𝔇.Gp) (cv : Pl → A) (civ : Pl → Ap A p),
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → IsPatchedFunctor 𝒳 P' 𝒜 ℬ e' 𝔇' φ' ε' → P'.ι = P.ι → (p : A) ∈ IsLocalRing.maximalIdeal A →
  (∀ v, ∃ f, 0 < f ∧ (L v).q = p ^ f) →
  (∀ g, g ∈ P.K ↔ ∀ v, ω g v ∈ iwahoriSubgroup (L v) m) → (∀ g, g ∈ P'.K ↔ ∀ v, ω g v ∈ integralGL₂ (L v) m) →
  (∀ g, g ∈ P'.Δ ↔ g ∈ P'.K) → (∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) →
  (∀ v, ∀ k ≤ m, ω (P.t (tU v k)) = Pi.mulSingle v (uniformizerCocharacter (L v) m k)) →
  (∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) → ∀ (hacF : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i),
  (∀ (δ' : P'.Δ) (g : Mi), (δ' : 𝒢) = g → ∀ x, V'.act (e' δ') (ev x) = ev (ac g x)) →
  (∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x) →
  (∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') → nv 1 = 1 →
  (∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x) →
  (∀ v, ∃ N : ℕ, cv v ∣ (p : A) ^ N) → (∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1) →
  (∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) → (∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) →
  (∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (gI c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))) →
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  ∀ r : ∀ n, R n, (fun n => φ' n (MvPolynomial.C (r n))) ∈ 𝔇'.PatchedCohomologyAnnihilator₂ V' → ∀ x,
    (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) •
      (((Finset.univ : Finset Pl).toList.map fun v => placeKernelOperator₂ p 𝔇 gI V Mi ac hacF j m K L ω v (civ v) (maximalCompactIndicator (L v) m (Ap A p))).prod x) = 0

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem integral_diagonal {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (d : Fin m → Kˣ) (hd : ∀ a, ((d a : Kˣ) : K) ∈ L.O) :
    hasIntegralEntries₂ L m ((diagonalUnitGL m d : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
  show (Matrix.diagonal fun a => ((d a : Kˣ) : K)) a b ∈ L.O
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; exact hd a
  · exact L.O.zero_mem

theorem integral_lamD {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m k : ℕ) :
    hasIntegralEntries₂ L m ((uniformizerCocharacter L m k : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) :=
  integral_diagonal L m _ fun a => by
    split_ifs
    · exact L.ϖ_mem
    · exact L.O.one_mem

theorem integral_one_matrix₂ {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) :
    hasIntegralEntries₂ L m ((1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun a b => by
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs
  · exact L.O.one_mem
  · exact L.O.zero_mem

theorem singlePlaceShiftElement_mem {𝒢 : Type} [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)]
    (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (Mi : Submonoid 𝒢)
    (hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))) (v : Pl) :
    singlePlaceShiftElement m K L ω v ∈ Mi := by
  rw [hMi]
  intro w
  simp only [singlePlaceShiftElement, MulEquiv.apply_symm_apply]
  by_cases h : w = v
  · subst h; rw [Pi.mulSingle_eq_same]; exact integral_lamD _ _ _
  · rw [Pi.mulSingle_eq_of_ne h]; exact integral_one_matrix₂ _ _

theorem annihilatorPullback_of_parts (hA : PaA) (hB : PaB) : AnnihilatorPullbackStatement := by
  intro p _ A Γ 𝒢 Δ Tp Δ' Tp' Y _ _ _ _ _ _ _ _ _ U R _ 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl _ _ K _ L ω tU Mi
    V V' ev ac nv j hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 descentField1
  obtain ⟨gI, g1, g2, g3⟩ := hP.grp
  have hz : ∀ v, ∃ (c : A) (N : ℕ), c ∣ (p : A) ^ N ∧ ∀ x, ac ⟨_, singlePlaceShiftElement_mem m K L ω Mi hMi v⟩ x = c • x :=
    fun v => descentField1 v _ (by simp [singlePlaceShiftElement])
  choose cv N hN hcv using hz
  choose d hd using hN
  let civ : Pl → Ap A p := fun v => algebraMap A (Ap A p) (d v) * (IsLocalization.Away.invSelf ((p : ℕ) : A)) ^ N v
  have hci : ∀ v, algebraMap A (Ap A p) (cv v) * civ v = 1 := fun v => by
    simp only [civ]
    rw [← mul_assoc, ← map_mul, ← hd, map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  have hac0 : ∀ v (g : Mi), (g : 𝒢) = singlePlaceShiftElement m K L ω v → ∀ x, ac g x = cv v • x := fun v g hg x => by
    rw [← hcv v x]; congr; exact Subtype.ext hg
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := hA p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L ω tU
    Mi V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0
    (fun v => ⟨N v, d v, hd v⟩) hci g1 g2 g3
  have B := hB p A Γ 𝒢 Δ Tp Δ' Tp' Y U R 𝒳 P P' 𝒜 ℬ e e' 𝔇 φ ε 𝔇' φ' ε' m Pl K L ω tU
    Mi V V' ev ac nv j gI cv civ hP hP' hι hp hq hKi hKh hΔ hMi ht hF hacF hac' hacn hnvc hn1 hac0
    (fun v => ⟨N v, d v, hd v⟩) hci g1 g2 g3
  letI : AddCommGroup (LocalizedLimitCohomology p 𝔇 V j) := moduleAddCommGroup p 𝔇 V j
  letI : Module (Ap A p) (LocalizedLimitCohomology p 𝔇 V j) := Module.compHom _ (apM p (𝔇.alg p) (alg_p_unit p 𝔇))
  exact ⟨fun v => ⟨_, A1 v, A2 v, fun c f hf => LinearMap.ext (A3 v c f hf), A4 v⟩, A5, A6, A7, B⟩

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem lamD_self_mul_comm {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) (h : GL (Fin m) K) :
    uniformizerCocharacter L m m * h = h * uniformizerCocharacter L m m := by
  have e : uniformizerCocharacter L m m = diagonalUnitGL m fun _ => L.ϖ := by
    unfold uniformizerCocharacter; congr 1; funext i; rw [if_pos i.2]
  rw [e]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  show (Matrix.diagonal fun _ => ((L.ϖ : Kˣ) : K)) * _ = _ * Matrix.diagonal fun _ => ((L.ϖ : Kˣ) : K)
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem singlePlaceShiftElement_mul_comm {𝒢 : Type} [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)]
    (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl) (h : 𝒢) :
    singlePlaceShiftElement m K L ω v * h = h * singlePlaceShiftElement m K L ω v := by
  apply ω.injective
  rw [map_mul, map_mul]
  funext w
  simp only [singlePlaceShiftElement, MulEquiv.apply_symm_apply, Pi.mul_apply]
  by_cases hw : w = v
  · subst hw; rw [Pi.mulSingle_eq_same]; exact lamD_self_mul_comm _ _ _
  · rw [Pi.mulSingle_eq_of_ne hw, one_mul, mul_one]

theorem singlePlaceShiftElement_pow_mul_comm {𝒢 : Type} [Group 𝒢] (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)]
    (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl) (k : ℕ) (h : 𝒢) :
    singlePlaceShiftElement m K L ω v ^ k * h = h * singlePlaceShiftElement m K L ω v ^ k :=
  ((Commute.pow_left (singlePlaceShiftElement_mul_comm m K L ω v h) k)).eq

theorem iwahoriSubgroup_int {K : Type} [Field K] (L : DiscretelyValuedFieldData K) (m : ℕ) {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    hasIntegralEntries₂ L m (g : Matrix (Fin m) (Fin m) K) := hg.1.1

theorem kernelEndomorphism_equivariant {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢)
    (ac : Mi →* Module.End A V.X) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
    (g1 : ∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) (g2 : ∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) (hKM : ∀ g ∈ P.K, g ∈ Mi)
    (action_eq_on_level : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) ∈ P.K → (δ : 𝒢) = g → ∀ x, ac g x = V.act (e δ) x)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (κ : 𝒢 → A) (hκ : ∀ a ∈ P.K, ∀ c ∈ P.K, ∀ g, κ (a * g * c) = κ g)
    (zk : 𝒢) (hz : ∀ h, zk * h = h * zk) :
    ∀ k k' y, 𝔇.cls k = 1 → 𝔇.cls k' = 1 → quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk (𝔇.emb k * y * 𝔇.emb k') =
      ((Pk.finiteQuotientModule V W).act k).comp ((quotientHeckeKernel 𝔇 gI V Mi ac hW κ zk y).comp ((Pk.finiteQuotientModule V W).act k')) := by
  intro k k' y hk hk'
  have hK : ∀ k, 𝔇.cls k = 1 → ((e.symm k : P.Δ) : 𝒢) ∈ P.K ∧ 𝔇.emb k = gI (e.symm k) := fun k hk => by
    have e1 : 𝔇.emb k = gI (e.symm k) := by rw [← g1, e.apply_symm_apply]
    exact ⟨(g2 _).1 (e1 ▸ 𝔇.iwahori_emb_mem k hk), e1⟩
  obtain ⟨hδ, e1⟩ := hK k hk
  obtain ⟨hδ', e2⟩ := hK k' hk'
  set δ := e.symm k with hδd
  set δ' := e.symm k' with hδd'
  have hs : gI.symm (gI δ * y * gI δ') = δ * gI.symm y * δ' := by simp [map_mul]
  unfold quotientHeckeKernel
  rw [e1, e2, hs]
  set g := gI.symm y
  have eq1 : zk * ((δ : 𝒢) * g * δ') = δ * (zk * g) * δ' := by
    rw [← mul_assoc, ← mul_assoc, hz, mul_assoc (δ : 𝒢) zk g]
  by_cases hm : zk * g ∈ Mi
  · have hm' : zk * ((δ : 𝒢) * g * δ') ∈ Mi := eq1 ▸ Mi.mul_mem (Mi.mul_mem (hKM _ hδ) hm) (hKM _ hδ')
    rw [dif_pos hm', dif_pos hm, hκ _ hδ _ hδ' g]
    have hprod : (⟨_, hm'⟩ : Mi) = ⟨_, hKM _ hδ⟩ * ⟨_, hm⟩ * ⟨_, hKM _ hδ'⟩ := Subtype.ext eq1
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have a1 := action_eq_on_level δ ⟨_, hKM _ hδ⟩ hδ rfl
    have a2 := action_eq_on_level δ' ⟨_, hKM _ hδ'⟩ hδ' rfl
    rw [e.apply_symm_apply] at a1 a2
    show Submodule.Quotient.mk (κ g • ac ⟨_, hm'⟩ x) =
      Submodule.Quotient.mk (V.act k (κ g • ac ⟨_, hm⟩ (V.act k' x)))
    rw [hprod, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, a1, ← a2, map_smul]
  · have hm' : zk * ((δ : 𝒢) * g * δ') ∉ Mi := fun h => hm (by
      have : zk * g = (δ : 𝒢)⁻¹ * (zk * ((δ : 𝒢) * g * δ')) * (δ' : 𝒢)⁻¹ := by rw [eq1]; group
      rw [this]
      exact Mi.mul_mem (Mi.mul_mem (hKM _ (P.K.inv_mem hδ)) h) (hKM _ (P.K.inv_mem hδ')))
    rw [dif_neg hm', dif_neg hm]
    simp

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem kernelEndomorphism_support_finite {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢)
    (ac : Mi →* Module.End A V.X) (P : HeckeMonoidDatum Γ 𝒢 Tp) (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type)
    [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)
    (g2 : ∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (hD : IwahoriDoubleCosetFinite)
    (b : GL (Fin m) (K v) → A) (S : Finset (GL (Fin m) (K v)))
    (hS : ∀ x, b x ≠ 0 → ∃ s ∈ S, ∃ a ∈ iwahoriSubgroup (L v) m, ∃ c ∈ iwahoriSubgroup (L v) m, x = a * s * c)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (zk : 𝒢) :
    {x : 𝔇.Gp ⧸ 𝔇.IwG | quotientHeckeKernel 𝔇 gI V Mi ac hW (singlePlaceKernel m K L ω v b) zk x.out ≠ 0}.Finite := by
  classical
  set T : Set (GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m) := ⋃ s ∈ (S : Set (GL (Fin m) (K v))),
    Set.range fun k : iwahoriSubgroup (L v) m => (QuotientGroup.mk ((k : GL (Fin m) (K v)) * s) : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m)
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun s _ => hD (K v) (L v) m s
  let F : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m → 𝔇.Gp ⧸ 𝔇.IwG := fun c =>
    (QuotientGroup.mk (gI (ω.symm (Pi.mulSingle v (Quotient.out c)))) : 𝔇.Gp ⧸ 𝔇.IwG)
  refine (hT.image F).subset fun x hx => ?_
  simp only [Set.mem_setOf_eq] at hx
  set g := gI.symm (Quotient.out x) with hg
  have hk : singlePlaceKernel m K L ω v b g ≠ 0 := by
    intro h0; apply hx; unfold quotientHeckeKernel; split_ifs <;> simp [← hg, h0]
  by_cases hw : ∀ w, w ≠ v → ω g w ∈ iwahoriSubgroup (L w) m
  swap
  · exact absurd (by simp [singlePlaceKernel, hw]) hk
  rw [singlePlaceKernel, if_pos hw] at hk
  obtain ⟨s, hs, a, ha, c, hc, e⟩ := hS _ hk
  set c1 : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m := QuotientGroup.mk (ω g v) with hc1
  have hc1T : c1 ∈ T := by
    refine Set.mem_biUnion hs ⟨⟨a, ha⟩, ?_⟩
    show (QuotientGroup.mk ((a : GL (Fin m) (K v)) * s) : GL (Fin m) (K v) ⧸ iwahoriSubgroup (L v) m) = c1
    rw [hc1, e, QuotientGroup.eq, show ((a : GL (Fin m) (K v)) * s)⁻¹ * (a * s * c) = c by group]
    exact hc
  refine ⟨c1, hc1T, ?_⟩
  have hout : (Quotient.out c1)⁻¹ * ω g v ∈ iwahoriSubgroup (L v) m := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  show (QuotientGroup.mk (gI (ω.symm (Pi.mulSingle v (Quotient.out c1)))) : 𝔇.Gp ⧸ 𝔇.IwG) = x
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq, ← map_inv, show Quotient.out x = gI g by simp [hg], ← map_mul, g2, hKi]
  intro w
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, Pi.mul_apply, Pi.inv_apply]
  by_cases hwv : w = v
  · subst hwv; rw [Pi.mulSingle_eq_same]; exact hout
  · rw [Pi.mulSingle_eq_of_ne hwv, inv_one, one_mul]; exact hw w hwv

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

theorem kap_inv {A 𝒢 : Type} [CommRing A] [Group 𝒢] {Γ Tp : Type} [Group Γ] (P : HeckeMonoidDatum Γ 𝒢 Tp) (m : ℕ) {Pl : Type}
    (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)
    (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (b : GL (Fin m) (K v) → A)
    (hb : ∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, ∀ x, b (a * x * c) = b x) :
    ∀ a ∈ P.K, ∀ c ∈ P.K, ∀ g, singlePlaceKernel m K L ω v b (a * g * c) = singlePlaceKernel m K L ω v b g := by
  classical
  intro a ha c hc g
  rw [hKi] at ha hc
  unfold singlePlaceKernel
  simp only [map_mul, Pi.mul_apply]
  rw [hb _ (ha v) _ (hc v)]
  congr 1
  refine propext (forall_congr' fun w => imp_congr_right fun _ => ?_)
  constructor
  · intro h
    have := (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).inv_mem (ha w)) h)
      ((iwahoriSubgroup (L w) m).inv_mem (hc w))
    simpa [mul_assoc] using this
  · intro h
    exact (iwahoriSubgroup (L w) m).mul_mem ((iwahoriSubgroup (L w) m).mul_mem (ha w) h) (hc w)

theorem okK_kap {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢)
    (ac : Mi →* Module.End A V.X) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ) (m : ℕ) {Pl : Type} [DecidableEq Pl]
    (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v)) (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v)) (v : Pl)
    (g1 : ∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ) (g2 : ∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K) (hKM : ∀ g ∈ P.K, g ∈ Mi)
    (action_eq_on_level : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) ∈ P.K → (δ : 𝒢) = g → ∀ x, ac g x = V.act (e δ) x)
    (hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m) (hD : IwahoriDoubleCosetFinite)
    (b : GL (Fin m) (K v) → A) (hb : ∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, ∀ x, b (a * x * c) = b x)
    (S : Finset (GL (Fin m) (K v)))
    (hS : ∀ x, b x ≠ 0 → ∃ s ∈ S, ∃ a ∈ iwahoriSubgroup (L v) m, ∃ c ∈ iwahoriSubgroup (L v) m, x = a * s * c)
    {W : Pk.OpenStableSubmodule V} (hW : IsStableOpenSubmodule V Mi ac W) (k : ℕ) :
    OkK 𝔇 gI V Mi ac hW (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) :=
  ⟨kernelEndomorphism_equivariant 𝔇 gI V Mi ac P e g1 g2 hKM action_eq_on_level hW _ (kap_inv P m K L ω v hKi b hb) _ (singlePlaceShiftElement_pow_mul_comm m K L ω v k),
    kernelEndomorphism_support_finite 𝔇 gI V Mi ac P m K L ω v g2 hKi hD b S hS hW _⟩

theorem ac_eq_act_of_mem_K {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) {𝒢 : Type} [Group 𝒢] (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢)
    (ac : Mi →* Module.End A V.X) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ) (nv : P.Δ → A)
    (hcls : ∀ (δ : P.Δ) t, 𝔇.cls (e δ) = t ↔ ∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : 𝒢) = k * P.t t * k')
    (hacn : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) = g → ∀ x, ac g x = nv δ • V.act (e δ) x)
    (hnvc : ∀ δ δ' : P.Δ, 𝔇.cls (e δ) = 𝔇.cls (e δ') → nv δ = nv δ') (hn1 : nv 1 = 1) :
    ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) ∈ P.K → (δ : 𝒢) = g → ∀ x, ac g x = V.act (e δ) x := by
  intro δ g hδ hg x
  rw [hacn δ g hg x]
  have h1 : 𝔇.cls (e δ) = 𝔇.cls (e 1) := by
    obtain ⟨k, hk, k', hk', h⟩ := (hcls 1 (𝔇.cls (e 1))).1 rfl
    refine (hcls δ _).2 ⟨δ * k, P.K.mul_mem hδ hk, k', hk', ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc k, ← h]
    simp
  rw [hnvc δ 1 h1, hn1, one_smul]

end IwahoriHeckeAction
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality EichlerShimuraIwahori.IwahoriHeckeStatements

noncomputable section
namespace ChangeOfWeight
namespace IwahoriHeckeAction

section
variable {A Δ Tp Γ : Type} [CommRing A] [Monoid Δ] [One Tp] [Group Γ] {U : Ultrafilter ℕ} (p : ℕ) (𝔇 : PatchedFunctor A Δ Tp U)
  {𝒢 : Type} [Group 𝒢] (gI : 𝒢 ≃* 𝔇.Gp) (V : ProfiniteCoefficientModule A Δ) (Mi : Submonoid 𝒢) (ac : Mi →* Module.End A V.X)
  (hac : ∀ (g : Mi) i, ∀ x ∈ V.F i, ac g x ∈ V.F i) (j : ℕ) (P : HeckeMonoidDatum Γ 𝒢 Tp) (e : P.Δ ≃* Δ)
  (m : ℕ) {Pl : Type} [DecidableEq Pl] (K : Pl → Type) [∀ v, Field (K v)] (L : ∀ v, DiscretelyValuedFieldData (K v))
  (ω : 𝒢 ≃* ∀ v, GL (Fin m) (K v))

structure StandingHypotheses₂ : Prop where
  g1 : ∀ δ : P.Δ, 𝔇.emb (e δ) = gI δ
  g2 : ∀ x, gI x ∈ 𝔇.IwG ↔ x ∈ P.K
  hKM : ∀ g ∈ P.K, g ∈ Mi
  action_eq_on_level : ∀ (δ : P.Δ) (g : Mi), (δ : 𝒢) ∈ P.K → (δ : 𝒢) = g → ∀ x, ac g x = V.act (e δ) x
  hKi : ∀ g, g ∈ P.K ↔ ∀ w, ω g w ∈ iwahoriSubgroup (L w) m
  hMi : ∀ g, g ∈ Mi ↔ ∀ v, hasIntegralEntries₂ (L v) m (ω g v : Matrix (Fin m) (Fin m) (K v))
  hD : IwahoriDoubleCosetFinite

def IsIwahoriBiinvariantKernel {v : Pl} (b : GL (Fin m) (K v) → A) : Prop :=
  (∀ a ∈ iwahoriSubgroup (L v) m, ∀ c ∈ iwahoriSubgroup (L v) m, ∀ x, b (a * x * c) = b x) ∧
  ∃ S : Finset (GL (Fin m) (K v)), ∀ x, b x ≠ 0 → ∃ s ∈ S, ∃ a ∈ iwahoriSubgroup (L v) m, ∃ c ∈ iwahoriSubgroup (L v) m, x = a * s * c

variable {gI V Mi ac P e m K L ω}

theorem okK_of_iwahoriBiinvariantKernel (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b) (k i : ℕ) :
    OkK 𝔇 gI V Mi ac (stable_filtration_step V Mi ac hac i) (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) :=
  okK_kap 𝔇 gI V Mi ac P e m K L ω v hs.g1 hs.g2 hs.hKM hs.action_eq_on_level hs.hKi hs.hD b hb.1 hb.2.choose hb.2.choose_spec _ k

variable (gI V Mi ac m K L ω)

def hkM (v : Pl) (b : GL (Fin m) (K v) → A) (k : ℕ) : LocalizedLimitCohomology p 𝔇 V j →+ LocalizedLimitCohomology p 𝔇 V j :=
  awayLocalizedAddHom ((p : ℕ) : ∀ n, 𝔇.H n) (hkL 𝔇 gI V Mi ac hac (singlePlaceKernel m K L ω v b) (singlePlaceShiftElement m K L ω v ^ k) j)
    (limitHecke_smul 𝔇 gI V Mi ac hac _ _ j _ (p_H0 p 𝔇))

theorem mk_add' {R X : Type} [CommRing R] [AddCommMonoid X] [Module R X] {S : Submonoid R} (a b : X) (t : S) :
    LocalizedModule.mk (a + b) t = LocalizedModule.mk a t + LocalizedModule.mk b t := by
  rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]

theorem alg_smul_mk (a : A) (x : Pk.PlainCohomologyLimit 𝔇 V j) (t : Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) :
    𝔇.alg p a • (LocalizedModule.mk x t : LocalizedLimitCohomology p 𝔇 V j) = LocalizedModule.mk ((fun n => 𝔇.s n a) • x) t := by
  rw [show 𝔇.alg p a = algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) (fun n => 𝔇.s n a) from rfl, algebraMap_smul,
    LocalizedModule.smul'_mk]

variable {gI V Mi ac m K L ω}

theorem heckeKernelOp_add_smul (hs : StandingHypotheses₂ 𝔇 gI V Mi ac P e m K L ω) {v : Pl} {b b₁ b₂ : GL (Fin m) (K v) → A} (hb : IsIwahoriBiinvariantKernel m K L b)
    (hb₁ : IsIwahoriBiinvariantKernel m K L b₁) (hb₂ : IsIwahoriBiinvariantKernel m K L b₂) (a : A) (h : ∀ x, b x = b₁ x + a * b₂ x) (k : ℕ) (y : LocalizedLimitCohomology p 𝔇 V j) :
    hkM p 𝔇 gI V Mi ac hac j m K L ω v b k y =
      hkM p 𝔇 gI V Mi ac hac j m K L ω v b₁ k y + 𝔇.alg p a • hkM p 𝔇 gI V Mi ac hac j m K L ω v b₂ k y := by
  classical
  have hκ : ∀ g, singlePlaceKernel m K L ω v b g = singlePlaceKernel m K L ω v b₁ g + a * singlePlaceKernel m K L ω v b₂ g := fun g => by
    unfold singlePlaceKernel; split_ifs
    · exact h _
    · simp
  have hL := limitHecke_eq_add_smul 𝔇 gI V Mi ac hac _ _ _ _ _ _ (fun n => 𝔇.s n a) j (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₁ k)
    (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₂ k) (fun i n w => levelHecke_eq_add_smul 𝔇 gI V Mi ac _ _ _ _ _ _ _ a (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb k i)
      (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₁ k i) (okK_of_iwahoriBiinvariantKernel 𝔇 hac hs hb₂ k i) (fun y => quotientHeckeKernel_eq_add_smul 𝔇 gI V Mi ac _ _ _ _ a _ hκ y) n j w)
  induction y using LocalizedModule.induction_on with
  | h x t =>
    unfold hkM
    rw [awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, awayLocalizedAddHom_mk, hL, mk_add', alg_smul_mk]

end
end IwahoriHeckeAction
end ChangeOfWeight
end
end
