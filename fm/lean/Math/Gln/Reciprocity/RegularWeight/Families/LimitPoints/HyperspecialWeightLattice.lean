import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
import Gln.Reciprocity.RegularWeight.Algebra.Patching.CompleteLocalDomain
section

open ChangeOfWeight Classicality IsLocalRing
open scoped Matrix

noncomputable section
namespace NearbyCycles.HyperspecialIntegralEntries

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (LA : Classicality.LocalDataAtPrime p O E) (N : ℕ)

def HasIntegralEntriesWithInverse (g : LA.G N) : Prop := ∀ v i j, (g v).val i j ∈ LA.Ov v ∧ (g v)⁻¹.val i j ∈ LA.Ov v

theorem hasIntegralEntriesWithInverse_one : HasIntegralEntriesWithInverse LA N 1 := by
  intro v i j
  simp only [Pi.one_apply, inv_one, Units.val_one, Matrix.one_apply]
  constructor <;> split_ifs <;> simp

theorem hasIntegralEntriesWithInverse_mul {g h : LA.G N} (hg : HasIntegralEntriesWithInverse LA N g) (hh : HasIntegralEntriesWithInverse LA N h) : HasIntegralEntriesWithInverse LA N (g * h) := by
  intro v i j
  simp only [Pi.mul_apply, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
  exact ⟨Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hg v i k).1 (hh v k j).1,
    Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hh v i k).2 (hg v k j).2⟩

theorem hasIntegralEntriesWithInverse_inv {g : LA.G N} (hg : HasIntegralEntriesWithInverse LA N g) : HasIntegralEntriesWithInverse LA N g⁻¹ := by
  intro v i j
  simp only [Pi.inv_apply, inv_inv]
  exact ⟨(hg v i j).2, (hg v i j).1⟩

theorem hasIntegralEntriesWithInverse_of_mem_hyperspecial {g : LA.G N} (hg : g ∈ ReciprocityAssembly.A.hyperspecialSubgroup LA N) : HasIntegralEntriesWithInverse LA N g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact hasIntegralEntriesWithInverse_one LA N
  | mul _ _ _ _ hx hy => exact hasIntegralEntriesWithInverse_mul LA N hx hy
  | inv x _ hx => exact hasIntegralEntriesWithInverse_inv LA N hx

theorem iwahori_le_khG : LA.SemilocalIwahoriSubgroup N ≤ ReciprocityAssembly.A.hyperspecialSubgroup LA N :=
  Subgroup.closure_le _ |>.2 fun g hg => Subgroup.subset_closure fun v i j => ⟨(hg v i j).1, (hg v i j).2.1⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LA : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)

def evP (v : LA.V) : LB.Op →+* LA.K v :=
  (LA.Ov v).toSubring.subtype.comp ((Pi.evalRingHom (fun v => LA.Ov v) v).comp D.op.toRingHom)

theorem evalAtPlace_apply₂ (v : LA.V) (x : LB.Op) : evP D v x = (D.op x v : LA.K v) := rfl

theorem eq_of_evalAtPlace_eq {x y : LB.Op} (h : ∀ v, evP D v x = evP D v y) : x = y :=
  D.op.injective (funext fun v => Subtype.ext (h v))

def toMat (g : LA.G LB.m) (hg : HasIntegralEntriesWithInverse LA LB.m g) : LB.IntegralMatrix₂ :=
  Matrix.of fun a b => D.op.symm fun v => ⟨(g v).val a b, (hg v a b).1⟩

theorem evalAtPlace_toMatrix (g : LA.G LB.m) (hg : HasIntegralEntriesWithInverse LA LB.m g) (v : LA.V) (a b : Fin LB.m) :
    evP D v (toMat D g hg a b) = (g v).val a b := by
  rw [evalAtPlace_apply₂]
  simp [toMat]

theorem toMat_congr {g g' : LA.G LB.m} (hg : HasIntegralEntriesWithInverse LA LB.m g) (hg' : HasIntegralEntriesWithInverse LA LB.m g') (h : g = g') :
    toMat D g hg = toMat D g' hg' := by
  subst h; rfl

theorem toMat_mul (g h : LA.G LB.m) (hg : HasIntegralEntriesWithInverse LA LB.m g) (hh : HasIntegralEntriesWithInverse LA LB.m h) :
    toMat D (g * h) (hasIntegralEntriesWithInverse_mul LA LB.m hg hh) = toMat D g hg * toMat D h hh := by
  ext a b
  refine eq_of_evalAtPlace_eq D fun v => ?_
  rw [evalAtPlace_toMatrix, Matrix.mul_apply, map_sum]
  simp only [map_mul, evalAtPlace_toMatrix, Pi.mul_apply, Units.val_mul, Matrix.mul_apply]

theorem toMat_one : toMat D 1 (hasIntegralEntriesWithInverse_one LA LB.m) = 1 := by
  ext a b
  refine eq_of_evalAtPlace_eq D fun v => ?_
  rw [evalAtPlace_toMatrix, Matrix.one_apply]
  simp only [Pi.one_apply, Units.val_one, Matrix.one_apply]
  split_ifs <;> simp

theorem toMat_det_unit (g : LA.G LB.m) (hg : HasIntegralEntriesWithInverse LA LB.m g) : IsUnit (toMat D g hg).det := by
  have h : (toMat D g hg).det * (toMat D g⁻¹ (hasIntegralEntriesWithInverse_inv LA LB.m hg)).det = 1 := by
    rw [← Matrix.det_mul, ← toMat_mul, toMat_congr D _ (hasIntegralEntriesWithInverse_one LA LB.m) (mul_inv_cancel g), toMat_one,
      Matrix.det_one]
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem toMat_eq (g : LA.G LB.m) (hg : HasIntegralEntriesWithInverse LA LB.m g) (M : LB.IntegralMatrix₂)
    (h : ∀ v a b, (g v).val a b = (D.op (M a b) v : LA.K v)) : toMat D g hg = M := by
  ext a b
  refine eq_of_evalAtPlace_eq D fun v => ?_
  rw [evalAtPlace_toMatrix, evalAtPlace_apply₂]
  exact h v a b

def toIntegralMatrixMonoid (S : Submonoid (LA.G LB.m)) (hS : ∀ x ∈ S, HasIntegralEntriesWithInverse LA LB.m x) : S →* LB.UniformiserPowerDetMonoid where
  toFun x := ⟨toMat D x.1 (hS _ x.2), 0, (toMat_det_unit D _ _).dvd⟩
  map_one' := Subtype.ext (toMat_one D)
  map_mul' x y := Subtype.ext (toMat_mul D x.1 y.1 (hS _ x.2) (hS _ y.2))

theorem toIntegralMatrixMonoid_val (S : Submonoid (LA.G LB.m)) (hS : ∀ x ∈ S, HasIntegralEntriesWithInverse LA LB.m x) (x : S) :
    (toIntegralMatrixMonoid D S hS x).1 = toMat D x.1 (hS _ x.2) := rfl
end

def restrictProfiniteModule {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (M : ProfiniteCoefficientModule A Δ') (f : Δ →* Δ') : ProfiniteCoefficientModule A Δ where
  X := M.X
  act := M.act.comp f
  F := M.F
  anti := M.anti
  stab i δ v hv := M.stab i (f δ) v hv
  fin := M.fin

theorem restrictProfiniteModule_act {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ'] (M : ProfiniteCoefficientModule A Δ') (f : Δ →* Δ') (δ : Δ) :
    (restrictProfiniteModule M f).act δ = M.act (f δ) := rfl
end NearbyCycles.HyperspecialIntegralEntries
end
end
section

open scoped Matrix
open ChangeOfWeight CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
open ReciprocityAssembly.A (hyperspecialSubgroup hyperspecialAtResidueCharLevel)

noncomputable section
namespace NearbyCycles.WeightLatticeBoundLemmas

theorem gam_le {L : Fld} [NumberField L] {m : ℕ} (l : ℕ) (J J' : LvJ L m)
    (h : ∀ w ∈ UnitaryTraceFormula.ovP L l, J' w ≤ hyperspecialAtResidueCharLevel l J w) : NormFunctor.levelArithmeticSubgroup l J' ≤ NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J) :=
  iInf₂_mono fun w hw => Subgroup.comap_mono (h w hw)

theorem iwahori_le_integralGL₁₂ {L : Fld} [NumberField L] (w : AdelicSymplecticBasics.Pl L) (m : ℕ) : AutomorphicRepresentationsGL.Iw w m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

theorem latOf_res {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime] {E : Cf l} {J J' : LvJ L m}
    (hle : NormFunctor.levelArithmeticSubgroup l J' ≤ NormFunctor.levelArithmeticSubgroup l J) (ι : Ql l ≃+* ℂ) {d : ℕ} (ρ : Representation ℂ (GLq L m) (Fin d → ℂ))
    (Wm : NormFunctor.levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (h : NormFunctor.LatOf ι ρ Wm) :
    NormFunctor.LatOf ι ρ (Wm.comp (Subgroup.inclusion hle)) := by
  obtain ⟨eC, heC⟩ := h
  refine ⟨eC, fun γ v => ?_⟩
  have key := heC (Subgroup.inclusion hle γ) v
  rw [Subgroup.coe_inclusion] at key
  rw [MonoidHom.comp_apply]
  exact key

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}
  {W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇} {J' : LvJ L Rank.r} {K' : Subgroup (W.LA.G LB.m)} [Algebra O' (PS E hA)]

theorem alg_eq (I : Ideal (PS E hA)) (hoe : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x)
    (o : OE E) : algebraMap O' (PS E hA ⧸ I) (W.D.oe o) =
      ((algebraMap (PS E hA) (PS E hA ⧸ I)).comp (algebraMap (OE E) (PS E hA))) o := by
  rw [IsScalarTower.algebraMap_apply O' (PS E hA) (PS E hA ⧸ I), hoe, RingHom.comp_apply,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

set_option maxHeartbeats 3200000 in
theorem latV_of (T : ChangeOfWeight.CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') (I : Ideal (PS E hA)) {d : ℕ}
    (hle : NormFunctor.levelArithmeticSubgroup l J' ≤ NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J)) (Wm : NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J) →* Matrix (Fin d) (Fin d) (OE E))
    (V' : ProfiniteCoefficientModule (PS E hA) LB.UniformiserPowerDetMonoid) (eV : V'.X ≃ₗ[PS E hA] (Fin d → PS E hA ⧸ I))
    (hInt : ∀ x ∈ T.P.Δ, NearbyCycles.HyperspecialIntegralEntries.HasIntegralEntriesWithInverse W.LA LB.m x)
    (hoe : ∀ x, algebraMap O' (PS E hA) (W.D.oe x) = MvPowerSeries.C x)
    (hFi : ∀ i, V'.F i = maximalIdeal (PS E hA) ^ i • ⊤)
    (hWm : ∀ (γ : NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J)) (g : LB.UniformiserPowerDetMonoid),
      (∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r γ) v).val a b = (W.D.op (g.1 a b) v : W.LA.K v)) →
      ∀ x, eV (V'.act g x) = ((Wm γ).map fun o => algebraMap O' (PS E hA ⧸ I) (W.D.oe o)) *ᵥ eV x) :
    ChangeOfWeight.CharpolyCoefficientIndex.IsReducedLattice T I (Wm.comp (Subgroup.inclusion hle))
      (NearbyCycles.HyperspecialIntegralEntries.restrictProfiniteModule V' (NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt)) := by
  refine ⟨hFi, eV, fun γ h x => ?_⟩
  have hm : ∀ v a b, (W.j (rationalToAdelicGL₅ L Rank.r (Subgroup.inclusion hle γ)) v).val a b =
      (W.D.op ((NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt ⟨_, h⟩).1 a b) v : W.LA.K v) := by
    intro v a b
    have e1 := NearbyCycles.HyperspecialIntegralEntries.evalAtPlace_toMatrix W.D (W.j (rationalToAdelicGL₅ L Rank.r γ)) (hInt _ h) v a b
    rw [NearbyCycles.HyperspecialIntegralEntries.evalAtPlace_apply₂] at e1
    rw [Subgroup.coe_inclusion, NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid_val]
    exact e1.symm
  have key := hWm (Subgroup.inclusion hle γ) (NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt ⟨_, h⟩) hm x
  exact key.trans (congrArg (fun f : OE E → PS E hA ⧸ I => (Wm (Subgroup.inclusion hle γ)).map f *ᵥ eV x)
    (funext (alg_eq I hoe)))

set_option maxHeartbeats 3200000 in
theorem weightLatticeBound_of (T : ChangeOfWeight.CharpolyCoefficientIndex.AuxiliaryLevelData W J' K') (lam : LB.Emb → Fin LB.m → ℤ) (V : ProfiniteCoefficientModule (PS E hA) LB.IwahoriTorusMonoid)
    (V' : ProfiniteCoefficientModule (PS E hA) LB.UniformiserPowerDetMonoid) (ev : V.X ≃ₗ[PS E hA] V'.X) (nv : LB.IwahoriTorusMonoid → O')
    (hInt : ∀ x ∈ T.P.Δ, NearbyCycles.HyperspecialIntegralEntries.HasIntegralEntriesWithInverse W.LA LB.m x)
    (hF : ∀ i x, ev x ∈ V'.F i ↔ x ∈ V.F i) (hDl : ∀ δ : LB.IwahoriTorusMonoid, δ.1 ∈ LB.UniformiserPowerDetMonoid)
    (hact : ∀ (δ : LB.IwahoriTorusMonoid) (h : δ.1 ∈ LB.UniformiserPowerDetMonoid) x, V'.act ⟨δ.1, h⟩ (ev x) = algebraMap O' (PS E hA) (nv δ) • ev (V.act δ x))
    (hbi : ∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) (h1 : nv 1 = 1)
    (hdiag : ∀ (δ : LB.IwahoriTorusMonoid) (d : Fin LB.m → LB.Op) (k : LB.Emb → Fin LB.m → ℕ), δ.1 = Matrix.diagonal d →
      (∀ e i, ∃ u : O'ˣ, LB.τ e (d i) = u * LB.τ e LB.ϖp ^ k e i) →
      nv δ = ∏ e, ∏ i, LB.τ e LB.ϖp ^ ((lam e i.rev - ChangeOfWeight.MinorMonomialLattice.wDet (lam e)).toNat * k e i))
    (hsc : ∀ (z : LB.Op) (h : Matrix.diagonal (fun _ => z) ∈ LB.UniformiserPowerDetMonoid), ∃ (c : O') (N : ℕ), c ∣ ((l : ℕ) : O') ^ N ∧
      ∀ x, V'.act ⟨_, h⟩ x = algebraMap O' (PS E hA) c • x) :
    ChangeOfWeight.CharpolyCoefficientIndex.IsActionExtension T lam V (NearbyCycles.HyperspecialIntegralEntries.restrictProfiniteModule V' (NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt)) := by
  refine ⟨V', ev, nv, LinearEquiv.refl _ _, hF, hDl, hact, hbi, h1, hdiag, hsc, fun i x => Iff.rfl,
    fun δ g hg x => ?_⟩
  have e1 : NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt δ = g :=
    Subtype.ext (NearbyCycles.HyperspecialIntegralEntries.toMat_eq W.D _ (hInt _ δ.2) g.1 hg)
  rw [NearbyCycles.HyperspecialIntegralEntries.restrictProfiniteModule_act, e1]
  rfl
end
end NearbyCycles.WeightLatticeBoundLemmas

namespace ChangeOfWeight.CharpolyCoefficientIndex

set_option maxHeartbeats 3200000 in
theorem wtLatHolds : WtLat := by
  intro hExt hLat _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T s₀ ϖ hL eb ι lam hlam I V B fd hJK hJ hoe heb
    hpe hStd hB
  obtain ⟨e, he, w, hw⟩ := hpe
  have : CharZero E := inferInstance
  have : IsNoetherianRing (PS E hA) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin hA)).noeth
  have := NormFunctor.CompleteLocalFiniteDomain.fin_res E hA fd
  obtain ⟨V', ev, nv, hH, hF, hDl, hact, hbi, h1, -, hdiag, hsc⟩ :=
    hExt E O' LB s₀ ϖ hL lam hlam (PS E hA) I V l e inferInstance inferInstance he ⟨w, hw⟩ hStd
  obtain ⟨d, Wm, ρC, wt, eV, hwt, hlat, hwe, hanti, hbd, hWm⟩ :=
    hLat l E L q U Λ 𝒬 J (hyperspecialAtResidueCharLevel l J) hA O' LB 𝔇 W ι eb s₀ ϖ (PS E hA) I lam V' hL hlam heb
      (fun w hw => if_pos hw) hH
  have hle : NormFunctor.levelArithmeticSubgroup l J' ≤ NormFunctor.levelArithmeticSubgroup l (hyperspecialAtResidueCharLevel l J) := by
    refine NearbyCycles.WeightLatticeBoundLemmas.gam_le l J J' fun w hw => ?_
    rcases hJK with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, hJ w hw, show hyperspecialAtResidueCharLevel l J w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) from if_pos hw]
      exact NearbyCycles.WeightLatticeBoundLemmas.iwahori_le_integralGL₁₂ w Rank.r
    · rw [h]
  have hInt : ∀ x ∈ T.P.Δ, NearbyCycles.HyperspecialIntegralEntries.HasIntegralEntriesWithInverse W.LA LB.m x := by
    intro x hx
    have hx' : x ∈ (K' : Set (W.LA.G LB.m)) := T.hΔ ▸ hx
    rcases hJK with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hx'
      exact NearbyCycles.HyperspecialIntegralEntries.hasIntegralEntriesWithInverse_of_mem_hyperspecial _ _ (NearbyCycles.HyperspecialIntegralEntries.iwahori_le_khG _ _ hx')
    · rw [h] at hx'
      exact NearbyCycles.HyperspecialIntegralEntries.hasIntegralEntriesWithInverse_of_mem_hyperspecial _ _ hx'
  obtain ⟨-, -, -, -, hFi, -⟩ := hH
  exact ⟨d, Wm.comp (Subgroup.inclusion hle), ρC, wt, NearbyCycles.HyperspecialIntegralEntries.restrictProfiniteModule V' (NearbyCycles.HyperspecialIntegralEntries.toIntegralMatrixMonoid W.D T.P.Δ hInt),
    fun τ i => hbd B (fun e i => hB e i) τ i, hanti, hwt, NearbyCycles.WeightLatticeBoundLemmas.latOf_res hle ι ρC Wm hlat,
    NearbyCycles.WeightLatticeBoundLemmas.latV_of T I hle Wm V' eV hInt hoe hFi hWm,
    NearbyCycles.WeightLatticeBoundLemmas.weightLatticeBound_of T lam V V' ev nv hInt hF hDl hact hbi h1 hdiag hsc, hwe⟩

end ChangeOfWeight.CharpolyCoefficientIndex
end
end
