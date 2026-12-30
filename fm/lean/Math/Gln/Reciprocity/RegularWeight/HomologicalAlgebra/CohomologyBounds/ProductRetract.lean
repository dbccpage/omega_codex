import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.RelativeHomologyIsomorphism
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Gln.Reciprocity.RegularWeight.GroupTheory.CentralSubgroups.FiniteIndexPreimage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Mathlib.Topology.Algebra.OpenSubgroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelChangedAtSplitPlaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.ConeAnnihilation
import Gln.Reciprocity.RegularWeight.Families.Classicality.IsogeniesOfTowers
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.Devissage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ExactQuotient
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.CosetRepresentatives
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.TranslationAction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.GenericElement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
section

open CategoryTheory Rep Classicality

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ProductCohomologyRetract
open QuotientProductLevel QuotientProductGeometry

section retract
variable {k H E : Type} [CommRing k] [Group H] [Group E] (A : Rep.{0} k (H × E))

def upHom (hA : ∀ x : H × E, A.ρ x = A.ρ (x.1, 1)) :
    res (MonoidHom.fst H E) (res (MonoidHom.inl H E) A) ⟶ A :=
  Rep.ofHom ⟨LinearMap.id, fun x => by
    ext v; simp [hA x]⟩

theorem retr (hA : ∀ x : H × E, A.ρ x = A.ρ (x.1, 1)) (n : ℕ) :
    groupCohomology.map (MonoidHom.fst H E) (upHom A hA) n ≫ groupCohomology.map (MonoidHom.inl H E) (𝟙 _) n = 𝟙 _ := by
  rw [← groupCohomology.map_comp, ← groupCohomology.map_id]
  exact groupCohomology.map_congr (by ext; simp) (by ext; rfl) n

theorem injRetr (hA : ∀ x : H × E, A.ρ x = A.ρ (x.1, 1)) (n : ℕ) :
    Function.Injective (groupCohomology.map (MonoidHom.fst H E) (upHom A hA) n).hom := by
  intro x y h
  have e := fun z => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (retr A hA n)) z
  have := congrArg (groupCohomology.map (MonoidHom.inl H E) (𝟙 _) n).hom h
  simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at e
  rwa [e, e] at this

theorem finRetr (hA : ∀ x : H × E, A.ρ x = A.ρ (x.1, 1)) (n : ℕ) (h : Finite (groupCohomology A n)) :
    Finite (groupCohomology (res (MonoidHom.inl H E) A) n) ∧
      Nat.card (groupCohomology (res (MonoidHom.inl H E) A) n) ≤ Nat.card (groupCohomology A n) :=
  ⟨Finite.of_injective _ (injRetr A hA n), Nat.card_le_card_of_injective _ (injRetr A hA n)⟩

theorem subRetr (hA : ∀ x : H × E, A.ρ x = A.ρ (x.1, 1)) (n : ℕ) (h : Subsingleton (groupCohomology A n)) :
    Subsingleton (groupCohomology (res (MonoidHom.inl H E) A) n) :=
  (injRetr A hA n).subsingleton

end retract

def gcHc (hC : Cmp) {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (hY : Nonempty Y) (N : Rep.{0} T Γ) (j : ℕ) :
    groupCohomology N j ≃ ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp N) j :=
  (Equiv.ofBijective _ (hC Γ Y T InvariantDownwardFamily.all InvariantDownwardFamily.emp N hY j)).trans (hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp N j).toEquiv.symm

variable {Λ T Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)}

theorem triv (hM : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (z : Γ) (hz : ι z ∈ K) (hc : ∀ g, ι z * g = g * ι z) (hκ : κ ⟨ι z, hz⟩ = 1)
    (v : 𝓜.V) : 𝓜.ρ z v = v := by
  apply hM.inj
  funext g
  have e : (ι z)⁻¹ * g = g * (ι z)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_assoc, mul_inv_cancel, mul_one]
  rw [hM.act, e]
  show ev v (g * ((⟨ι z, hz⟩ : K)⁻¹ : K).1) = ev v g
  rw [(hM.rng _).1 ⟨v, rfl⟩, inv_inv, hκ]
  rfl


theorem indBdN (hI : IndBd) (hP : GeometricDatumPullback₂) (hC : Cmp) {Λ Γ 𝒢 M Y : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup M]
    [Module Λ M] [MulAction Γ Y] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) (κ : Representation Λ K M)
    (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ) (hS : SPartProjection ι K Kp Γ' e) (hW : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (hκ : ∀ k : K, e k.1 = 1 → κ k = 1)
    (hG : HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) n) (hY : Nonempty Y)
    (Γ₀ : Subgroup Γ) [Γ₀.Normal] [Γ₀.FiniteIndex] {H E : Type} [Group H] [Group E] (φ : H × E ≃* Γ₀)
    (hE : ∀ x : E, ∃ hz : ι (φ (1, x)).1 ∈ K, (∀ g, ι (φ (1, x)).1 * g = g * ι (φ (1, x)).1) ∧ κ ⟨_, hz⟩ = 1) (j : ℕ) :
    ∃ c : ℕ, ∀ (T : Type) [CommRing T] [Algebra Λ T] (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)), AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev →
      (n < j → Subsingleton (groupCohomology (res (MonoidHom.inl H E) (res φ.toMonoidHom (res Γ₀.subtype 𝓜))) j)) ∧
      (Finite M → Finite (groupCohomology (res (MonoidHom.inl H E) (res φ.toMonoidHom (res Γ₀.subtype 𝓜))) j) ∧
        Nat.card (groupCohomology (res (MonoidHom.inl H E) (res φ.toMonoidHom (res Γ₀.subtype 𝓜))) j) ≤ c) := by
  have : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨c, hc⟩ := hI Λ Γ (𝒢 × (Γ ⧸ Γ₀)) M Y (prodQuotientHom ι Γ₀) (levelProdBot K Γ₀) (Kp.prod ⊥) Γ' (ePartQ Γ₀ e) (levelFstRep K κ Γ₀) 𝒮 n
    (splitPart_prodQuotient hS) (weakApproximation_prodQuotient hW) (levelFstRep_eq_one hκ) (hasGeo_prodQuotientHom hP _ hG) hY j
  refine ⟨c, fun T _ _ 𝓜 ev hM => ?_⟩
  have hA : ∀ x : H × E, (res φ.toMonoidHom (res Γ₀.subtype 𝓜)).ρ x = (res φ.toMonoidHom (res Γ₀.subtype 𝓜)).ρ (x.1, 1) := by
    rintro ⟨h, y⟩
    obtain ⟨hz, hzc, hzκ⟩ := hE y
    have hx : (φ (h, y)).1 = (φ (h, 1)).1 * (φ (1, y)).1 := by
      rw [← Subgroup.coe_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    show 𝓜.ρ (φ (h, y)).1 = 𝓜.ρ (φ (h, 1)).1
    rw [hx, map_mul]
    exact LinearMap.ext fun v => by rw [Module.End.mul_apply, triv hM _ hz hzc hzκ v]
  let e1 := groupCohomology.mapIso (A := res Γ₀.subtype 𝓜) (B := res φ.toMonoidHom (res Γ₀.subtype 𝓜)) φ
    (LinearEquiv.refl T 𝓜.V) (fun _ => rfl) j
  let e2 := groupCohomology.coindIso (res Γ₀.subtype 𝓜) j
  let EQ := (e1.toLinearEquiv.toEquiv.trans e2.toLinearEquiv.toEquiv.symm).trans (gcHc hC hY (modQ 𝓜 Γ₀) j)
  have H := hc T (modQ 𝓜 Γ₀) (evCoind ι 𝓜 ev Γ₀) (indM_coinduced hM)
  refine ⟨fun hj => subRetr _ hA j ?_, fun hM' => ?_⟩
  · haveI := (H.1 hj).1 Y hY
    exact EQ.injective.subsingleton
  · obtain ⟨h1, h2⟩ := (H.2 hM').1 Y hY
    have hf : Finite (groupCohomology (res φ.toMonoidHom (res Γ₀.subtype 𝓜)) j) := Finite.of_equiv _ EQ.symm
    obtain ⟨h3, h4⟩ := finRetr _ hA j hf
    exact ⟨h3, h4.trans ((Nat.card_congr EQ).trans_le h2)⟩

end ProductCohomologyRetract
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality Rep NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace UnitLevelBound

def UnitLev : Prop := ∀ (L : Fld) [NumberField L] (m : ℕ) (J : LvJ L m), IsLev J → ∃ U₁ : Subgroup (𝓞 L)ˣ, U₁.FiniteIndex ∧
  ∀ u ∈ U₁, rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L) u)) ∈ prodGL J

theorem glCen (hU : UnitLev) (L : Fld) [NumberField L] (m : ℕ) (hm : 0 < m) (J : LvJ L m) (hJ : IsLev J) {r : ℕ}
    (ν₀ : Lˣ →* Multiplicative (Fin r → ℤ)) (ν : GLq L m →* Multiplicative (Fin r → ℤ))
    (hν : ∀ γ, ν γ = ν₀ (Matrix.GeneralLinearGroup.det γ))
    (hfi : (ν₀.comp (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L))).range.FiniteIndex) {A X : Type} [CommRing A]
    [AddCommGroup X] [Module A X] [Finite X] (κ : Representation A (prodGL J) X) :
    ∃ (Γ₀ : Subgroup (GLq L m)) (_ : Γ₀.Normal) (_ : Γ₀.FiniteIndex) (φ : ν.ker × Multiplicative (Fin r → ℤ) ≃* Γ₀),
      (∀ h, (φ (h, 1)).1 = h.1) ∧ ∀ x, ∃ hz : rationalToAdelicGL₅ L m (φ (1, x)).1 ∈ prodGL J,
        (∀ g, rationalToAdelicGL₅ L m (φ (1, x)).1 * g = g * rationalToAdelicGL₅ L m (φ (1, x)).1) ∧ κ ⟨_, hz⟩ = 1 := by
  obtain ⟨U₁, hU₁, hU₁'⟩ := hU L m J hJ
  let sc : (𝓞 L)ˣ →* GLq L m :=
    (Matrix.GeneralLinearGroup.scalar (Fin m)).comp (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L))
  let g₁ : U₁ →* prodGL J := MonoidHom.codRestrict ((rationalToAdelicGL₅ L m).comp (sc.comp U₁.subtype)) (prodGL J)
    (fun u => hU₁' u.1 u.2)
  let f : U₁ →* (Module.End A X)ˣ := (κ.comp g₁).toHomUnits
  have : Finite (Module.End A X) := Finite.of_injective (fun f : Module.End A X => (f : X → X)) DFunLike.coe_injective
  have : Finite (Module.End A X)ˣ := Finite.of_injective Units.val Units.val_injective
  let U₂ := f.ker.map U₁.subtype
  have hU₂ : U₂.FiniteIndex := ⟨by
    show (f.ker.map U₁.subtype).index ≠ 0
    rw [Subgroup.index_map_subtype, Subgroup.index_ker]
    exact Nat.mul_ne_zero Nat.card_pos.ne' hU₁.index_ne_zero⟩
  let V := ν₀.comp (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L))
  have hνsc : ∀ c, ν (sc c) = V c ^ m := by
    intro c; rw [hν]; simp [sc, V, Matrix.GeneralLinearGroup.det_scalar]
  have h1 : (U₂.map V).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact Nat.mul_ne_zero (ne_zero_of_dvd_ne_zero hU₂.index_ne_zero (Subgroup.index_dvd_of_le le_sup_left))
      hfi.index_ne_zero⟩
  have hW : (U₂.map (ν.comp sc)).FiniteIndex := by
    have := CentralFiniteIndex.powFin r ((U₂.map V).index * m) (Nat.mul_pos (Nat.pos_of_ne_zero h1.index_ne_zero) hm)
    apply Subgroup.finiteIndex_of_le (H := (powMonoidHom ((U₂.map V).index * m) :
      Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℤ)).range)
    rintro _ ⟨y, rfl⟩
    obtain ⟨c, hc, hcy⟩ := Subgroup.mem_map.1 (Subgroup.pow_index_mem (U₂.map V) y)
    exact Subgroup.mem_map.2 ⟨c, hc, by simp only [MonoidHom.comp_apply, hνsc, hcy, powMonoidHom_apply, pow_mul]⟩
  obtain ⟨Γ₀, hN, hF, φ, hφ1, hφ2⟩ := CentralFiniteIndex.mkCen ν sc (fun c g => Matrix.GeneralLinearGroup.scalar_commute _ g) U₂
  refine ⟨Γ₀, hN, hF, φ, hφ1, fun x => ?_⟩
  obtain ⟨c, hc, hcx⟩ := hφ2 x
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hc
  rw [hcx]
  refine ⟨hU₁' u.1 u.2, fun g => ?_, ?_⟩
  · have e : rationalToAdelicGL₅ L m (sc u.1) = Matrix.GeneralLinearGroup.scalar (Fin m) _ :=
      Matrix.GeneralLinearGroup.map_scalar (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) _
    show rationalToAdelicGL₅ L m (sc u.1) * g = g * rationalToAdelicGL₅ L m (sc u.1)
    rw [e]
    exact Matrix.GeneralLinearGroup.scalar_commute _ g
  · exact congrArg Units.val (MonoidHom.mem_ker.1 hu)


theorem finiteIndex_comap_of_finiteIndex {G G' : Type} [Group G] [Group G'] (f : G →* G') (H : Subgroup G') [H.FiniteIndex] :
    (H.comap f).FiniteIndex := by
  have h1 : (H.normalCore.comap f).FiniteIndex := by
    have : Finite (G' ⧸ H.normalCore) := Subgroup.finite_quotient_of_finiteIndex
    let g := (QuotientGroup.mk' H.normalCore).comp f
    have hk : g.ker = H.normalCore.comap f := by ext x; simp [g, QuotientGroup.eq_one_iff]
    rw [← hk]
    exact ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  exact Subgroup.finiteIndex_of_le (Subgroup.comap_mono H.normalCore_le)

section unit
variable {L : Fld} [NumberField L] {m : ℕ}

def localScalarOfUnit (w : Pl L) : (𝓞 L)ˣ →* GL (Fin m) (Fv L w) :=
  (Matrix.GeneralLinearGroup.scalar (Fin m)).comp
    (Units.map ((toV w).comp (algebraMap (𝓞 L) L)).toMonoidHom)

theorem norm_unit (w : Pl L) (u : (𝓞 L)ˣ) : ‖toV w ((u : 𝓞 L) : L)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (u : 𝓞 L)
  have h2 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L)
  have h3 : ‖toV w ((u : 𝓞 L) : L)‖ * ‖toV w (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L)‖ = 1 := by
    have e : ((u : 𝓞 L) : L) * (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := by norm_cast; simp
    rw [← norm_mul, ← map_mul, e, map_one, norm_one]
  nlinarith [norm_nonneg (toV w ((u : 𝓞 L) : L)), norm_nonneg (toV w (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L))]

theorem localScalarOfUnit_mem (w : Pl L) (u : (𝓞 L)ˣ) : localScalarOfUnit (m := m) w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  have : localScalarOfUnit (m := m) w u = SymplecticTransfer.dg fun _ => Units.map ((toV w).comp (algebraMap (𝓞 L) L)).toMonoidHom u := by
    ext i j; simp [localScalarOfUnit, SymplecticTransfer.dg, Matrix.scalar_apply]
  rw [this, SymplecticTransfer.diagonal_mem_integralGL_iff]
  intro _
  exact norm_unit w u

theorem cmpGL_ratGL_scalar (w : Pl L) (u : (𝓞 L)ˣ) :
    localComponentGL w (rationalToAdelicGL₅ L m (Matrix.GeneralLinearGroup.scalar (Fin m) (Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L) u))) =
      localScalarOfUnit w u := by
  ext i j
  by_cases h : i = j <;> simp [localComponentGL, rationalToAdelicGL₅, localScalarOfUnit, Matrix.scalar_apply, AutomorphicRepresentationsGL.ev_alg, h]


end unit

theorem unitLev : UnitLev := by
  intro L _ m J hJ
  have hfin : ∀ w, ((J w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin m))).FiniteIndex := fun w => by
    have hop : IsOpen (((J w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : Subgroup _) : Set (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) :=
      (hJ.1 w).1.preimage continuous_subtype_val
    have : Finite (SymplecticTransfer.IntegralGLSubgroup w (Fin m) ⧸ (J w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin m))) := Subgroup.quotient_finite_of_isOpen _ hop
    exact Subgroup.finiteIndex_of_finite_quotient
  let sK : ∀ w : Pl L, (𝓞 L)ˣ →* SymplecticTransfer.IntegralGLSubgroup w (Fin m) := fun w => MonoidHom.codRestrict (localScalarOfUnit w) _ (localScalarOfUnit_mem w)
  let Uw : Pl L → Subgroup (𝓞 L)ˣ := fun w => ((J w).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w (Fin m))).comap (sK w)
  have hUw : ∀ w, (Uw w).FiniteIndex := fun w => by
    have := hfin w
    exact finiteIndex_comap_of_finiteIndex _ _
  let T := hJ.2.toFinset
  refine ⟨⨅ w : T, Uw w.1, Subgroup.finiteIndex_iInf fun w => hUw w.1, fun u hu => ?_⟩
  simp only [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  rw [cmpGL_ratGL_scalar]
  by_cases hw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)
  · rw [hw]; exact localScalarOfUnit_mem w u
  · have hT : w ∈ T := hJ.2.mem_toFinset.2 hw
    exact Subgroup.mem_subgroupOf.1 (Subgroup.mem_iInf.1 hu ⟨w, hT⟩)


theorem valuationKernelBounds_of_pullG_cmp_unitLev (hI : IndBd) (hPk : GLLevelSPartGeometry) (hP : GeometricDatumPullback₂) (hC : Cmp) (hU : UnitLev) : Classicality.T.KernelCharacterBounds := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGLd hGood hAt hη hl r ν₀ ν hν hfi
  obtain ⟨pr, hpr, hS, hw, hG⟩ := hPk L m l Jl S hm hGood
  obtain ⟨sp, hsp1, hsp2, -, hsp3⟩ := QuotientSection.secOf (fun w => localComponentGL w) (fun g g' hg => GeneralLinearInducedModel.glExt L m hg)
    (UnitaryTraceFormula.ovP L l) pr hpr jp hAt.sur hAt.ker
  have hY := GeneralLinearInducedModel.nonempty_YG L m hm
  have kB := GeneralLinearInducedModel.isInducedAtEachLevel_GL Pk P.bare Jl jp hGLd.K hη hAt.iot hAt.lev hAt.ker pr hpr sp hsp1 hsp2 hsp3
  refine InducedFinitenessVanishing.finAllOf coef_holds (calc_holds twLaw_holds) (Pk.𝒟.sub ν.ker) (P.sub ν.ker) InvariantDownwardFamily.all InvariantDownwardFamily.emp _
    fun a ha j => ?_
  obtain ⟨κ, hκ, hev⟩ := kB a ha
  have := a.fin
  obtain ⟨Γ₀, hN, hF, φ, hφ1, hφ2⟩ := glCen hU L m hm Jl hGood.lev ν₀ ν hν hfi κ
  obtain ⟨c0, hc0⟩ := ProductCohomologyRetract.indBdN hI hP hC (rationalToAdelicGL₅ L m) (prodGL Jl) (levelAwayFromPrime l Jl) (levelArithmeticSubgroup l Jl) pr κ (bdG L m) _ hS hw hκ
    hG hY Γ₀ φ hφ2 j
  refine ⟨c0, fun n hn => ?_⟩
  obtain ⟨ev, hM⟩ := hev n hn
  obtain ⟨h1, h2⟩ := hc0 _ _ ev hM
  let e2 := groupCohomology.mapIso (B := indRep (P.sub ν.ker).bare ((Pk.𝒟.sub ν.ker).F n) a)
    (A := res (MonoidHom.inl _ _) (res φ.toMonoidHom (res Γ₀.subtype (indRep P.bare (Pk.𝒟.F n) a))))
    (MulEquiv.refl ν.ker) (LinearEquiv.refl _ (indRep P.bare (Pk.𝒟.F n) a).V)
    (fun g => LinearMap.ext fun v => by
      show (indRep P.bare (Pk.𝒟.F n) a).ρ g.1 v = (indRep P.bare (Pk.𝒟.F n) a).ρ (φ (g, 1)).1 v
      rw [hφ1]) j
  let EQ := (ProductCohomologyRetract.gcHc hC hY (indRep (P.sub ν.ker).bare ((Pk.𝒟.sub ν.ker).F n) a) j).symm.trans
    e2.toLinearEquiv.toEquiv
  refine ⟨fun hj => ?_, ?_, ?_⟩
  · have := h1 hj
    exact EQ.injective.subsingleton
  · have := (h2 a.fin).1
    exact Finite.of_equiv _ EQ.symm
  · exact (Nat.card_congr EQ).trans_le (h2 a.fin).2
end UnitLevelBound
end IntegralDuality
end
end
section

open NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open Classicality IntegralDuality.FunctionModelKernelOperator
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace UnitaryTopVanishing

set_option maxHeartbeats 3000000 in
theorem topS_unitary (hB : IntegralDuality.IndBd) (hP : IntegralDuality.UnitaryLevelSPartGeometry) : Classicality.T.ForallUnitaryData fun {_} L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp =>
    QuotientCohomologyVanishesAbove Pk.𝒞 P IntegralDuality.InvariantDownwardFamily.all (bdU L) (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) (𝒬.δ J) (𝒬.P J η c) := by
  intro _ L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hr hUnr hd hS₀ hS hA hη hl
  beta_reduce
  refine QuotientCohomologyBijection.topS_of_annihilated_modules Pk.𝒞 (l ^ ·) (𝒬.δ J) (𝒬.P J η c) Pk.hE.ct P _ _ _ (fun n X _ _ _ => ReductionBijection.homologyReduction_of Pk.hC n X) ?_
  intro n T0 a hKl hJa j hj
  obtain ⟨T, rfl⟩ : ∃ T : Finset (PlaceRankIndex q (2 * Rank.r)), (T : Set _) = T0 := ⟨T0.toFinite.toFinset, by simp⟩
  have ha : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ := by have := hKl.2; rwa [Pk.hC.I, Pk.hC.κ] at this
  have hJ' : ∀ x ∈ J, ∀ v : a.X, x • v = 0 := by rw [← Pk.hC.I]; exact hJa
  haveI := Pk.𝒞.add n
  have he := IntegralDuality.QuotientSection.fnId_of_reduction P (Pk.𝒞.F n) a (rationalToAdelicUnitary₂ L) (hU l S Jt).subtype ((𝒬.D n).lev (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n)))
    (J ^ Λ.κ n) ha (Pk.e n (ModuleCat.of A a.X)) (Pk.hC.inj n _) (fun f => Pk.hC.rng n _ f)
    (fun u x z => Pk.hC.nat n (ModuleCat.ofHom u) x z) (fun γ x z => Pk.hC.act n _ γ x z)
  obtain ⟨y, hy⟩ := RelationQuotientFunctor.ids_of (Pk.hE.ct n)
  obtain ⟨hI, k1, k2⟩ := hy (ModuleCat.of A a.X) a.fin
  have h0 : ∀ i (v : FX P (Pk.𝒞.F n) a), 𝒬.P J η c n i • v = 0 := by
    intro i v
    unfold GlobalLevelData.P
    rw [Finset.sum_smul]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hs := Pk.𝒞.smul n a.X (η b) v
    rw [DFunLike.congr_fun (Pk.hC.s n) (η b)] at hs
    have : (η b • LinearMap.id : a.X →ₗ[A] a.X) = 0 := LinearMap.ext fun v => hJ' _ (hη b) v
    rw [this, Classicality.CoefficientFunctorKernelLift.functorMap_zero₂] at hs
    rw [mul_comm (𝒬.o J n (η b)), mul_smul, ← hs, smul_zero]
  have hδ : ∀ i x (z : UUa L), IntegralDuality.QuotientSection.eQ (G := UUa L) P (Pk.𝒞.F n) a (J ^ Λ.κ n) ha (Pk.e n (ModuleCat.of A a.X))
      (((𝒬.δ J n i : (𝒬.R J n)ˣ) : 𝒬.R J n) • x) z = IntegralDuality.QuotientSection.eQ (G := UUa L) P (Pk.𝒞.F n) a (J ^ Λ.κ n) ha
      (Pk.e n (ModuleCat.of A a.X)) x (z * (hU l S Jt).subtype ((𝒬.D n).j (NormFunctor.diamondElementPi (Λ.u n) i))) := by
    intro i x z
    have hd' : Pk.e n (ModuleCat.of A a.X) ((𝒬.δ J n i : 𝒬.R J n) • x) z =
        Pk.e n (ModuleCat.of A a.X) x (z * ((hU l S Jt).subtype ((𝒬.D n).j (NormFunctor.diamondElementPi (Λ.u n) i))⁻¹)⁻¹) :=
      Pk.hC.dia n (ModuleCat.of A a.X) i x z
    rw [map_inv, inv_inv] at hd'
    exact congrArg (IntegralDuality.QuotientSection.qe a _ ha) hd'
  have he' := QuotientFunctionModel.fnIdQuo he hI k1 k2 h0 _ hδ T
  set Jl := LevelClosure.diagonalEnlargedSubgroup (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) (2 * Rank.r) (l ^ n)) (Λ.u n) (↑T : Set (PlaceRankIndex q (2 * Rank.r)))
    with hJldef
  have hdq : ∀ x ∈ (↑T : Set (PlaceRankIndex q (2 * Rank.r))), NormFunctor.diamondElementPi (Λ.u n) x ∈ NormFunctor.MaximalCompactAtQ (Λ.w n) (2 * Rank.r) := fun x _ =>
    (Subgroup.mem_pi _).2 fun i _ => by
      unfold NormFunctor.diamondElementPi
      by_cases hi : i = x.1
      · subst hi; rw [Pi.mulSingle_eq_same]; exact NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori (Λ.tw n x.1).unit x.2)
      · rw [Pi.mulSingle_eq_of_ne hi]; exact one_mem _
  have hlev : Subgroup.closure ((((𝒬.D n).lev (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) (2 * Rank.r) (l ^ n))).map (hU l S Jt).subtype : Set (UUa L)) ∪
      (fun i => (hU l S Jt).subtype ((𝒬.D n).j (NormFunctor.diamondElementPi (Λ.u n) i))) '' ↑T) =
      ((𝒬.D n).lev (Subgroup.pi Set.univ Jl)).map (hU l S Jt).subtype := by
    rw [← LevelClosure.lev_closure (𝒬.D n) (fun i => NormFunctor.IwahoriPowerSubgroup (v := Λ.w n i) (2 * Rank.r) (l ^ n)) (Λ.u n) ↑T NormFunctor.LevelFunctionEvaluation.iwahoriPowerSubgroupPi_le_maximalCompactAtQ hdq,
      MonoidHom.map_closure, Set.image_union, Set.image_image, Subgroup.coe_map]
  rw [hlev] at he'
  have hJl : ∀ i, Jl i ≤ SymplecticTransfer.IntegralGLSubgroup (Λ.w n i) (Fin (2 * Rank.r)) := fun i =>
    sup_le (WeightedShifting.ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ _) ((Subgroup.closure_le _).2 (by
      rintro g ⟨k, -, rfl⟩; exact WeightedShifting.ParahoricBlockLemmas.par_le _ (NormFunctor.IwahoriNormalityHecke.diagonalUnitAt_mem_iwahori (Λ.tw n i).unit k)))
  obtain ⟨pr, hpr, -⟩ := hP L l S₀ S Jt hUnr hS
  obtain ⟨sp, hsp, hcm⟩ := IntegralDuality.UnitaryLevelSectionAtL.exists_section_unitary hA hS₀ pr hpr
  have hs : SecD P (rationalToAdelicUnitary₂ L) (((𝒬.D n).lev (Subgroup.pi Set.univ Jl)).map (hU l S Jt).subtype) jp sp :=
    ⟨hA.iot, fun y => (hsp y).1, fun y => IntegralDuality.UnitaryLevelSectionAtL.mem_lev hd hS hS₀ n Jl _ (hsp y).2, hcm⟩
  have hK := IntegralDuality.UnitaryLevelSectionAtL.levEq (jp := jp) (P := P) hd hS hA n Jl hJl
  have hsm : ∀ (x : A) (v : FX P (Pk.𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) ↑T)) a),
      algebraMap A (𝒬.R J n) x • v = fm (Pk.𝒞.F n ⋙ idealQuotientRepFunctor (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) ↑T)) (x • LinearMap.id) v := by
    intro x v
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      have h1 : algebraMap A (𝒬.R J n) x • v = fm (Pk.𝒞.F n) (x • LinearMap.id) v := by
        rw [Pk.𝒞.smul n a.X x v, Pk.hC.s n]; rfl
      exact congrArg (Submodule.Quotient.mk (p := (relationIdealOn (𝒬.δ J n) (𝒬.P J η c n) ↑T • ⊤ :
        Submodule (𝒬.R J n) (FX P (Pk.𝒞.F n) a)))) h1
  have hM := indM_indRep he' hs hsm hK
  set J' := IntegralDuality.ChangedLevelShape.levelChangedAt (Λ.w n) Jl Jt
  set Sn := S ∪ Finset.univ.image (Λ.w n) ∪ Finset.univ.image (fun i => cP (Λ.w n i)) with hSndef
  have hSn : ∀ v, v ∈ Sn ↔ v ∈ S ∨ ∃ i, v = Λ.w n i ∨ v = cP (Λ.w n i) := by
    intro v
    simp only [hSndef, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ((hv | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨i, Or.inl rfl⟩
      · exact Or.inr ⟨i, Or.inr rfl⟩
    · rintro (hv | ⟨i, rfl | rfl⟩)
      · exact Or.inl (Or.inl hv)
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
  have hShp := IntegralDuality.ChangedLevelShape.shape_changedLevel hS (Λ.w n) (hd.inj n) Jl
    (fun i => ⟨Subgroup.isOpen_mono le_sup_left (WeightedShifting.IwahoriPowerSubgroupOpenCompact.isOpen_kone _), hJl i⟩)
    (fun i => ⟨(hd.off n i).1, fun e => (hd.off n i).2 i e⟩) Sn hSn
  obtain ⟨pr', hpr', hSP, hw', hG'⟩ := hP L l S₀ Sn J' hUnr hShp
  have hY := AutomorphicCohomology.GenericElementPlaces.nonempty_hermitian_lines L
  have hκ : ∀ k : unitaryProductLevel₂ J', pr' k.1 = 1 → kap P a jp (unitaryProductLevel₂ J') (fun k hk => ((hK k).1 hk).2) k = 1 := by
    intro k hk
    have h1 : jp k.1 = 1 := (hA.ker _).2 fun w hw => by
      have := hpr' k.1 w
      have hw0 : w ∈ S₀ := by rw [← Finset.mem_coe, hS₀]; exact hw
      rw [if_pos hw0, hk, map_one] at this
      exact this.symm
    rw [kap_apply]
    have h2 : (⟨jp k.1, P.le _ (((hK k.1).1 k.2).2)⟩ : P.Δ) = 1 := Subtype.ext h1
    rw [h2, map_one]
  obtain ⟨cb, hcb⟩ := hB A (UUq L) (UUa L) a.X (UnitaryLines L) (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J') _ _ pr'
    (kap P a jp (unitaryProductLevel₂ J') fun k hk => ((hK k).1 hk).2) (bdU L) (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L))
    hSP hw' hκ hG' hY j
  exact ((hcb _ _ _ hM).1 hj).2.1

end UnitaryTopVanishing
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

theorem unitaryCohomologyBounds_of_indBd_packU (hI : IndBd) (hPk : UnitaryLevelSPartGeometry) : Classicality.T.UnitaryCohomologyBounds := by
  intro _ L _ _ l q h _ U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hr hUnr hd hS₀ hS hA hη hl
  have hTop := UnitaryTopVanishing.topS_unitary hI hPk L l q h U Λ S S₀ Jt 𝒬 ix O A 𝒢 σ J η c Pk P jp hr hUnr hd hS₀ hS hA hη hl
  obtain ⟨pr, hpr, hSP, hw, hG⟩ := hPk L l S₀ S Jt hUnr hS
  have hpr' : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then unitaryLocalComponent w g else 1 := fun g w => by
    rw [hpr]; exact if_congr (by rw [← Finset.mem_coe, hS₀]) rfl rfl
  obtain ⟨sp, hsp, hcm⟩ := UnitaryLevelSectionAtL.exists_section_unitary hA hS₀ pr hpr
  have hY := AutomorphicCohomology.GenericElementPlaces.nonempty_hermitian_lines L
  have kB := UnitaryInducedModel.induced_cohomology_unitary_level Pk P.bare jp hd hη hA.iot hA.lev hA.ker pr hpr' sp (fun y => (hsp y).1) (fun y => (hsp y).2) hcm
  obtain ⟨h1, h2, -⟩ := InducedFinitenessVanishing.finAll_ind coef_holds (calc_holds twLaw_holds) hI Pk.𝒟 P (bdU L)
    (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L)) (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jt) _ _ pr hSP hw hG hY kB
  exact ⟨h1 _ hY, h2, hTop⟩
end IntegralDuality

end
end
section

open ChangeOfWeight Classicality NumberField
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open NormFunctor (IwahoriPowerSubgroupPi)

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FunctionModelSection
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m))
  {A : Type} [CommRing A] (I : Ideal A) {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ)
  (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R I)) (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ I n X))

theorem fnId (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (n : ℕ) (a : FiniteCoefficientModule A P.Δ)
    (hI : (I ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) :
    IntegralDuality.FunctionModelKernelOperator.FnId P (𝒞.F n) a (rationalToAdelicGL₅ L m) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
      (IntegralDuality.QuotientSection.eQ P (𝒞.F n) a (I ^ Λ.κ n) hI (e n (ModuleCat.of A a.X) : _ →+ (GLa L m → _))) := by
  have h := IntegralDuality.QuotientSection.fnId_of_reduction P (𝒞.F n) a (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m)) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)))
    (I ^ Λ.κ n) hI (e n (ModuleCat.of A a.X) : _ →+ (GLa L m → _)) (hC.inj n _) (fun f => hC.rng n _ f)
    (fun u x z => hC.nat n (ModuleCat.ofHom u) x z) (fun γ x z => hC.act n _ γ x z)
  rwa [Subgroup.map_id] at h

theorem exists_commutingSection_GL {J : NormFunctor.LvJ L m} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} (jp : GLa L m →* 𝒢) (hA : GeneralLinearAtP l jp J P)
    (hG : GeneralLinearGlobalData 𝒬 J ix) (pr : GLa L m →* GLa L m)
    (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1) (n : ℕ) :
    ∃ sp : 𝒢 →* GLa L m, IntegralDuality.FunctionModelKernelOperator.SecD P (rationalToAdelicGL₅ L m) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))) jp sp := by
  classical
  obtain ⟨sp, hsec, hoff, -, hcm⟩ := IntegralDuality.QuotientSection.secOf (fun w => localComponentGL (E := L) (ι := Fin m) w)
    (fun g g' h => UnitaryCusps.GeneralLinearApproximation.gl_ext h) (UnitaryTraceFormula.ovP L l) pr hpr jp hA.sur hA.ker
  refine ⟨sp, ⟨hA.iot, hsec, fun y => ⟨?_, ?_⟩, hcm⟩⟩
  · rw [hG.K]
    refine Subgroup.mem_iInf.2 fun w => ?_
    rw [Subgroup.mem_comap]
    show (localComponentGL w) (sp y) ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J w)
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos hw]; exact Subgroup.mem_top _
    · rw [if_neg hw, hoff y w hw]; exact one_mem _
  · show (𝒬.D n).p (sp y) ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)
    have : (𝒬.D n).p (sp y) = 1 := funext fun i => by
      rw [hG.proj, hoff y _ (hG.off n i).1]; rfl
    rw [this]; exact one_mem _
end IntegralDuality.FunctionModelSection
end
end
section

open ChangeOfWeight Classicality NumberField
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open NormFunctor (IwahoriPowerSubgroupPi)
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.InducedRestrictionGL

def resRep {Λ A K X : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] [Group K] [AddCommGroup X] [Module A X]
    [Module Λ X] [IsScalarTower Λ A X] (κ : Representation A K X) : Representation Λ K X where
  toFun k := (κ k).restrictScalars Λ
  map_one' := by ext v; simp
  map_mul' x y := by ext v; simp

theorem resRep_apply {Λ A K X : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] [Group K] [AddCommGroup X] [Module A X]
    [Module Λ X] [IsScalarTower Λ A X] (κ : Representation A K X) (k : K) (v : X) : resRep (Λ := Λ) κ k v = κ k v := rfl

theorem indM_resRep {Λ A T Γ 𝒢 M : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] [CommRing T] [Algebra A T] [Algebra Λ T]
    [IsScalarTower Λ A T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M]
    {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {κ : Representation A K M} {𝓜 : Rep.{0} T Γ} {ev : 𝓜.V →+ (𝒢 → M)}
    (h : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) : AutomorphicCohomology.IsInducedFunctionModule ι K (resRep (Λ := Λ) κ) 𝓜 ev :=
  ⟨h.inj, h.rng, h.act, fun c x => by
    rw [IsScalarTower.algebraMap_apply Λ A T, h.sca]
    exact funext fun g => algebraMap_smul A c (ev x g)⟩

variable {L : CharactersWithLocalConditions.Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} (𝒬 : GlobalLevelData Λ m (GLa L m))
  {A : Type} [CommRing A] (I : Ideal A) {𝒢 σ : Type} [Group 𝒢] (P : HeckeMonoidDatum (GLq L m) 𝒢 σ)
  (𝒞 : PrimeToPFunctor A (GLq L m) U (𝒬.R I)) (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (AdelicGLBiSet L m → CoefficientReduction Λ I n X))

theorem indRep_induced_GL (hC : IsC 𝒬 I (GLq L m) (AdelicGLBiSet L m) 𝒞 e) (n : ℕ) (a : FiniteCoefficientModule A P.Δ)
    (hI : (I ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥) (sp : 𝒢 →* GLa L m) (jp : GLa L m →* 𝒢)
    (hs : IntegralDuality.FunctionModelKernelOperator.SecD P (rationalToAdelicGL₅ L m) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))) jp sp)
    [Algebra A (𝒬.R I n)] (hAR : ∀ c, algebraMap A (𝒬.R I n) c = 𝒬.o I n c) :
    AutomorphicCohomology.IsInducedFunctionModule (rationalToAdelicGL₅ L m) ((𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) ⊓ P.K.comap jp)
      (IntegralDuality.FunctionModelKernelOperator.kap P a jp _ fun k hk => hk.2) (indRep P (𝒞.F n) a)
      (IntegralDuality.FunctionModelKernelOperator.ev P (𝒞.F n) a (IntegralDuality.QuotientSection.eQ P (𝒞.F n) a (I ^ Λ.κ n) hI (e n (ModuleCat.of A a.X) : _ →+ (GLa L m → _))) jp) :=
  IntegralDuality.FunctionModelKernelOperator.indM_indRep (IntegralDuality.FunctionModelSection.fnId 𝒬 I P 𝒞 e hC n a hI) hs
    (fun c v => by rw [𝒞.smul n, hAR, hC.s n]) fun g => Iff.rfl
end IntegralDuality.InducedRestrictionGL
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open ChangeOfWeight CategoryTheory MvPolynomial Classicality
open scoped Classical

namespace IntegralDuality
namespace ConeAnnihilationTwist
variable {A R₁ R₂ Γ 𝒢 σ : Type} [CommRing A] [CommRing R₁] [CommRing R₂] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  {F₁ : ModuleCat.{0} A ⥤ Rep.{0} R₁ Γ} {F₂ : ModuleCat.{0} A ⥤ Rep.{0} R₂ Γ} (u : ∀ X, (F₁.obj X).V →+ (F₂.obj X).V)
  (hn : ∀ {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, u Y ((F₁.map f).hom v) = (F₂.map f).hom (u X v))
  (κ : 𝒢 →* Aˣ) {M M' : FiniteCoefficientModule A P.Δ} (L : M.X →ₗ[A] M'.X) (hL : ∀ δ v, M'.act δ (L v) = (((κ (δ : 𝒢))⁻¹ : Aˣ) : A) • L (M.act δ v))
include hn in
theorem un {N N' : Type} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] (φ : N →ₗ[A] N') (v) :
    u (ModuleCat.of A N') (fm F₁ φ v) = fm F₂ φ (u (ModuleCat.of A N) v) := hn (ModuleCat.ofHom φ) v
include hL in
theorem lin_eq (g : 𝒢) (δ : P.Δ) : M'.act δ ∘ₗ ((κ (g * δ) : A) • L) = ((κ g : A) • L) ∘ₗ M.act δ := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, hL, smul_smul]
  congr 1
  rw [map_mul, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
include hn hL
def twistedInducedMap : IndS P F₁ M →+ IndS P F₂ M' where
  toFun f := ⟨fun g => fm F₂ ((κ g : A) • L) (u _ (f.1 g)), fun k hk g => by
    show fm F₂ (M'.act ⟨k, P.le k hk⟩) (fm F₂ ((κ (g * k) : A) • L) (u _ (f.1 (g * k)))) = fm F₂ ((κ g : A) • L) (u _ (f.1 g))
    rw [functorMap_comp₂]
    refine (congrArg (fun φ => fm F₂ φ (u _ (f.1 (g * k)))) (lin_eq P κ L hL g ⟨k, P.le k hk⟩)).trans ?_
    rw [← functorMap_comp₂, ← un u hn]
    exact congrArg _ (congrArg _ (f.2 k hk g))⟩
  map_zero' := Subtype.ext (funext fun g => by
    show fm F₂ _ (u _ 0) = 0
    rw [map_zero, map_zero])
  map_add' f f' := Subtype.ext (funext fun g => by
    show fm F₂ _ (u _ (f.1 g + f'.1 g)) = fm F₂ _ (u _ (f.1 g)) + fm F₂ _ (u _ (f'.1 g))
    rw [map_add, map_add])
theorem twistedInducedMap_val (f : IndS P F₁ M) (g : 𝒢) : (twistedInducedMap P u hn κ L hL f).1 g = fm F₂ ((κ g : A) • L) (u _ (f.1 g)) := rfl
theorem twistedInducedMap_indU (a : σ) (f : IndS P F₁ M) : twistedInducedMap P u hn κ L hL (indU P F₁ M a f) = indU P F₂ M' a (twistedInducedMap P u hn κ L hL f) :=
  Subtype.ext (funext fun g => by
    show fm F₂ _ (u _ (∑ x ∈ P.rep a, fm F₁ (M.act x) (f.1 (g * x)))) =
      ∑ x ∈ P.rep a, fm F₂ (M'.act x) (fm F₂ ((κ (g * x) : A) • L) (u _ (f.1 (g * x))))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [un u hn, functorMap_comp₂, functorMap_comp₂, lin_eq P κ L hL])
theorem twistedInducedMap_indG (hr : ∀ X γ v, u X ((F₁.obj X).ρ γ v) =
      fm F₂ ((((κ (P.ι γ))⁻¹ : Aˣ) : A) • (LinearMap.id : X →ₗ[A] X)) ((F₂.obj X).ρ γ (u X v)))
    (γ : Γ) (f : IndS P F₁ M) : twistedInducedMap P u hn κ L hL (inducedLeftTranslation P F₁ M γ f) = inducedLeftTranslation P F₂ M' γ (twistedInducedMap P u hn κ L hL f) :=
  Subtype.ext (funext fun g => by
    show fm F₂ ((κ g : A) • L) (u _ ((F₁.obj _).ρ γ (f.1 (P.ι γ⁻¹ * g)))) =
      (F₂.obj _).ρ γ (fm F₂ ((κ (P.ι γ⁻¹ * g) : A) • L) (u _ (f.1 (P.ι γ⁻¹ * g))))
    rw [hr, functorMap_comp₂, ← functorMap_rho]
    refine congrArg (fun φ => fm F₂ φ _) (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, map_mul, map_inv,
      Units.val_mul])
theorem twistedInducedMap_indA (ρ₀ : R₁ →+* R₂) (hs : ∀ X (r : R₁) v, u X (r • v) = ρ₀ r • u X v) (c : MvPolynomial σ R₁) :
    ∀ f, twistedInducedMap P u hn κ L hL (indA P F₁ M c f) = indA P F₂ M' (MvPolynomial.map ρ₀ c) (twistedInducedMap P u hn κ L hL f) := by
  induction c using MvPolynomial.induction_on with
  | C r =>
    intro f
    rw [map_C, ← algebraMap_eq, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => by
      show fm F₂ _ (u _ (r • f.1 g)) = ρ₀ r • fm F₂ _ (u _ (f.1 g))
      rw [hs, map_smul])
  | add p q hp hq => intro f; simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p a hp =>
    intro f
    rw [(MvPolynomial.map ρ₀).map_mul, map_X, map_mul (indA P F₁ M), map_mul (indA P F₂ M'), Module.End.mul_apply,
      Module.End.mul_apply, hp, indA_X, indA_X, twistedInducedMap_indU]
end ConeAnnihilationTwist
end IntegralDuality

open ChangeOfWeight Filter CategoryTheory MvPolynomial Classicality
open scoped Classical

namespace IntegralDuality
namespace ConeAnnihilationTwist
open ConeAnnihilationTwist
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {𝒳 𝒴 : PrimeToPFunctor A Γ U R} (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (ρ : ∀ n, R n →+* R n)
  (u : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V)
  (hn : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, u n Y (((𝒳.F n).map f).hom v) = ((𝒴.F n).map f).hom (u n X v))
  (hs : ∀ n X (r : R n) v, u n X (r • v) = ρ n r • u n X v) (κ : 𝒢 →* Aˣ)
  (hr : ∀ n X γ v, u n X (((𝒳.F n).obj X).ρ γ v) =
    fm (𝒴.F n) ((((κ (P.ι γ))⁻¹ : Aˣ) : A) • (LinearMap.id : X →ₗ[A] X)) (((𝒴.F n).obj X).ρ γ (u n X v)))
  {M M' : ProfiniteCoefficientModule A P.Δ} (L : ∀ i, (M.q i).X →ₗ[A] (M'.q i).X)
  (hL : ∀ i δ v, (M'.q i).act δ (L i v) = (((κ (δ : 𝒢))⁻¹ : Aˣ) : A) • L i ((M.q i).act δ v))
def phi (n i : ℕ) : IndS P (𝒳.F n) (M.q i) →+ IndS P (𝒴.F n) (M'.q i) := twistedInducedMap P (u n) (hn n) κ (L i) (hL i)
def twistedTowerMap : TowerKillingTransfer.TM (fun n c c' => c' = MvPolynomial.map (ρ n) c) (𝒳.cy P 𝒜 ℬ M) (𝒴.cy P 𝒜 ℬ M') where
  f n i j := InducedCochainScalarMaps.cochP 𝒜.fr ℬ.fr (N₁ := indRep P (𝒳.F n) (M.q i)) (N₂ := indRep P (𝒴.F n) (M'.q i))
    (phi P u hn κ L hL n i) (fun γ v => twistedInducedMap_indG P (u n) (hn n) κ (L i) (hL i) (hr n) γ v) j
  comm n i j v := InducedCochainScalarMaps.cochainPostcomp_comm_d _ _ _ _ j v
  cm n i c c' hc j v := by
    subst hc
    exact InducedCochainScalarMaps.cochainPostcomp_smul _ _ _ _ j c _ (fun v => twistedInducedMap_indA P (u n) (hn n) κ (L i) (hL i) (ρ n) (hs n) c v) v
theorem functorMap_id_apply₅ {R₀ Γ₀ : Type} [CommRing R₀] [Group Γ₀] (F : ModuleCat.{0} A ⥤ Rep.{0} R₀ Γ₀) {N : Type} [AddCommGroup N] [Module A N] (v) :
    fm F (LinearMap.id : N →ₗ[A] N) v = v := by
  unfold fm; rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]; rfl
section inv
variable (ρ' : ∀ n, R n →+* R n) (u' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)
  (hn' : ∀ n {X Y : ModuleCat.{0} A} (f : X ⟶ Y) v, u' n Y (((𝒴.F n).map f).hom v) = ((𝒳.F n).map f).hom (u' n X v))
  (κ' : 𝒢 →* Aˣ) (L' : ∀ i, (M'.q i).X →ₗ[A] (M.q i).X)
  (hL' : ∀ i δ v, (M.q i).act δ (L' i v) = (((κ' (δ : 𝒢))⁻¹ : Aˣ) : A) • L' i ((M'.q i).act δ v))
  (huu : ∀ n X v, u' n X (u n X v) = v) (hκ : ∀ g, (κ' g : A) * κ g = 1) (hLL : ∀ i v, L' i (L i v) = v)
include huu hκ hLL
theorem phi_inv (n i : ℕ) (f) : phi P u' hn' κ' L' hL' n i (phi P u hn κ L hL n i f) = f :=
  Subtype.ext (funext fun g => by
    show fm (𝒳.F n) ((κ' g : A) • L' i) (u' n _ (fm (𝒴.F n) ((κ g : A) • L i) (u n _ (f.1 g)))) = f.1 g
    rw [un (u' n) (hn' n), huu, functorMap_comp₂]
    refine (congrArg (fun φ => fm (𝒳.F n) φ (f.1 g)) (LinearMap.ext fun v => ?_)).trans (functorMap_id_apply₅ _ _)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, hLL, LinearMap.id_apply]
    rw [mul_comm, hκ, one_smul])
theorem twistedTowerMap_left_inverse (hs' : ∀ n X (r : R n) v, u' n X (r • v) = ρ' n r • u' n X v)
    (hr' : ∀ n X γ v, u' n X (((𝒴.F n).obj X).ρ γ v) =
      fm (𝒳.F n) ((((κ' (P.ι γ))⁻¹ : Aˣ) : A) • (LinearMap.id : X →ₗ[A] X)) (((𝒳.F n).obj X).ρ γ (u' n X v))) (n i j : ℕ) (v) :
    (twistedTowerMap P 𝒜 ℬ ρ' u' hn' hs' κ' hr' L' hL').f n i j ((twistedTowerMap P 𝒜 ℬ ρ u hn hs κ hr L hL).f n i j v) = v :=
  Subtype.ext (funext fun y => phi_inv P u hn κ L hL u' hn' κ' L' hL' huu hκ hLL n i (v.1 y))
end inv
section kil
variable {R' : ℕ → Type} [∀ n, CommRing (R' n)] {T : ComplexTower₂ R} {T' : ComplexTower₂ R'} {Pr : ∀ n, R n → R' n → Prop} {Q : ∀ n, R' n → R n → Prop}
theorem cone_inv (F : TowerKillingTransfer.TM Pr T T') (G : TowerKillingTransfer.TM Q T' T) (hGF : ∀ n i j v, G.f n i j (F.f n i j v) = v)
    (θ : ∀ n, R n) (θ' : ∀ n, R' n) (h : ∀ n, Pr n (θ n) (θ' n)) (h' : ∀ n, Q n (θ' n) (θ n)) (n i j : ℕ) (v) :
    (G.cone θ' θ h').f n i j ((F.cone θ θ' h).f n i j v) = v := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext (hGF n i j a) ?_
  cases j with
  | zero => exact Subsingleton.elim (α := PUnit) _ _
  | succ k => exact hGF n i k b
theorem kil_cone_iff_of_semilinear_inverse (F : TowerKillingTransfer.TM Pr T T') (G : TowerKillingTransfer.TM Q T' T) (hGF : ∀ n i j v, G.f n i j (F.f n i j v) = v)
    (hFG : ∀ n i j v, F.f n i j (G.f n i j v) = v) (θ : ∀ n, R n) (θ' : ∀ n, R' n) (h : ∀ n, Pr n (θ n) (θ' n))
    (h' : ∀ n, Q n (θ' n) (θ n)) (b : ∀ n, R n) (b' : ∀ n, R' n) (hb : ∀ n, Pr n (b n) (b' n)) (hb' : ∀ n, Q n (b' n) (b n))
    (j : ℕ) : (T.cone θ).KillsCohomology₂ U j b ↔ (T'.cone θ').KillsCohomology₂ U j b' := by
  rw [TowerKillingTransfer.kills_iff_eventually_killsCohomologyAt, TowerKillingTransfer.kills_iff_eventually_killsCohomologyAt]
  constructor
  · intro hk i
    filter_upwards [hk i] with n hn
    refine TowerKillingTransfer.transfer _ _ (fun _ : Unit => (G.cone θ' θ h').additiveChainMapAt n i) (fun _ => (F.cone θ θ' h).additiveChainMapAt n i) (b n) (b' n) j
      (fun z => ?_) hn
    simp only [Finset.univ_unique, Finset.sum_singleton, TowerKillingTransfer.TM.additiveChainMapAt]
    rw [(F.cone θ θ' h).cm n i _ _ (hb n)]
    exact congrArg _ (cone_inv G F hFG θ' θ h' h n i j z)
  · intro hk i
    filter_upwards [hk i] with n hn
    refine TowerKillingTransfer.transfer _ _ (fun _ : Unit => (F.cone θ θ' h).additiveChainMapAt n i) (fun _ => (G.cone θ' θ h').additiveChainMapAt n i) (b' n) (b n) j
      (fun z => ?_) hn
    simp only [Finset.univ_unique, Finset.sum_singleton, TowerKillingTransfer.TM.additiveChainMapAt]
    rw [(G.cone θ' θ h').cm n i _ _ (hb' n)]
    exact congrArg _ (cone_inv F G hGF θ θ' h h' n i j z)
end kil
end ConeAnnihilationTwist
end IntegralDuality
end
end
section

open ChangeOfWeight Classicality
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL)
open NormFunctor (LvJ levelAwayFromPrime IwahoriPowerSubgroupPi piQ)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CharacterOnCosets
def ChiOp : Prop := ∀ (L : Fld) [NumberField L] (m l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (𝒬 : GlobalLevelData Λ m (GLa L m)) (Jl : LvJ L m) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (O : Type) [CommRing O] (χ : GLa L m →* Oˣ),
  0 < m → GeneralLinearGlobalData 𝒬 Jl ix → (∀ g ∈ levelAwayFromPrime l Jl, χ g = 1) → ∀ n i, ∀ h ∈ 𝒬.X n i,
    χ h = χ (localToAdelicGL (ix n i).1 (if (ix n i).2.2 then UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1 else (UnitaryTraceFormula.tk (ix n i).1 m (ix n i).2.1)⁻¹))
def CharacterCosetProduct : Prop := ∀ (L : Fld) [NumberField L] (m l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (𝒬 : GlobalLevelData Λ m (GLa L m)) (Jl : LvJ L m) (ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool) (O : Type) [CommRing O] (χ : GLa L m →* Oˣ),
  0 < m → GeneralLinearGlobalData 𝒬 Jl ix → (∀ g ∈ levelAwayFromPrime l Jl, χ g = 1) → ∀ n (i : Fin q) (S : Finset (Fin m)) (Y : Multiset (GLa L m)),
    (𝒬.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (piQ (Λ.π n) i S) Y → ∀ h ∈ Y, χ h = ∏ a ∈ S, χ ((𝒬.D n).j (piQ (Λ.π n) i {a}))
end CharacterOnCosets
end IntegralDuality
end
end
