import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriOperators.Statements
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.MatrixUltralimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommutingOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ChebotarevSplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.SystemFromLevels
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.InvariantsModuloIdeals
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.ProductGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.HeckeSublevelComparison
open FramedDeformation.LocalFactorTranslation

variable {Γ ι A : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [CommRing A] {U V : Subgroup Γ} {γ : Γ}
  (hVU : V ≤ U) (hV : ∀ z ∈ V, γ⁻¹ * z * γ ∈ U → γ⁻¹ * z * γ ∈ V)
  (hdec : ∀ u ∈ U, ∃ x ∈ V, ∃ k ∈ U, u = x * k ∧ Commute k γ)

def cmV : V ⧸ TameTaylorWilesSystems.cap V V γ → U ⧸ TameTaylorWilesSystems.cap U U γ :=
  fun c => QuotientGroup.mk ⟨c.out, hVU c.out.2⟩

include hV in
theorem inv_mul_mem_cap_iff (x y : V) : ((⟨x, hVU x.2⟩ : U)⁻¹ * ⟨y, hVU y.2⟩ ∈ TameTaylorWilesSystems.cap U U γ) ↔ x⁻¹ * y ∈ TameTaylorWilesSystems.cap V V γ := by
  rw [mem_cap_iff_conj_mem, mem_cap_iff_conj_mem]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  exact ⟨fun h => hV _ (V.mul_mem (V.inv_mem x.2) y.2) h, fun h => hVU h⟩

include hV in
theorem cosetMap_mk (x : V) : cmV (γ := γ) hVU (QuotientGroup.mk x : V ⧸ TameTaylorWilesSystems.cap V V γ) =
    (QuotientGroup.mk ⟨x, hVU x.2⟩ : U ⧸ TameTaylorWilesSystems.cap U U γ) :=
  QuotientGroup.eq.mpr ((inv_mul_mem_cap_iff hVU hV _ _).mpr
    (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x : V ⧸ TameTaylorWilesSystems.cap V V γ))))

include hV hdec in
theorem cosetMap_bijective : Function.Bijective (cmV (γ := γ) hVU) := by
  refine ⟨fun c1 c2 h => ?_, fun c' => ?_⟩
  · rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.mpr ((inv_mul_mem_cap_iff hVU hV _ _).mp (QuotientGroup.eq.mp h))
  · induction c' using QuotientGroup.induction_on with
    | H u =>
      obtain ⟨x, hx, k, hk, hu, hc⟩ := hdec u u.2
      refine ⟨QuotientGroup.mk ⟨x, hx⟩, ?_⟩
      rw [cosetMap_mk hVU hV]
      refine QuotientGroup.eq.mpr ?_
      rw [mem_cap_iff_conj_mem]
      have e1 : ((⟨x, hVU hx⟩ : U)⁻¹ * u : U) = k := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hu, inv_mul_cancel_left]
      rw [e1, mul_assoc, hc.eq, inv_mul_cancel_left]
      exact hk

include hVU hV hdec in
theorem hk_sublevel_eq_hk {Δ : Subgroup Γ} {τ : Γ → Matrix ι ι A} (hrep : TameTaylorWilesSystems.RepOn U τ)
    (htinv : ∀ t ∈ U, γ⁻¹ * t * γ ∈ U → τ (γ⁻¹ * t * γ) = τ t) [hfin : Finite (V ⧸ TameTaylorWilesSystems.cap V V γ)]
    {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ) : TameTaylorWilesSystems.hk V V τ γ f = TameTaylorWilesSystems.hk U U τ γ f := by
  let e := Equiv.ofBijective _ (cosetMap_bijective hVU hV hdec)
  have := Fintype.ofFinite (V ⧸ TameTaylorWilesSystems.cap V V γ)
  have : Finite (U ⧸ TameTaylorWilesSystems.cap U U γ) := Finite.of_equiv _ e
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U γ)
  simp only [TameTaylorWilesSystems.hk]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (QuotientGroup.mk (e c).out : U ⧸ TameTaylorWilesSystems.cap U U γ) = QuotientGroup.mk ⟨(c.out : Γ), hVU c.out.2⟩ :=
    QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1.symm
  rw [mem_cap_iff_conj_mem] at h2
  set a : Γ := (c.out : Γ) with ha
  set b : Γ := ((e c).out : Γ) with hb
  have haU : a ∈ U := hVU c.out.2
  have hbU : b ∈ U := (e c).out.2
  have ht : a⁻¹ * b ∈ U := U.mul_mem (U.inv_mem haU) hbU
  have h2' : γ⁻¹ * (a⁻¹ * b) * γ ∈ U := by simpa using h2
  have hτb : τ b = τ a * τ (a⁻¹ * b) := by rw [← hrep.2 a haU _ ht]; congr 1; group
  funext x
  simp only [TameTaylorWilesSystems.sh, LinearMap.coe_mk, AddHom.coe_mk]
  have e3 : x * b * γ = x * a * γ * (γ⁻¹ * (a⁻¹ * b) * γ) := by group
  rw [e3, hτb, ← Matrix.mulVec_mulVec, ← htinv _ ht h2', hf.2 _ h2']

end FramedDeformation.HeckeSublevelComparison
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.HeckeLevelAndCoefficientChange
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelProjectionHom FramedDeformation.DefiniteIwahoriStatements

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  {U₀ : Set (Ideal Zb)} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {u : ℕ → Ql l} {φ : G} {e : ℕ}
  (hW : IwahoriOperatorData 𝒜 U₀ w ϖ u φ e) (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T)
include hW hD hQ

omit hD in
theorem proj_iwahoriElement_eq_one (j : ℕ) : prG 𝒜 Q (gam 𝒜 w ϖ j) = 1 :=
  funext fun i => hW.apart q Q n hQ i _

theorem iwahoriElement_comm_inclusion (j : ℕ) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) : Commute (prI 𝒜 Q g) (gam 𝒜 w ϖ j) := by
  refine Commute.symm (Commute.list_prod_right _ _ fun x hx => ?_)
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact 𝒜.Fc.cm _ (FramedDeformation.LevelPlacesApart.goodPlace_wQ (hD := hD) (hQ := hQ) i) _ _ (hW.apart q Q n hQ i _)

theorem hk_Ulv_eq_hk (j : Fin (m + 1)) {A : Type} [CommRing A] (σ : OE E →+* A) {f : 𝒜.Γ → 𝒜.ι₀ → A}
    (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U fun g => (𝒜.τ g).map σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) f := by
  have hg := FramedDeformation.LevelPlacesApart.goodPlace_wQ (hD := hD) (hQ := hQ)
  have hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j) :=
    fun i j h => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne (hD := hD) (hQ := hQ) h
  have hfin : Finite (Ulv 𝒜 Q ⧸ TameTaylorWilesSystems.cap (Ulv 𝒜 Q) (Ulv 𝒜 Q) (gam 𝒜 w ϖ j)) :=
    (hW.okL q Q n hQ j (Nat.lt_succ_iff.mp j.2)).1
  refine FramedDeformation.HeckeSublevelComparison.hk_sublevel_eq_hk inf_le_left (fun z hz hz' => ?_) (fun x hx => ?_) (FramedDeformation.LocalLevelAction.repOn_map_of_le σ _ le_rfl)
    (fun t ht ht' => ?_) (hfin := hfin) hf
  · refine (mem_Ulv_iff 𝒜 Q _).2 ⟨hz', ?_⟩
    rw [map_mul, map_mul, map_inv, proj_iwahoriElement_eq_one hW hQ, ((mem_Ulv_iff 𝒜 Q z).1 hz).2]
    try simp
  · have hk : prG 𝒜 Q x ∈ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m :=
      (Subgroup.mem_pi _).2 fun i _ => 𝒜.Fc.pU _ (hg i) x hx
    have hpr : prG 𝒜 Q (prI 𝒜 Q (prG 𝒜 Q x)) = prG 𝒜 Q x := funext fun j => prI_single hg hap _ j
    refine ⟨x * (prI 𝒜 Q (prG 𝒜 Q x))⁻¹, (mem_Ulv_iff 𝒜 Q _).2 ⟨𝒜.U.mul_mem hx (𝒜.U.inv_mem (prI_mem hg _ hk)), ?_⟩,
      prI 𝒜 Q (prG 𝒜 Q x), prI_mem hg _ hk, (inv_mul_cancel_right _ _).symm, iwahoriElement_comm_inclusion hW hD hQ j _⟩
    rw [map_mul, map_inv, hpr, mul_inv_cancel]
  · exact congrArg (fun M => Matrix.map M σ) (hW.conjInvariant t ht _ ht')

omit hD hQ in
theorem map_coeff_heckeOperator_eq (j : Fin (m + 1)) {A : Type} [CommRing A] (σ : OE E →+* A) (f : 𝒜.Γ → 𝒜.ι₀ → OE E) :
    TameTaylorWilesSystems.pf σ (opW 𝒜 w ϖ 𝒜.U j f) = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) (TameTaylorWilesSystems.pf σ f) := by
  have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
  have hfin := (hW.okU j hj).1
  unfold opW
  rw [if_pos hj]
  exact FramedDeformation.LocalLevelAction.pushforward_hecke 𝒜.U 𝒜.τ _ σ f

end FramedDeformation.HeckeLevelAndCoefficientChange
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.LevelComparisonStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.DefiniteIwahoriStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

structure ExtendedLevelModuleData (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (w : TameTaylorWilesSystems.Pl D.L) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) {q : ℕ} (Q : TaylorWilesPrimes q) (A : Type)
    [CommRing A] (σ : OE E →+* A) : Type where
  act : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →ₐ[A] Module.End A (FormsOfLevelOverRing 𝒜 Q σ)
  eX : ∀ i (v : FormsOfLevelOverRing 𝒜 Q σ), (act (MvPolynomial.X (Sum.inl i)) v : 𝒜.Γ → 𝒜.ι₀ → A) =
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ)
      (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) v
  eU : ∀ (j : Fin (m + 1)) (v : FormsOfLevelOverRing 𝒜 Q σ), (act (MvPolynomial.X (Sum.inr j)) v : 𝒜.Γ → 𝒜.ι₀ → A) =
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖ j) v
  ρ : Representation A (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (FormsOfLevelOverRing 𝒜 Q σ)
  eρ : ∀ g (v : FormsOfLevelOverRing 𝒜 Q σ) x, (ρ g v : 𝒜.Γ → 𝒜.ι₀ → A) x = (v : 𝒜.Γ → 𝒜.ι₀ → A) (x * prI 𝒜 Q g)
  lin : ∀ g p v, ρ g (act p v) = act p (ρ g v)

def ExtendedLevelModuleData.N {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type}
    [CommRing A] {σ : OE E →+* A} (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : Type := FormsOfLevelOverRing 𝒜 Q σ
instance ExtendedLevelModuleData.addCommGroup₂ {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type}
    [CommRing A] {σ : OE E →+* A} (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : AddCommGroup nd.N :=
  inferInstanceAs (AddCommGroup (FormsOfLevelOverRing 𝒜 Q σ))
instance ExtendedLevelModuleData.mod {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type}
    [CommRing A] {σ : OE E →+* A} (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : Module (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) nd.N :=
  Module.compHom (FormsOfLevelOverRing 𝒜 Q σ) nd.act.toRingHom
def ExtendedLevelModuleData.rho {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type}
    [CommRing A] {σ : OE E →+* A} (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) :
    Representation (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) nd.N where
  toFun g := { toFun := nd.ρ g, map_add' := map_add (nd.ρ g), map_smul' := fun p v => nd.lin g p v }
  map_one' := LinearMap.ext fun v => LinearMap.congr_fun (map_one nd.ρ) v
  map_mul' g h := LinearMap.ext fun v => LinearMap.congr_fun (map_mul nd.ρ g h) v


namespace T
def NDatExU : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖw : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e' : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R'), IwahoriOperatorData 𝒜 U₀ w ϖw u φ e' → D.Ok → D.pol → 1 < m → C.Inv →
  Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (A : Type) [CommRing A] (σ : OE E →+* A), Nonempty (ExtendedLevelModuleData 𝒜 w ϖw Q A σ)
def ExtendedComparisonBaseLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖw : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e' : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))]
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (bA : BaseActU 𝒜 w ϖw Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
  (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (ϖ : OE E) (e b k : ℕ),
  IwahoriOperatorData 𝒜 U₀ w ϖw u φ e' → D.Ok → D.pol → 1 < m → C.Inv → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  LevelActionRealisesU 𝒜 w ϖw Q n H act →
  (∀ p, act (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p) →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : ExtendedLevelModuleData 𝒜 w ϖw Q A (σA.comp MvPowerSeries.C),
  (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) M₀]
      (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) PUnit M₀)
      (e₀ : M₀ ≃+ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)),
      (∀ (c : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) y, e₀ ((MvPolynomial.C c : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) = c • e₀ y) →
      (∀ z y, (e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : nd.N) =
        NormFunctor.hkG nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₀ y : nd.N)) →
      (∀ g y, (e₀ (ρ₀ g y) : nd.N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) PUnit nd.N g (e₀ y : nd.N)) →
      (∀ j, Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C)) j ≃ H0d 𝒜 j)) ∧
      ∀ r ≤ k, ∀ j f, phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
          ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C)) j ↔ K0U bA r j f)
def ExtendedComparisonTaylorWilesLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖw : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e' : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))]
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (bA : BaseActU 𝒜 w ϖw Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
  (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (ϖ : OE E) (e b k : ℕ),
  IwahoriOperatorData 𝒜 U₀ w ϖw u φ e' → D.Ok → D.pol → 1 < m → C.Inv → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  LevelActionRealisesU 𝒜 w ϖw Q n H act →
  (∀ p, act (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p) →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k → ∀ nd : ExtendedLevelModuleData 𝒜 w ϖw Q A (σA.comp MvPowerSeries.C),
  (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R PUnit M₁)
      (e₁ : M₁ ≃+ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)))
      (α : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) →+* R) (δ t : Fin q × Fin m → Rˣ),
      (∀ c x, e₁ (α (MvPolynomial.C c) • x) = c • e₁ x) →
      (∀ z x, (e₁ ((δ z : R) • x) : nd.N) = nd.rho (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (e₁ x : nd.N)) →
      (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : nd.N) =
        NormFunctor.hkG nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₁ x : nd.N)) →
      (∀ g x, (e₁ (ρ₁ g x) : nd.N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) PUnit nd.N g (e₁ x : nd.N)) →
      (∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₁) (NormFunctor.diamondAugmentationIdeal δ ⊔ ((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        (α.comp ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C))) c 0) ∧
      ∀ f, K1U act b f → ∀ j, psiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA α δ t f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j)
def LevInU : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (U₀ : Set (Ideal Zb)) (w : TameTaylorWilesSystems.Pl D.L)
  (ϖw : (TameTaylorWilesSystems.Fv w)ˣ) (u : ℕ → Ql l) (φ : G) (e' : ℕ) (q : ℕ) (Q : TaylorWilesPrimes q) [IsLocalRing (PS E (q * 1))]
  (𝒜 : DefiniteAutomorphicForms E D C False ι wt R') (bA : BaseActU 𝒜 w ϖw Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) (n : ℕ)
  (H : DefiniteSystemTruncation.DefiniteHeckeModuleLevel E D Q C (PlacesAwayFromTaylorWiles D Q) (frb ∘ Subtype.val))
  (act : NormFunctor.TTa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) →ₐ[OE E] Module.End (OE E) H.M) (ϖ : OE E) (e b k : ℕ),
  IwahoriOperatorData 𝒜 U₀ w ϖw u φ e' → D.Ok → D.pol → 1 < m → C.Inv → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  LevelActionRealisesU 𝒜 w ϖw Q n H act →
  (∀ p, act (MvPolynomial.rename (Sum.map Sum.inl id) p) = H.act p) →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → 0 < e →
  Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} → 0 < k → k ≤ b → b ≤ n →
  ∀ (A : Type) [CommRing A] (σA : PS E (q * 1) →+* A), Function.Surjective σA →
    RingHom.ker σA = NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k →
  ∃ (N : Type) (_ : AddCommGroup N) (_ : Module (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) N)
    (ρ : Representation (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) N),
  (∀ i, NormFunctor.TaylorWilesLocalData₂ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i)) ∧
  NormFunctor.Coind ρ (MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) ∧
  (∀ (M₀ : Type) [AddCommGroup M₀] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) M₀]
      (ρ₀ : Representation (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) PUnit M₀)
      (e₀ : M₀ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)),
      (∀ (c : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) y, e₀ ((MvPolynomial.C c : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) = c • e₀ y) →
      (∀ z y, (e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : N) =
        NormFunctor.hkG ρ (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₀ y : N)) →
      (∀ g y, (e₀ (ρ₀ g y) : N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) PUnit N g (e₀ y : N)) →
      (∀ j, Nonempty ((NormFunctor.inhomogeneousCochainComplex ρ₀).H (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C)) j ≃ H0d 𝒜 j)) ∧
      ∀ r ≤ k, ∀ j f, phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA f ∈
        (NormFunctor.inhomogeneousCochainComplex ρ₀).QuotientCohomologyAnnihilator (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
          ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C)) j ↔ K0U bA r j f) ∧
  (∀ (R : Type) [CommRing R] (M₁ : Type) [AddCommGroup M₁] [Module R M₁] (ρ₁ : Representation R PUnit M₁)
      (e₁ : M₁ ≃+ NormFunctor.fixedVectors₂ ρ (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)))
      (α : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) →+* R) (δ t : Fin q × Fin m → Rˣ),
      (∀ c x, e₁ (α (MvPolynomial.C c) • x) = c • e₁ x) →
      (∀ z x, (e₁ ((δ z : R) • x) : N) = ρ (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (e₁ x : N)) →
      (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : N) =
        NormFunctor.hkG ρ (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))
          (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (e₁ x : N)) →
      (∀ g x, (e₁ (ρ₁ g x) : N) = Representation.trivial (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) PUnit N g (e₁ x : N)) →
      (∃ c, NormFunctor.Card (NormFunctor.inhomogeneousCochainComplex ρ₁) (NormFunctor.diamondAugmentationIdeal δ ⊔ ((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        (α.comp ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)).comp MvPolynomial.C))) c 0) ∧
      ∀ f, K1U act b f → ∀ j, psiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA α δ t f ∈ (NormFunctor.inhomogeneousCochainComplex ρ₁).QuotientCohomologyAnnihilator ⊥ j)
end T

end FramedDeformation.LevelComparisonStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLevelCoinduction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements

def toNDat {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
    {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : HeckeTranslationModule 𝒜 Q A σ where
  act := nd.act.comp (MvPolynomial.rename Sum.inl)
  eX i v := by
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact nd.eX i v
  ρ := nd.ρ
  eρ := nd.eρ
  lin g p v := nd.lin g _ v

theorem coindU {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
    {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
    {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q} {A : Type} [CommRing A] {σ : OE E →+* A}
    (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ)
    (h : NormFunctor.Coind (toNDat nd).rho (MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m)) :
    NormFunctor.Coind nd.rho (MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) := by
  obtain ⟨κ, u, h1, h2⟩ := h
  refine ⟨κ, u, fun x v => ?_, fun k v y => h2 k v y⟩
  have := h1 x v
  convert this using 1
  · congr 1
    show nd.act (MvPolynomial.C x) v = (toNDat nd).act (MvPolynomial.C x) v
    simp [toNDat]
  all_goals rfl

theorem levInU (hN : FramedDeformation.LevelComparisonStatements.T.NDatExU) (hT : FramedDeformation.LevelCoinductionStatements.T.TwEx) (hCo : FramedDeformation.LevelCoinductionStatements.T.CoindN)
    (h0 : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonBaseLevel) (h1 : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonTaylorWilesLevel) : FramedDeformation.LevelComparisonStatements.T.LevInU := by
  intro l _ E m D _ C ι wt R' U₀ w ϖw u φ e' q Q _ 𝒜 bA n H act ϖ e b k hW hD polarization_condition hm hC hQ hDec hLD hext hϖ he hle hk hkb hbn
    A _ σA hs hker
  obtain ⟨nd⟩ := hN l E m D C ι wt R' U₀ w ϖw u φ e' q Q n 𝒜 hW hD polarization_condition hm hC hQ hDec A (σA.comp MvPowerSeries.C)
  exact ⟨nd.N, inferInstance, inferInstance, nd.rho, hT l E m D C False ι wt R' q Q n 𝒜 hD hQ hDec,
    coindU nd (hCo l E m D C False ι wt R' q Q n 𝒜 hD hQ hDec A _ (toNDat nd)),
    h0 l E m D C ι wt R' U₀ w ϖw u φ e' q Q 𝒜 bA n H act ϖ e b k hW hD polarization_condition hm hC hQ hDec hLD hext hϖ he hle hk hkb hbn
      A σA hs hker nd,
    h1 l E m D C ι wt R' U₀ w ϖw u φ e' q Q 𝒜 bA n H act ϖ e b k hW hD polarization_condition hm hC hQ hDec hLD hext hϖ he hle hk hkb hbn
      A σA hs hker nd⟩

end FramedDeformation.IwahoriLevelCoinduction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLevelExists
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements

theorem levExU (hLA : FramedDeformation.DefiniteUnitaryForms.T.AbstractLevelComparison) (hHA : NormFunctor.C.LevelDiamondHeckeModule) (hU : FramedDeformation.DefiniteLevelStatements.T.Unif) (hF : FramedDeformation.DefiniteLevelStatements.T.BaseLevelModMaximalFinite)
    (hIn : FramedDeformation.LevelComparisonStatements.T.LevInU) :
    FramedDeformation.DefiniteIwahoriStatements.T.LevExU := by
  intro l _ E m D _ C ι wt R' U₀ w ϖw u φ e' q Q _ 𝒜 bA H act hW hD polarization_condition hm hC hQ hLD
  obtain ⟨ϖ, hϖ, e, he, hle⟩ := hU l E hD.fd
  obtain ⟨G, hG⟩ := hLA hHA l E m q 0 hD.fd (by omega) ϖ hϖ e he hle
  refine ⟨H0d 𝒜, G, fun j => ?_, fun k hk => ?_⟩
  · rcases j with _ | j
    · have := hF l E m D C False ι wt R' 𝒜 hD
      exact ⟨by unfold H0d; infer_instance, ⟨by unfold H0d; exact 0⟩, fun h => absurd h (lt_irrefl 0)⟩
    · exact ⟨by unfold H0d; infer_instance, ⟨by unfold H0d; exact PUnit.unit⟩,
        fun _ => by unfold H0d; infer_instance⟩
  · obtain ⟨b₀, hb₀⟩ := hG k hk
    refine ⟨max b₀ k, fun b hb => ?_⟩
    obtain ⟨n₀, hn₀⟩ := hb₀ b (le_of_max_le_left hb)
    refine ⟨max n₀ b, fun n hn => ?_⟩
    obtain ⟨N, _, _, ρ, htw, hco, hM0, hM1⟩ := hIn l E m D C ι wt R' U₀ w ϖw u φ e' q (Q n) 𝒜 (bA n) n (H n)
      (act n) ϖ e b k hW hD polarization_condition hm hC (hQ n).1 (hQ n).2 (hLD n) (hLD n).1 hϖ he hle hk (le_of_max_le_right hb)
      (le_of_max_le_right hn)
      (PS E (q * 1) ⧸ NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective (Ideal.mk_ker)
    exact hn₀ n (le_of_max_le_left hn) (PS E (q * 1) ⧸ NormFunctor.uniformizerVariablesPowIdeal ϖ (q * 1) (e * b) k) (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective (Ideal.mk_ker) D.L (taylorWilesPlace (Q n)) (pQ (D := D) (Q n)) (uQ (D := D) (Q n))
      (PlacesAwayFromTaylorWiles D (Q n) ⊕ Fin (m + 1)) N ρ PUnit (Representation.trivial _ PUnit N) (H0d 𝒜) (K0U (bA n)) (K1U (act n) b)
      htw hco (fun _ _ _ => rfl) hM0 hM1

end FramedDeformation.IwahoriLevelExists
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.IwahoriLevelCongruence
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFormCongruence FramedDeformation.DefiniteIwahoriStatements

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} [IsLocalRing (PS E (q * 1))] {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ}

theorem congU (bA : BaseActU 𝒜 w ϖ Q (PlacesAwayFromTaylorWiles D Q) Subtype.val) {A : Type} [CommRing A] (σA : PS E (q * 1) →+* A)
    {M : Type} [AddCommGroup M] [Module (MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) M]
    (Φ : M →+ (𝒜.Γ → 𝒜.ι₀ → A)) (P : Submodule A (𝒜.Γ → 𝒜.ι₀ → A)) (r : ℕ)
    (hP : ∀ v ∈ M0 𝒜, pfH (σA.comp MvPowerSeries.C) v ∈ P)
    (hC : ∀ (a : A) y, Φ ((MvPolynomial.C (MvPolynomial.C a) :
      MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) = a • Φ y)
    (hT : ∀ x v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.X x) • y) =
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (MvPolynomial.X x)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E))
    (f : NormFunctor.PPa E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1))) : ∀ v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA f • y) -
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e f) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) ∈
        (NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA • P := by
  induction f using MvPolynomial.induction_on with
  | C s =>
    intro v hv y hy
    have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.C s) = MvPolynomial.C (MvPolynomial.C (σA s)) := by
      simp [phiA]
    have e2 : ((bA.act (bA.e (MvPolynomial.C s)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
        MvPowerSeries.constantCoeff s • v := by
      rw [bA.eC, AlgHom.commutes]; rfl
    rw [e1, hC, e2, pushforward_smul_ringHom, hy, ← sub_smul]
    exact Submodule.smul_mem_smul (FramedDeformation.LevelRingSurjectionMod.sub_mem_map r s) (hP v hv)
  | add p p' hp hp' =>
    intro v hv y hy
    have e : Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (p + p') • y) -
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (p + p')) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) =
        (Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA p • y) -
          pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e p) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E)) +
        (Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA p' • y) -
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
end FramedDeformation.IwahoriLevelCongruence
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.BaseLevelComparison₂
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelFormCongruence FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements FramedDeformation.IwahoriLevelCoinduction

section
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'}
  {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {q : ℕ} {Q : TaylorWilesPrimes q}

def baseOf {I : Type} {inj : I → I₀ D} (bA : BaseActU 𝒜 w ϖ Q I inj) : BaseAct 𝒜 Q I inj where
  𝕋 := bA.𝕋
  act := bA.act
  e := bA.e.comp (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom
  eC a := by simp [bA.eC]
  eX i v := by simpa using bA.eX i v
  eE z v := by simpa using bA.eE z v

variable {A : Type} [CommRing A] {σ : OE E →+* A}

theorem map_finsum_apply_of_intertwining {α R S M M' : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup M'] [Module R M]
    [Module S M'] (φ : M ≃+ M') (f : α → Module.End R M) (g : α → Module.End S M')
    (h : ∀ a x, φ (f a x) = g a (φ x)) (x : M) : φ ((∑ᶠ a, f a) x) = (∑ᶠ a, g a) (φ x) := by
  have hs : Function.support f = Function.support g := by
    ext a
    simp only [Function.mem_support, ne_eq]
    constructor
    · intro h1 h2; apply h1; refine LinearMap.ext fun y => φ.injective ?_
      rw [h, h2]; simp
    · intro h1 h2; apply h1; refine LinearMap.ext fun y => ?_
      obtain ⟨z, rfl⟩ := φ.surjective y
      rw [← h, h2]; simp
  by_cases hf : (Function.support f).Finite
  · have hg : (Function.support g).Finite := hs ▸ hf
    rw [finsum_eq_sum _ hf, finsum_eq_sum _ hg, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    have e : hf.toFinset = hg.toFinset := by simp only [hs]
    rw [e]
    exact Finset.sum_congr rfl fun a _ => h a x
  · have hg : ¬ (Function.support g).Finite := hs ▸ hf
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support hg]
    simp

def cst (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : nd.N → (toNDat nd).N := id

theorem mem_fixedSubmodule_iff₃ {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)
    (J : Subgroup 𝒢) (v : N) : v ∈ NormFunctor.fixedVectors₂ ρ J ↔ ∀ u ∈ J, ρ u v = v := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

theorem mem_fixed_iff_extendedLevel (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (J : Subgroup (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)) (v : nd.N) :
    v ∈ NormFunctor.fixedVectors₂ nd.rho J ↔ cst nd v ∈ NormFunctor.fixedVectors₂ (toNDat nd).rho J := by
  rw [mem_fixedSubmodule_iff₃, mem_fixedSubmodule_iff₃]
  exact Iff.rfl

theorem hecke_eq_extendedLevel (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (J K : Subgroup (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)
    (v : nd.N) : fnOf (toNDat nd) (NormFunctor.hkG nd.rho J K g v) =
      fnOf (toNDat nd) (NormFunctor.hkG (toNDat nd).rho J K g (cst nd v)) := by
  let φ : nd.N ≃+ (toNDat nd).N :=
    { toFun := cst nd, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  unfold NormFunctor.hkG
  exact congrArg (fnOf (toNDat nd)) (map_finsum_apply_of_intertwining φ (fun c : J ⧸ TameTaylorWilesSystems.cap J K g => nd.rho ((c.out : J) * g))
    (fun c : J ⧸ TameTaylorWilesSystems.cap J K g => (toNDat nd).rho ((c.out : J) * g)) (fun _ _ => rfl) v)
end

theorem extendedComparisonBaseLevel_of (hB : FramedDeformation.LevelFunctionStatements.T.Bas) (hL : FramedDeformation.LevelFunctionStatements.T.Lvl) (hTC : FramedDeformation.LevelCoinductionStatements.T.TrivCoh) : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonBaseLevel := by
  intro l _ E m D _ C ι wt R' U₀ w ϖw u φ e' q Q _ 𝒜 bA n H act ϖ e b k hW hD polarization_condition hm hC hQ hdec hlev hext hϖ he hle
    hk hkb hbn A _ σA hs hker nd
  intro M₀ _ _ ρ₀ e₀ hCc hXz0 hρ
  obtain ⟨-, e0, c1, c2, c3, -⟩ := hlev
  obtain ⟨hfix, hXi, hXz, hop⟩ :=
    hL l E m D C False ι wt R' q Q 𝒜 (baseOf bA) n H ϖ e b k hD hm hQ hdec ⟨e0, c1, c2, c3⟩ hϖ he hle hk hkb hbn
      A σA hs hker (toNDat nd)
  obtain ⟨d, bs, hli, hsp, hbc⟩ := hB l E m D C False ι wt R' 𝒜 hD hm
  obtain ⟨hliA, hspA⟩ := hbc A (σA.comp MvPowerSeries.C)
  have hliA' : LinearIndependent A fun i => pfH (σA.comp MvPowerSeries.C) (bs i) := hliA
  have hspA' : Submodule.span A (Set.range fun i => pfH (G := 𝒜.Γ) (ι := 𝒜.ι₀) (σA.comp MvPowerSeries.C) (bs i)) =
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C)) := hspA
  let Φ : M₀ →+ (𝒜.Γ → 𝒜.ι₀ → A) :=
    { toFun := fun y => fnOf (toNDat nd) (e₀ y : nd.N)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun y y' => by rw [map_add, Submodule.coe_add]; rfl }
  have hΦi : Function.Injective Φ := fun y y' h => by
    apply e₀.injective; apply Subtype.ext; exact Subtype.ext h
  have hΦr : ∀ y, Φ y ∈ Submodule.span A (Set.range fun i => pfH (σA.comp MvPowerSeries.C) (bs i)) := fun y => by
    rw [hspA']; exact (hfix _).1 ((mem_fixed_iff_extendedLevel nd _ _).1 (e₀ y).2)
  have hΦs : ∀ x ∈ Submodule.span A (Set.range fun i => pfH (σA.comp MvPowerSeries.C) (bs i)), ∃ y, Φ y = x := by
    intro x hx
    rw [hspA'] at hx
    have hx' : x ∈ FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C) := ⟨hx.1, fun u hu z => hx.2 u (Subgroup.mem_inf.1 hu).1 z⟩
    let v : nd.N := (⟨x, hx'⟩ : FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C))
    have hv : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) := (mem_fixed_iff_extendedLevel nd _ _).2 ((hfix v).2 hx)
    refine ⟨e₀.symm ⟨v, hv⟩, ?_⟩
    show fnOf (toNDat nd) ((e₀ (e₀.symm ⟨v, hv⟩) : nd.N)) = x
    rw [AddEquiv.apply_symm_apply]; rfl
  have hsA : ∀ (a : A) (v : nd.N), fnOf (toNDat nd) ((MvPolynomial.C a : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • v) = a • fnOf (toNDat nd) v := by
    intro a v
    show ((nd.act (MvPolynomial.C a) v : FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C)) : 𝒜.Γ → 𝒜.ι₀ → A) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  have hΦC : ∀ (a : A) y, Φ (((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) _).comp
      MvPolynomial.C) a • y) = a • Φ y := by
    intro a y
    show fnOf (toNDat nd) ((e₀ ((MvPolynomial.C (MvPolynomial.C a) : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : nd.N)) = _
    rw [hCc, Submodule.coe_smul, hsA]; rfl
  have hT : ∀ x v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.X x) • y) =
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (MvPolynomial.X x)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) := by
    intro x v hv y hy
    have hfy : cst nd (e₀ y : nd.N) ∈ NormFunctor.fixedVectors₂ (toNDat nd).rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) := (mem_fixed_iff_extendedLevel nd _ _).1 (e₀ y).2
    rcases x with (i | j) | z
    · have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.X (Sum.inl (Sum.inl i))) =
          MvPolynomial.C (MvPolynomial.X (Sum.inl i)) := by
        simp [phiA]
      rw [e1, bA.eX i ⟨v, hv⟩]
      show fnOf (toNDat nd) ((e₀ ((MvPolynomial.C (MvPolynomial.X (Sum.inl i)) : MvPolynomial (Fin q × Fin m)
        (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : nd.N)) = _
      rw [hCc, Submodule.coe_smul]
      have h3 : (toNDat nd).act (MvPolynomial.X i) = nd.act (MvPolynomial.X (Sum.inl i)) := by
        simp [toNDat]
      have h1 : fnOf (toNDat nd) (nd.act (MvPolynomial.X (Sum.inl i)) (e₀ y : nd.N)) =
          TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C))
            (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (fnOf (toNDat nd) (e₀ y : nd.N)) := by
        have := hXi i _ hfy
        rw [h3] at this
        exact this
      have h2 := hop (frobeniusPlace i.1) 1 (Or.inl ⟨i, rfl, rfl⟩) v hv
      change fnOf (toNDat nd) (nd.act (MvPolynomial.X (Sum.inl i)) (e₀ y : nd.N)) =
        TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opT 𝒜 (frobeniusPlace i.1) 1 v)
      rw [h1, h2]
      change _ = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U _ _ (pfH (σA.comp MvPowerSeries.C) v)
      rw [← hy]; rfl
    · have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.X (Sum.inl (Sum.inr j))) =
          MvPolynomial.C (MvPolynomial.X (Sum.inr j)) := by
        simp [phiA]
      rw [e1, bA.eU j ⟨v, hv⟩]
      show fnOf (toNDat nd) ((e₀ ((MvPolynomial.C (MvPolynomial.X (Sum.inr j)) : MvPolynomial (Fin q × Fin m)
        (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : nd.N)) = _
      rw [hCc, Submodule.coe_smul]
      have hm : fnOf (toNDat nd) (e₀ y : nd.N) ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C) :=
        (hfix _).1 hfy
      change fnOf (toNDat nd) (nd.act (MvPolynomial.X (Sum.inr j)) (e₀ y : nd.N)) =
        TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opW 𝒜 w ϖw 𝒜.U j v)
      rw [FramedDeformation.HeckeLevelAndCoefficientChange.map_coeff_heckeOperator_eq hW j _ v]
      have h4 : fnOf (toNDat nd) (nd.act (MvPolynomial.X (Sum.inr j)) (e₀ y : nd.N)) =
          TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C)) (gam 𝒜 w ϖw j)
            (fnOf (toNDat nd) (e₀ y : nd.N)) := nd.eU j _
      rw [h4, FramedDeformation.HeckeLevelAndCoefficientChange.hk_Ulv_eq_hk hW hD hQ j _ hm]
      change _ = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U _ _ (pfH (σA.comp MvPowerSeries.C) v)
      rw [← hy]; rfl
    · have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA (MvPolynomial.X (Sum.inr z)) = MvPolynomial.X z := by
        simp [phiA]
      rw [e1, bA.eE z ⟨v, hv⟩]
      show fnOf (toNDat nd) ((e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m)
        (MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A)) • y) : nd.N)) = _
      rw [hXz0]
      refine (hecke_eq_extendedLevel nd _ _ _ _).trans ?_
      rw [hXz z _ hfy]
      change _ = TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opT 𝒜 (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) v)
      rw [hop (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) (Or.inr ⟨z, rfl, rfl⟩) v hv]
      change _ = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U _ _ (pfH (σA.comp MvPowerSeries.C) v)
      rw [← hy]; rfl
  have hϖm : ϖ ∈ maximalIdeal (OE E) := LocalLiftingRing.mem_lam.2 hϖ.1
  have hrb : ∀ r ≤ k, r ≤ e * b := fun r hr => hr.trans (hkb.trans (Nat.le_mul_of_pos_left b he))
  have hIr : ∀ r ≤ k, ∀ o, (σA.comp MvPowerSeries.C) o ∈ (NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA ↔
      o ∈ maximalIdeal (OE E) ^ r :=
    fun r hr o => LevelRingSurjectionMod.C_mem_iff hs hϖm hk (hrb r hr) hker o
  refine ⟨fun j => ?_, fun r hr j f => ?_⟩
  · obtain ⟨hH0, hHj, -, -⟩ := hTC _ M₀ ρ₀ (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) _).comp MvPolynomial.C))
    cases j with
    | zero =>
      obtain ⟨eH⟩ := hH0
      have key := AnnihilatorQuotientEquiv.h0_equiv hli hliA' hΦi hΦs hΦr hΦC (I := maximalIdeal (OE E))
        (fun o => by rw [hIr 1 hk o, pow_one]) (LevelRingSurjectionMod.surj_mod hs 1)
      rw [hsp] at key
      obtain ⟨e2⟩ := key
      exact ⟨eH.toEquiv.trans e2⟩
    | succ j =>
      have := hHj (j + 1) (Nat.succ_pos j)
      exact ⟨Equiv.mk (fun _ => PUnit.unit) (fun _ => 0) (fun _ => Subsingleton.elim _ _) (fun _ => rfl)⟩
  · obtain ⟨-, -, hA0, hAj⟩ := hTC _ M₀ ρ₀ (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A →+* MvPolynomial (Fin q × Fin m) _).comp MvPolynomial.C))
    cases j with
    | succ j =>
      rw [hAj (j + 1) (Nat.succ_pos j)]
      exact ⟨fun _ => Or.inl (Nat.succ_ne_zero j), fun _ => Set.mem_univ _⟩
    | zero =>
      rw [hA0]
      let Tf : (𝒜.Γ → 𝒜.ι₀ → OE E) → (𝒜.Γ → 𝒜.ι₀ → OE E) := fun w =>
        if h : w ∈ M0 𝒜 then ((bA.act (bA.e f) ⟨w, h⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) else 0
      have hTfv : ∀ w (h : w ∈ M0 𝒜), Tf w = ((bA.act (bA.e f) ⟨w, h⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) :=
        fun w h => dif_pos h
      have key := AnnihilatorQuotientEquiv.ann_iff (pushforward_smul_ringHom (σA.comp MvPowerSeries.C)) hli hliA' hΦi hΦs hΦr hΦC
        (hIr r hr) (phiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA f) Tf
        (fun w hw => by
          rw [hsp] at hw ⊢; rw [hTfv w hw]; exact (bA.act (bA.e f) ⟨w, hw⟩).2)
        (fun w hw y hy => by
          rw [hsp] at hw
          rw [hTfv w hw]
          exact FramedDeformation.IwahoriLevelCongruence.congU bA σA Φ _ r (fun v hv => IdealSmulMembership.map_mem_span_range_of_semilinear (pushforward_smul_ringHom _) (by rw [hsp]; exact hv))
            hΦC hT f w hw y hy)
      rw [key, hsp]
      unfold K0U
      constructor
      · intro h; refine Or.inr fun v => ?_
        rw [Submodule.mem_smul_top_iff, ← hTfv v.1 v.2]; exact h v.1 v.2
      · rintro (h | h)
        · exact absurd rfl h
        · intro w hw; rw [hTfv w hw, ← Submodule.mem_smul_top_iff]; exact h ⟨w, hw⟩

end FramedDeformation.BaseLevelComparison₂
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LevelActionDataExists
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements FramedDeformation.LevelTranslationCommutation FramedDeformation.LevelHeckeAlgebra FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements

theorem nDatExU_holds : FramedDeformation.LevelComparisonStatements.T.NDatExU := by
  intro l _ E m D _ C ι wt R' U₀ w ϖw u φ e' q Q n 𝒜 hW hD polarization_condition hm hC hQ hdec A _ σ
  have hM : ∀ i, ∀ f ∈ FormsOfLevelOverRing 𝒜 Q σ, hkI 𝒜 Q σ i f ∈ FormsOfLevelOverRing 𝒜 Q σ := fun i f hf =>
    FramedDeformation.LevelHeckePreservation.heckePreservesLevelForms_holds l E m D C False ι wt R' q Q n 𝒜 hD hQ hdec A σ i f hf
  have hU := fun j => hW.lvU q Q n hQ hdec A σ j
  let gU : Fin (m + 1) → Module.End A (FormsOfLevelOverRing 𝒜 Q σ) := fun j =>
    (TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) (gam 𝒜 w ϖw j)).restrict fun f hf => ((hU j).1 f hf).1
  let gen : PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1) → Module.End A (FormsOfLevelOverRing 𝒜 Q σ) := Sum.elim (gI 𝒜 σ hM) gU
  have hcomm : ∀ a b, gen a * gen b = gen b * gen a := by
    rintro (i | j) (i' | j')
    · exact LinearMap.ext fun v => Subtype.ext
        (FramedDeformation.LevelHeckeStatements.heckeCommutesOnLevelForms_holds l E m D C False ι wt R' q Q n 𝒜 hD hQ hdec A σ i i' v v.2)
    · exact LinearMap.ext fun v => Subtype.ext (((hU j').1 v v.2).2.2 i).symm
    · exact LinearMap.ext fun v => Subtype.ext (((hU j).1 v v.2).2.2 i')
    · exact LinearMap.ext fun v => Subtype.ext (((hU j).1 v v.2).2.1 j')
  letI := sCR A gen hcomm
  refine ⟨{
    act := (sA A gen).val.comp (MvPolynomial.aeval (sG A gen))
    eX := fun i v => by simp [sG, gen, gI, hkI]
    eU := fun j v => by simp [sG, gen, gU]
    ρ := rR hD hQ 𝒜 σ
    eρ := fun g v x => rfl
    lin := fun g p v => ?_ }⟩
  have hm : ((sA A gen).val.comp (MvPolynomial.aeval (sG A gen)) p) ∈
      Subalgebra.centralizer A {rE hD hQ 𝒜 σ g} := by
    refine Algebra.adjoin_le ?_ (Subtype.prop _)
    rintro _ ⟨a, rfl⟩
    refine (Subalgebra.mem_centralizer_iff A).2 fun y hy => ?_
    rw [Set.mem_singleton_iff.1 hy]
    rcases a with i | j
    · exact (rE_gI hD hQ 𝒜 σ hM g i).eq
    · exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun ((hU j).2 g).eq (v : 𝒜.Γ → 𝒜.ι₀ → A))
  exact LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff A).1 hm _ rfl) v
end FramedDeformation.LevelActionDataExists
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.HeckeCosetMapBijection
open FramedDeformation.LocalFactorTranslation

variable {Γ A ι : Type} [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι]
  {V W : Subgroup Γ} (hVW : V ≤ W) (g : Γ)

def heckeCosetMap : V ⧸ TameTaylorWilesSystems.cap V V g → W ⧸ TameTaylorWilesSystems.cap W W g :=
  fun c => QuotientGroup.mk ⟨(c.out : Γ), hVW c.out.2⟩

theorem heckeCosetMap_mk₂ (x : V) :
    heckeCosetMap hVW g (QuotientGroup.mk x) = QuotientGroup.mk ⟨(x : Γ), hVW x.2⟩ := by
  refine QuotientGroup.eq.mpr ?_
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk x : V ⧸ TameTaylorWilesSystems.cap V V g))
  rw [mem_cap_iff_conj_mem] at h ⊢
  have hV : ((((QuotientGroup.mk x : V ⧸ TameTaylorWilesSystems.cap V V g).out : V)⁻¹ * x : V) : Γ) ∈ V :=
    (((QuotientGroup.mk x : V ⧸ TameTaylorWilesSystems.cap V V g).out : V)⁻¹ * x).2
  exact hVW (by simpa using h)

theorem heckeCosetMap_bij (hin : ∀ a ∈ V, g⁻¹ * a * g ∈ W → g⁻¹ * a * g ∈ V)
    (hsu : ∀ k ∈ W, ∃ u ∈ V, g⁻¹ * (u⁻¹ * k) * g ∈ W) : Function.Bijective (heckeCosetMap hVW g) := by
  refine ⟨fun c1 c2 h => ?_, fun d => ?_⟩
  · rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    refine QuotientGroup.eq.mpr ?_
    have h' := QuotientGroup.eq.mp h
    rw [mem_cap_iff_conj_mem] at h' ⊢
    have hm : (((c1.out : V)⁻¹ * c2.out : V) : Γ) ∈ V := ((c1.out : V)⁻¹ * c2.out).2
    exact hin _ hm (by simpa using h')
  · induction d using QuotientGroup.induction_on with
    | H k =>
      obtain ⟨u, hu, hk⟩ := hsu k k.2
      refine ⟨QuotientGroup.mk ⟨u, hu⟩, ?_⟩
      rw [heckeCosetMap_mk₂ hVW g]
      refine QuotientGroup.eq.mpr ?_
      rw [mem_cap_iff_conj_mem]
      simpa using hk

include hVW in
theorem hk_eq_hk_of_mem_Fm {τ : Γ → Matrix ι ι A} (hrep : ∀ a ∈ W, ∀ b ∈ W, τ (a * b) = τ a * τ b)
    (hok : ∀ k ∈ W, g⁻¹ * k * g ∈ W → τ (g⁻¹ * k * g) = τ k)
    (hin : ∀ a ∈ V, g⁻¹ * a * g ∈ W → g⁻¹ * a * g ∈ V) (hsu : ∀ k ∈ W, ∃ u ∈ V, g⁻¹ * (u⁻¹ * k) * g ∈ W)
    [Finite (W ⧸ TameTaylorWilesSystems.cap W W g)] {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ W τ) :
    TameTaylorWilesSystems.hk V V τ g f = TameTaylorWilesSystems.hk W W τ g f := by
  let e := Equiv.ofBijective _ (heckeCosetMap_bij hVW g hin hsu)
  have := Fintype.ofFinite (W ⧸ TameTaylorWilesSystems.cap W W g)
  have : Finite (V ⧸ TameTaylorWilesSystems.cap V V g) := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite (V ⧸ TameTaylorWilesSystems.cap V V g)
  simp only [TameTaylorWilesSystems.hk]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply,
    ← e.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  funext x
  simp only [TameTaylorWilesSystems.sh, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : (QuotientGroup.mk ((e c).out : W) : W ⧸ TameTaylorWilesSystems.cap W W g) = QuotientGroup.mk ⟨(c.out : Γ), hVW c.out.2⟩ :=
    QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1.symm
  rw [mem_cap_iff_conj_mem] at h2
  have ht : (c.out : Γ)⁻¹ * ((e c).out : Γ) ∈ W := W.mul_mem (W.inv_mem (hVW c.out.2)) ((e c).out).2
  have hy : g⁻¹ * ((c.out : Γ)⁻¹ * ((e c).out : Γ)) * g ∈ W := by simpa using h2
  have hτ : τ (((e c).out : W) : Γ) = τ (c.out : Γ) * τ (g⁻¹ * ((c.out : Γ)⁻¹ * ((e c).out : Γ)) * g) := by
    rw [hok _ ht hy, ← hrep _ (hVW c.out.2) _ ht]; congr 1; group
  have ex : x * (((e c).out : W) : Γ) * g =
      x * (c.out : Γ) * g * (g⁻¹ * ((c.out : Γ)⁻¹ * ((e c).out : Γ)) * g) := by group
  symm
  rw [ex, hτ, ← Matrix.mulVec_mulVec, hf.2 _ hy]
end FramedDeformation.HeckeCosetMapBijection
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.FixedVectorLevelComparison
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalLevelFiniteness FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C False ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} {w : TameTaylorWilesSystems.Pl D.L} {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} {A : Type} [CommRing A] {σ : OE E →+* A}

def forgetOperatorsU (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) : HeckeTranslationModule 𝒜 Q A σ where
  act := nd.act.comp (MvPolynomial.rename Sum.inl)
  eX i v := by
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact nd.eX i v
  ρ := nd.ρ
  eρ := nd.eρ
  lin g p v := nd.lin g _ v

theorem fix_iff {T G N : Type} [CommRing T] [Group G] [AddCommGroup N] [Module T N] (ρ : Representation T G N)
    (J : Subgroup G) (v : N) : v ∈ NormFunctor.fixedVectors₂ ρ J ↔ ∀ k ∈ J, ρ k v = v := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]

theorem mem_fix (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (J : Subgroup (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)) (v : FormsOfLevelOverRing 𝒜 Q σ) :
    (show nd.N from v) ∈ NormFunctor.fixedVectors₂ nd.rho J ↔ (show (forgetOperatorsU nd).N from v) ∈ NormFunctor.fixedVectors₂ (forgetOperatorsU nd).rho J := by
  rw [fix_iff, fix_iff]
  rfl

theorem smul_inl (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (p : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) (v : FormsOfLevelOverRing 𝒜 Q σ) :
    (show nd.N from (p • (show (forgetOperatorsU nd).N from v) : (forgetOperatorsU nd).N)) =
      (MvPolynomial.rename Sum.inl p : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • (show nd.N from v) := rfl

theorem smul_C (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (a : A) (v : FormsOfLevelOverRing 𝒜 Q σ) :
    (show nd.N from ((MvPolynomial.C a : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • (show (forgetOperatorsU nd).N from v) : (forgetOperatorsU nd).N)) =
      (MvPolynomial.C a : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • (show nd.N from v) := by
  rw [smul_inl, MvPolynomial.rename_C]

theorem smul_X (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (i : PlacesAwayFromTaylorWiles D Q) (v : FormsOfLevelOverRing 𝒜 Q σ) :
    (show nd.N from ((MvPolynomial.X i : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • (show (forgetOperatorsU nd).N from v) : (forgetOperatorsU nd).N)) =
      (MvPolynomial.X (Sum.inl i) : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • (show nd.N from v) := by
  rw [smul_inl, MvPolynomial.rename_X]

theorem rho_u (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (x : nd.N) : nd.rho g x = nd.ρ g x := rfl
theorem rho_d (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (x : (forgetOperatorsU nd).N) :
    (forgetOperatorsU nd).rho g x = nd.ρ g x := rfl

def toN (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (x : nd.N) : (forgetOperatorsU nd).N := x

theorem doubleCosetOperator_eq_extendedLevel (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) (U V : Subgroup (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)) (g : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)
    [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] (x : nd.N) :
    ((NormFunctor.hkG nd.rho U V g x : nd.N) : FormsOfLevelOverRing 𝒜 Q σ) = ((NormFunctor.hkG (forgetOperatorsU nd).rho U V g (toN nd x) : (forgetOperatorsU nd).N) : FormsOfLevelOverRing 𝒜 Q σ) := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  unfold NormFunctor.hkG
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [rho_u, rho_d]
  rfl

theorem sum_C (nd : ExtendedLevelModuleData 𝒜 w ϖ Q A σ) {κ : Type} (s : Finset κ) (c : κ → A) (y : κ → FormsOfLevelOverRing 𝒜 Q σ) :
    ((∑ v ∈ s, (MvPolynomial.C (c v) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • (show (forgetOperatorsU nd).N from y v) : (forgetOperatorsU nd).N) :
      FormsOfLevelOverRing 𝒜 Q σ) =
    ((∑ v ∈ s, (MvPolynomial.C (c v) : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • (show nd.N from y v) : nd.N) :
      FormsOfLevelOverRing 𝒜 Q σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congr (congrArg (fun x y : FormsOfLevelOverRing 𝒜 Q σ => x + y) (smul_C nd (c a) (y a))) ih

section hk
variable (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
  (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j))
include hg hap

theorem hk_level_change_wQ {M : ℕ} (γ : 𝒜.Γ) (hγ : ∀ i, 𝒜.Fc.p (taylorWilesPlace (D := D) Q i) γ = 1)
    (hok : TameTaylorWilesSystems.Ok (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) 𝒜.τ γ) {f : 𝒜.Γ → 𝒜.ι₀ → A}
    (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) fun g => (𝒜.τ g).map σ) :
    TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) γ f =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) (fun g => (𝒜.τ g).map σ) γ f := by
  have hpg : prG 𝒜 Q γ = 1 := funext fun i => hγ i
  have hcm : ∀ p : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m, Commute γ (prI 𝒜 Q p) := fun p => by
    unfold prI
    refine Commute.list_prod_right _ _ fun y hy => ?_
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    exact 𝒜.Fc.cm _ (hg i) γ _ (hγ i)
  have := hok.1
  refine FramedDeformation.HeckeCosetMapBijection.hk_eq_hk_of_mem_Fm level_subgroup_le γ (fun a ha b hb => ?_) (fun k hk hk' => ?_) (fun a ha ha' => ?_)
    (fun k hk => ?_) hf
  · rw [𝒜.A.rep.2 a (FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M ha) b (FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M hb), Matrix.map_mul]
  · rw [hok.2 k hk hk']
  · refine (mem_Ulv_iff 𝒜 Q _).2 ⟨FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M ha', ?_⟩
    rw [map_mul, map_mul, map_inv, hpg, ((mem_Ulv_iff 𝒜 Q a).1 ha).2]
    group
  · refine ⟨k * (prI 𝒜 Q (prG 𝒜 Q k))⁻¹, (mem_Ulv_iff 𝒜 Q _).2 ⟨?_, ?_⟩, ?_⟩
    · exact 𝒜.U.mul_mem (FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M hk) (𝒜.U.inv_mem (prI_mem hg _ (iwahoriPowerSubgroupPi_kQ (prG_mem_iwahoriPowerSubgroupPi hk))))
    · have hpr : prG 𝒜 Q (prI 𝒜 Q (prG 𝒜 Q k)) = prG 𝒜 Q k := funext fun j => prI_single hg hap _ j
      rw [map_mul, map_inv, hpr, mul_inv_cancel]
    · have e1 : (k * (prI 𝒜 Q (prG 𝒜 Q k))⁻¹)⁻¹ * k = prI 𝒜 Q (prG 𝒜 Q k) := by group
      rw [e1, mul_assoc, ← (hcm _).eq, ← mul_assoc, inv_mul_cancel, one_mul]
      exact prI_klQ hg hap _ (prG_mem_iwahoriPowerSubgroupPi hk)
end hk
end FramedDeformation.FixedVectorLevelComparison
end
end
section

open scoped Matrix Classical NumberField TensorProduct Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.DefiniteIwahoriStatements FramedDeformation.LevelComparisonStatements in
theorem FramedDeformation.LevelComparisonStatements.extendedComparisonTaylorWilesLevel_holds : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonTaylorWilesLevel := by
  intro l _ E m D _ C ι wt R' U₀ w ϖw u φ e' q Q _ 𝒜 bA n H act ϖ e b k hW hD polarization_condition hm hInv hQ hDec hLev hext0 hϖ he
    hle hk hkb hbn A _ σA hsurj hker nd R _ M₁ _ _ ρ₁ e₁ α δ t hc hδ ht hρ
  obtain ⟨hext, eL, hX, hdI, huI, hU⟩ := hLev
  have hg := fun i => FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ i
  have hap := fun i j (h : i ≠ j) => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h
  let nd' := FramedDeformation.FixedVectorLevelComparison.forgetOperatorsU nd
  let Φ : H.M →+ nd.N := FramedDeformation.FormReductionSpan.phi eL nd'
  have h1 : ∀ v, Φ v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)) := fun v =>
    (FramedDeformation.FixedVectorLevelComparison.mem_fix nd _ _).2 (FramedDeformation.FormReductionSpan.phi_fix hg hap eL nd' v)
  have h2 : ∀ (o : OE E) v, Φ (o • v) =
      (MvPolynomial.C (σA (MvPowerSeries.C o)) : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • Φ v := fun o v =>
    (FramedDeformation.FormReductionSpan.phi_smul eL nd' o v).trans (FramedDeformation.FixedVectorLevelComparison.smul_C nd _ _)
  have h3 : ∀ x ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n)), ∃ (s : Finset H.M) (c : H.M → A),
      x = ∑ v ∈ s, (MvPolynomial.C (c v) : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) • Φ v := fun x hx => by
    obtain ⟨s, c, hc'⟩ := FramedDeformation.FormReductionSpan.phi_span hg hap hD hQ eL nd' x ((FramedDeformation.FixedVectorLevelComparison.mem_fix nd _ x).1 hx)
    exact ⟨s, c, hc'.trans (FramedDeformation.FixedVectorLevelComparison.sum_C nd s c fun v => Φ v)⟩
  have hA : Finite A := FramedDeformation.LevelCoefficientRingFinite.finite_of_ker_eq_levI σA hsurj ϖ hD.fd hϖ (Nat.mul_pos he (lt_of_lt_of_le hk hkb)) hk hker
  have hWf : Finite (NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace Q) m (l ^ n))) :=
    FramedDeformation.AnnihilatorFiniteness.fin_of _ Φ (σA.comp MvPowerSeries.C) MvPolynomial.C (fun o v => h2 o v) h3
  have hM : Finite M₁ := Finite.of_equiv _ e₁.toEquiv.symm
  have hlb : (MvPolynomial.C (σA (MvPowerSeries.C ((l : OE E) ^ b))) : MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A) = 0 := by
    rw [FramedDeformation.LevelCoefficientRingFinite.lzero σA ϖ e b k hle hker, map_zero]
  refine ⟨FramedDeformation.AnnihilatorFiniteness.card_of FramedDeformation.LevelCoinductionStatements.trivCoh_holds ρ₁ _,
    fun f hf j => FramedDeformation.AnnihilatorFiniteness.ann_of FramedDeformation.LevelCoinductionStatements.trivCoh_holds ρ₁ _ ?_ j⟩
  refine FramedDeformation.LevelCompatAnnihilation.kill e₁ (α.comp MvPolynomial.C) hc act (psiA E q m (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) σA α δ t) Φ h1
    ((MvPolynomial.C : A →+* MvPolynomial (PlacesAwayFromTaylorWiles D Q ⊕ Fin (m + 1)) A).comp (σA.comp MvPowerSeries.C))
    (fun o v => h2 o v) (fun o => MvPolynomial.eval₂Hom_C _ _ _) ?_
    (fun x hx => by obtain ⟨s, c, hc'⟩ := h3 x hx; exact ⟨s, fun v => MvPolynomial.C (c v), hc'⟩)
    ((l : OE E) ^ b) hlb f hf
  have hA' : ∀ s, act (X (Sum.map Sum.inl id s)) = H.act (X s) := fun s => by
    rw [← hext, MvPolynomial.rename_X]
  rintro ((i | j) | z | z) v
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inl, hc, AddEquiv.apply_symm_apply, Submodule.coe_smul]
    rw [show act (X (Sum.inl (Sum.inl i))) = H.act (X (Sum.inl i)) from hA' (Sum.inl i)]
    exact ((FramedDeformation.ReductionDiamondCompatibility.phi_X hD hQ eL nd' i v _ (hX i v)).trans (FramedDeformation.FixedVectorLevelComparison.smul_X nd i _)).symm
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inl, hc, AddEquiv.apply_symm_apply, Submodule.coe_smul]
    have hjm : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
    have hok := hW.okK q Q n hQ j hjm
    have := hok.1
    have hγ : ∀ i, 𝒜.Fc.p (taylorWilesPlace (D := D) Q i) (gam 𝒜 w ϖw j) = 1 := fun i => hW.apart q Q n hQ i _
    refine FramedDeformation.FixedFormsProduct.fnOf_ext nd' ?_
    refine (nd.eU j (Φ v)).trans ?_
    show _ = TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (eL (act (X (Sum.inl (Sum.inr j))) v) : 𝒜.Γ → 𝒜.ι₀ → OE E)
    rw [hU j v, opW, if_pos hjm, FramedDeformation.LocalLevelAction.pushforward_hecke,
      ← FramedDeformation.FixedVectorLevelComparison.hk_level_change_wQ hg hap _ hγ hok (FramedDeformation.LocalLevelFiniteness.pushforward_mem_formSpace _ (eL v).2)]
    rfl
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Sum.elim_inl, hδ, AddEquiv.apply_symm_apply]
    rw [show act (X (Sum.inr (Sum.inl z))) = H.act (X (Sum.inr (Sum.inl z))) from hA' (Sum.inr (Sum.inl z))]
    exact (FramedDeformation.ReductionDiamondCompatibility.phi_diamondOperator eL nd' z v _ (hdI z v)).symm
  · rw [psiA, MvPolynomial.eval₂Hom_X', Sum.elim_inr, Sum.elim_inr, ht, AddEquiv.apply_symm_apply]
    rw [show act (X (Sum.inr (Sum.inr z))) = H.act (X (Sum.inr (Sum.inr z))) from hA' (Sum.inr (Sum.inr z))]
    have LQ := FramedDeformation.ReductionHeckeCompatibility.localFactor_mulSingle (D := D) (Q := Q) (M := l ^ n) z.1
    have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := l ^ n) (TameTaylorWilesSystems.diagonalPowerOnSet (pQ (D := D) Q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))
    have : Finite (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m (l ^ n) ⧸ TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m (l ^ n))
        (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m (l ^ n)) (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1)))) :=
      Finite.of_equiv _ (Equiv.ofBijective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective LQ _))
    exact (FramedDeformation.FixedVectorLevelComparison.doubleCosetOperator_eq_extendedLevel nd _ _ _ (Φ v)).trans (FramedDeformation.ReductionHeckeCompatibility.phi_uOperator hg hap eL nd' z.1 _ v _ (huI z v)).symm

end
section

noncomputable section
namespace FramedDeformation.IwahoriLevelSystem

theorem levExU_sub (hN : FramedDeformation.LevelComparisonStatements.T.NDatExU) (h0 : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonBaseLevel) (h1 : FramedDeformation.LevelComparisonStatements.T.ExtendedComparisonTaylorWilesLevel) :
    FramedDeformation.DefiniteIwahoriStatements.T.LevExU :=
  FramedDeformation.IwahoriLevelExists.levExU FramedDeformation.LevelProperties₃.levA_prop
    (NormFunctor.C.hAsm_of_hMany_of_hExact_of_hLevel_of_hCoind (NormFunctor.C.hManyM NormFunctor.C.proP_iwahoriHecke_mod_norms_one_place NormFunctor.C.hExactM) NormFunctor.C.hExactM (NormFunctor.C.hLevelM NormFunctor.C.hExactM)
      (NormFunctor.C.hCoindM NormFunctor.C.hExactM))
    FramedDeformation.DefiniteLevelStatements.unif_holds FramedDeformation.DefiniteLevelStatements.baseLevelModMaximalFinite_holds
    (FramedDeformation.IwahoriLevelCoinduction.levInU hN FramedDeformation.LevelCoinductionStatements.twEx_holds FramedDeformation.LevelCoinductionStatements.coindN_holds h0 h1)

end FramedDeformation.IwahoriLevelSystem

theorem FramedDeformation.DefiniteIwahoriStatements.levExU_holds : FramedDeformation.DefiniteIwahoriStatements.T.LevExU :=
  FramedDeformation.IwahoriLevelSystem.levExU_sub FramedDeformation.LevelActionDataExists.nDatExU_holds
    (FramedDeformation.BaseLevelComparison₂.extendedComparisonBaseLevel_of FramedDeformation.bas_holds FramedDeformation.LevelFunctionStatements.lvl_holds FramedDeformation.LevelCoinductionStatements.trivCoh_holds) FramedDeformation.LevelComparisonStatements.extendedComparisonTaylorWilesLevel_holds

end
end
