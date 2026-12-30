import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.GeometricData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.RelativeHomologyIsomorphism
import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.Devissage
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Devissage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Mathlib.RepresentationTheory.Coinduced
section

open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂)

noncomputable section
namespace IntegralDuality
def FiniteQuotientContinuity : Prop := Classicality.T.SmFin → ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime] (S₀ S : Finset (Pl L))
  (J : AutomorphicCohomology.LocalLevelFamily L) (G : Type) [Group G] [Finite G] (φ : unitaryProductLevel₂ J →* G), AutomorphicCohomology.LevelShape l S₀ S J →
  ∃ m : ℕ, ∀ k : unitaryProductLevel₂ J, (∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → (∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w k.1 = 1) →
    φ k = 1
end IntegralDuality
end
end
section

open CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

def CohomologyFiniteCardLe {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒮 : InvariantDownwardFamily Γ Y) (𝓜 : Rep.{0} T Γ) (j c : ℕ) : Prop :=
  (∀ (Y' : Type) [MulAction Γ Y'], Nonempty Y' →
    Finite (ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y') InvariantDownwardFamily.emp 𝓜) j) ∧ Nat.card (ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y') InvariantDownwardFamily.emp 𝓜) j) ≤ c) ∧
  (Finite (ComplexCohomology (cyC InvariantDownwardFamily.all 𝒮 𝓜) j) ∧ Nat.card (ComplexCohomology (cyC InvariantDownwardFamily.all 𝒮 𝓜) j) ≤ c) ∧
  (Finite (ComplexCohomology (cyC 𝒮 InvariantDownwardFamily.emp 𝓜) j) ∧ Nat.card (ComplexCohomology (cyC 𝒮 InvariantDownwardFamily.emp 𝓜) j) ≤ c)

def CohomologyGroupsVanish {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒮 : InvariantDownwardFamily Γ Y) (𝓜 : Rep.{0} T Γ) (j : ℕ) : Prop :=
  (∀ (Y' : Type) [MulAction Γ Y'], Nonempty Y' → Subsingleton (ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y') InvariantDownwardFamily.emp 𝓜) j)) ∧
  Subsingleton (ComplexCohomology (cyC InvariantDownwardFamily.all 𝒮 𝓜) j) ∧ Subsingleton (ComplexCohomology (cyC 𝒮 InvariantDownwardFamily.emp 𝓜) j)

def IndBd : Prop := ∀ (Λ Γ 𝒢 M Y : Type) [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M] [MulAction Γ Y]
  (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢) (κ : Representation Λ K M) (𝒮 : InvariantDownwardFamily Γ Y) (n : ℕ),
  SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) → (∀ k : K, e k.1 = 1 → κ k = 1) →
  HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) n → Nonempty Y → ∀ j, ∃ c : ℕ,
  ∀ (T : Type) [CommRing T] [Algebra Λ T] (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)), AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev →
    (n < j → CohomologyGroupsVanish 𝒮 𝓜 j) ∧ (Finite M → CohomologyFiniteCardLe 𝒮 𝓜 j c)

def InducedCohomologyUnique : Prop := ∀ (Λ T T' Γ Γ₀ 𝒢 M Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ]
  [Group Γ₀] [Group 𝒢] [AddCommGroup M] [Module Λ M] [MulAction Γ₀ Y] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (κ : Representation Λ K M)
  (𝓜 : Rep.{0} T Γ) (𝓜' : Rep.{0} T' Γ) (ev : 𝓜.V →+ (𝒢 → M)) (ev' : 𝓜'.V →+ (𝒢 → M)) (φ : Γ₀ →* Γ) (𝒜 ℬ : InvariantDownwardFamily Γ₀ Y),
  AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev → AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜' ev' → ∀ j, Nonempty (ComplexCohomology (cyC 𝒜 ℬ (Rep.res φ 𝓜)) j ≃ ComplexCohomology (cyC 𝒜 ℬ (Rep.res φ 𝓜')) j)

def GLLevelSPartGeometry : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) (J : NormFunctor.LvJ L m) (S : Finset (Pl L)), 0 < m → NormFunctor.IsHyperspecialOutsideLevel l J S →
  ∃ e : GLa L m →* GLa L m, (∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1) ∧
    SPartProjection (rationalToAdelicGL₅ L m) (prodGL J) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.levelArithmeticSubgroup l J) e ∧ (∀ g, ∃ γ, e (rationalToAdelicGL₅ L m γ * g) ∈ prodGL J) ∧
    HasGeo ((rationalToAdelicGL₅ L m).comp (NormFunctor.levelArithmeticSubgroup l J).subtype) (NormFunctor.levelAwayFromPrime l J)
      ((InvariantSubspaceFamily.prop (stdRep L (Fin m))).spanDownwardFamily.comap (NormFunctor.levelArithmeticSubgroup l J).subtype id fun _ _ => rfl) (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1)

def UnitaryLevelSPartGeometry : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) (S₀ S : Finset (Pl L)) (J : AutomorphicCohomology.LocalLevelFamily L),
  UnitaryLift.Unr L → AutomorphicCohomology.LevelShape l S₀ S J →
  ∃ e : UUa L →* UUa L, (∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) ∧
    SPartProjection (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) e ∧
    (∀ g, ∃ γ, e (rationalToAdelicUnitary₂ L γ * g) ∈ unitaryProductLevel₂ J) ∧
    HasGeo ((rationalToAdelicUnitary₂ L).comp (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w)
      ((unitaryIsotropicSubspaces L (MonoidHom.id _)).spanDownwardFamily.comap (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J).subtype id fun _ _ => rfl) (2 * Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP L))

end IntegralDuality
end
end
section

open CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ExactSequenceFiniteness

theorem exact_fin {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Function.Exact f g) [Finite A] [Finite C] : Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  have hK : g.ker = f.range := by
    ext x; rw [AddMonoidHom.mem_ker, h x, AddMonoidHom.mem_range]; rfl
  have c1 : Nat.card B = Nat.card (B ⧸ g.ker) * Nat.card g.ker := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have e1 : B ⧸ g.ker ≃+ g.range := QuotientAddGroup.quotientKerEquivRange g
  have c2 : Nat.card (B ⧸ g.ker) ≤ Nat.card C := by
    rw [Nat.card_congr e1.toEquiv]; exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have c3 : Nat.card g.ker ≤ Nat.card A := by
    rw [hK]; exact Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
  have hq : Finite (B ⧸ g.ker) := Finite.of_equiv _ e1.toEquiv.symm
  have hk : Finite g.ker := by rw [hK]; exact Finite.of_surjective _ f.rangeRestrict_surjective
  have n1 : Nat.card (B ⧸ g.ker) ≠ 0 := Nat.card_pos.ne'
  have n2 : Nat.card g.ker ≠ 0 := Nat.card_pos.ne'
  refine ⟨Nat.finite_of_card_ne_zero (by rw [c1]; exact mul_ne_zero n1 n2), ?_⟩
  rw [c1, mul_comm]; exact Nat.mul_le_mul c3 c2

theorem exact_sub {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Function.Exact f g) [Subsingleton A] [Subsingleton C] : Subsingleton B := by
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : B, z = 0 := fun z => by
    obtain ⟨a, ha⟩ := (h z).1 (Subsingleton.elim _ _)
    rw [← ha, Subsingleton.elim a 0, map_zero]
  rw [hx x, hx y]

def sPartHom {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {Γ' : Subgroup Γ} {e : 𝒢 →* 𝒢}
    (hS : SPartProjection ι K Kp Γ' e) : Γ' →* K where
  toFun γ := ⟨e (ι γ), (hS.memG γ).1 γ.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

end ExactSequenceFiniteness

open ExactSequenceFiniteness in
theorem indBd_of (hK : AutomorphicCohomology.ShK) (hF : FinTop) (hC : Cmp) (hL : RelativeLongExactSequence) : IndBd := by
  intro Λ Γ 𝒢 M Y _ _ _ _ _ _ ι K Kp Γ' e κ 𝒮 n hS hW hκ hG hY j
  let ρ : Representation Λ Γ' M := κ.comp (sPartHom hS)
  let a := (ArithmeticGroupCohomology.Level.triv Λ Kp).scalarHeckeAction
  let 𝒮' := 𝒮.comap Γ'.subtype id fun _ _ => rfl
  have hFj := fun i => hF Λ Λ Γ' 𝒢 M Y (ArithmeticGroupCohomology.Level.triv Λ Kp) a ρ (ι.comp Γ'.subtype) 𝒮' n hG rfl i
  let A := Nat.card (AutomorphicCohomology.coefficientCohomology a ρ (ι.comp Γ'.subtype) j)
  let B := fun i => Nat.card (Hcs 𝒮' (AutomorphicCohomology.coefficientModule a ρ (ι.comp Γ'.subtype)) i)
  refine ⟨A + B j + A * B (j + 1), fun T _ _ 𝓜 ev hI => ?_⟩
  obtain ⟨b, -, hb⟩ := hK Λ T Λ Γ 𝒢 M Y ι K Kp Γ' e κ 𝓜 ev a ρ 𝒮 hS hW hI hκ (fun γ h => rfl)
  obtain ⟨β1, -⟩ := (hb j).1
  obtain ⟨β2, -⟩ := (hb j).2
  obtain ⟨β3, -⟩ := (hb (j + 1)).2
  obtain ⟨i, δ, hex⟩ := (hL Γ Y T 𝒮 𝒮 𝓜).2 hY
  have hE := (hex j).2.1
  have eAll : ∀ (Y' : Type) [MulAction Γ Y'], Nonempty Y' →
      ComplexCohomology (cyC (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y') InvariantDownwardFamily.emp 𝓜) j ≃ AutomorphicCohomology.coefficientCohomology a ρ (ι.comp Γ'.subtype) j := fun Y' _ hY' =>
    ((hcRel InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 j).toEquiv.trans (Equiv.ofBijective _ (hC Γ Y' T InvariantDownwardFamily.all InvariantDownwardFamily.all 𝓜 hY' j)).symm).trans
      β1.toEquiv
  have eC : ComplexCohomology (cyC InvariantDownwardFamily.all 𝒮 𝓜) j ≃ Hcs 𝒮' (AutomorphicCohomology.coefficientModule a ρ (ι.comp Γ'.subtype)) j :=
    (hcRel InvariantDownwardFamily.all 𝒮 𝓜 j).toEquiv.trans β2.toEquiv
  have eB : ComplexCohomology (cyC 𝒮 InvariantDownwardFamily.emp 𝓜) j ≃ Hbd 𝒮 𝓜 j := (hcRel 𝒮 InvariantDownwardFamily.emp 𝓜 j).toEquiv
  refine ⟨fun hj => ⟨fun Y' _ hY' => ?_, ?_, ?_⟩, fun hM => ⟨fun Y' _ hY' => ?_, ?_, ?_⟩⟩
  · have := ((hFj j).1 hj).1
    exact (eAll Y' hY').subsingleton
  · have := ((hFj j).1 hj).2
    exact eC.subsingleton
  · have : Subsingleton (groupCohomology 𝓜 j) := by
      have := ((hFj j).1 hj).1; exact β1.toEquiv.subsingleton
    have : Subsingleton (Hcs 𝒮 𝓜 (j + 1)) := by
      have := ((hFj (j + 1)).1 (by omega)).2; exact β3.toEquiv.subsingleton
    have := exact_sub (toBd 𝒮 𝓜 j).toAddMonoidHom (δ j).toAddMonoidHom hE
    exact eB.subsingleton
  · have := ((hFj j).2.1 hM).1
    refine ⟨Finite.of_equiv _ (eAll Y' hY').symm, ?_⟩
    rw [Nat.card_congr (eAll Y' hY')]; omega
  · have := ((hFj j).2.1 hM).2
    refine ⟨Finite.of_equiv _ eC.symm, ?_⟩
    rw [Nat.card_congr eC]; exact Nat.le_add_right_of_le (Nat.le_add_left (B j) A)
  · have : Finite (groupCohomology 𝓜 j) := by
      have := ((hFj j).2.1 hM).1; exact Finite.of_equiv _ β1.toEquiv.symm
    have : Finite (Hcs 𝒮 𝓜 (j + 1)) := by
      have := ((hFj (j + 1)).2.1 hM).2; exact Finite.of_equiv _ β3.toEquiv.symm
    obtain ⟨h1, h2⟩ := exact_fin (toBd 𝒮 𝓜 j).toAddMonoidHom (δ j).toAddMonoidHom hE
    refine ⟨Finite.of_equiv _ eB.symm, ?_⟩
    rw [Nat.card_congr eB]
    have c1 : Nat.card (groupCohomology 𝓜 j) = A := Nat.card_congr β1.toEquiv
    have c2 : Nat.card (Hcs 𝒮 𝓜 (j + 1)) = B (j + 1) := Nat.card_congr β3.toEquiv
    rw [c1, c2] at h2
    exact le_trans h2 (Nat.le_add_left _ _)

end IntegralDuality
end
end
section

open CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InducedCochainIso
variable {T T' Γ₀ Y : Type} [CommRing T] [CommRing T'] [Group Γ₀] [MulAction Γ₀ Y]

def cochainTermwiseEquiv (𝒜 ℬ : InvariantDownwardFamily Γ₀ Y) {N : Rep.{0} T Γ₀} {N' : Rep.{0} T' Γ₀} (u : N.V ≃+ N'.V)
    (hu : ∀ γ x, u (N.ρ γ x) = N'.ρ γ (u x)) (j : ℕ) : coch 𝒜 ℬ N j ≃+ coch 𝒜 ℬ N' j where
  toFun f := ⟨fun y => u (f.1 y), fun γ y => by beta_reduce; rw [f.2.1, hu], fun y h => by beta_reduce; rw [f.2.2 y h, map_zero]⟩
  invFun f := ⟨fun y => u.symm (f.1 y), fun γ y => by
      beta_reduce; rw [f.2.1]; apply u.injective; rw [hu, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply],
    fun y h => by beta_reduce; rw [f.2.2 y h, map_zero]⟩
  left_inv f := Subtype.ext (funext fun y => u.symm_apply_apply _)
  right_inv f := Subtype.ext (funext fun y => u.apply_symm_apply _)
  map_add' f g := Subtype.ext (funext fun y => map_add u _ _)

theorem cochainTermwiseEquiv_d (𝒜 ℬ : InvariantDownwardFamily Γ₀ Y) {N : Rep.{0} T Γ₀} {N' : Rep.{0} T' Γ₀} (u : N.V ≃+ N'.V)
    (hu : ∀ γ x, u (N.ρ γ x) = N'.ρ γ (u x)) (j : ℕ) (f : coch 𝒜 ℬ N j) :
    cochainTermwiseEquiv 𝒜 ℬ u hu (j + 1) (dCo 𝒜 ℬ N j f) = dCo 𝒜 ℬ N' j (cochainTermwiseEquiv 𝒜 ℬ u hu j f) :=
  Subtype.ext (funext fun y => by
    show u ((dCo 𝒜 ℬ N j f).1 y) = (dCo 𝒜 ℬ N' j _).1 y
    rw [dCo_val, dCo_val]
    split_ifs
    · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero u)

variable {Λ Γ 𝒢 M : Type} [CommRing Λ] [Algebra Λ T] [Algebra Λ T'] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {κ : Representation Λ K M} {𝓜 : Rep.{0} T Γ} {𝓜' : Rep.{0} T' Γ} {ev : 𝓜.V →+ (𝒢 → M)}
  {ev' : 𝓜'.V →+ (𝒢 → M)}

theorem rng_eq (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hI' : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜' ev') : ev.range = ev'.range := by
  ext f
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_range]
  exact (hI.rng f).trans (hI'.rng f).symm

def indIso (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hI' : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜' ev') : 𝓜.V ≃+ 𝓜'.V :=
  (AddMonoidHom.ofInjective hI.inj).trans ((AddEquiv.addSubgroupCongr (rng_eq hI hI')).trans
    (AddMonoidHom.ofInjective hI'.inj).symm)

theorem indIso_ev (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hI' : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜' ev') (x : 𝓜.V) : ev' (indIso hI hI' x) = ev x := by
  show ev' ((AddMonoidHom.ofInjective hI'.inj).symm
    (AddEquiv.addSubgroupCongr (rng_eq hI hI') (AddMonoidHom.ofInjective hI.inj x))) = ev x
  rw [← AddMonoidHom.ofInjective_apply hI'.inj, AddEquiv.apply_symm_apply]
  exact AddMonoidHom.ofInjective_apply hI.inj

theorem indIso_rho (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (hI' : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜' ev') (γ : Γ) (x : 𝓜.V) :
    indIso hI hI' (𝓜.ρ γ x) = 𝓜'.ρ γ (indIso hI hI' x) := by
  apply hI'.inj
  funext g
  rw [indIso_ev, hI.act, hI'.act, indIso_ev]

end InducedCochainIso

open InducedCochainIso in
theorem indUq_main : InducedCohomologyUnique := by
  intro Λ T T' Γ Γ₀ 𝒢 M Y _ _ _ _ _ _ _ _ _ _ _ ι K κ 𝓜 𝓜' ev ev' φ 𝒜 ℬ hI hI' j
  let u0 := indIso hI hI'
  let u : (Rep.res φ 𝓜).V ≃+ (Rep.res φ 𝓜').V := u0
  have hu : ∀ γ x, u ((Rep.res φ 𝓜).ρ γ x) = (Rep.res φ 𝓜').ρ γ (u x) := fun γ x => indIso_rho hI hI' (φ γ) x
  exact ⟨CoefficientCohomologyEquiv.hcEquiv (cyC 𝒜 ℬ (Rep.res φ 𝓜)) (cyC 𝒜 ℬ (Rep.res φ 𝓜')) (fun i => cochainTermwiseEquiv 𝒜.fr ℬ.fr u hu i)
    (fun i v => cochainTermwiseEquiv_d 𝒜.fr ℬ.fr u hu i v) j⟩

end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ProductLevelSPart

section gl
variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem splitPart_generalLinear (J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))) (P : Set (Pl E)) (e : GLa E N →* GLa E N)
    (hc : ∀ g w, localComponentGL w (e g) = if w ∈ P then localComponentGL w g else 1) (hi : ∀ g, e (e g) = e g)
    (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    SPartProjection (rationalToAdelicGL₅ E N) (prodGL J) (prodGL fun w => if w ∈ P then ⊤ else J w)
      (⨅ w ∈ P, (J w).comap ((localComponentGL w).comp (rationalToAdelicGL₅ E N))) e where
  idem := hi
  comm := hm
  eK k hk := by
    rw [mem_prod] at hk ⊢
    intro w
    rw [hc]
    split_ifs
    · exact hk w
    · exact one_mem _
  memP g := by
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, hc]
    split_ifs
    · simp only [inv_mul_cancel, one_mem, Subgroup.mem_top]
    · rw [inv_one, one_mul]
  memG γ := by
    rw [mem_prod]
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro h w
      rw [hc]
      split_ifs with hw
      · exact h w hw
      · exact one_mem _
    · intro h w hw
      have := h w
      rwa [hc, if_pos hw] at this
end gl

section uu
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mem_prodUU_iff_forall_cmpUU {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {g : UUa E} :
    g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp only [unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem splitPart_unitary (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) (P : Finset (Pl E)) (e : UUa E →* UUa E)
    (hc : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ P then unitaryLocalComponent w g else 1) (hi : ∀ g, e (e g) = e g)
    (hm : ∀ g h, e h = 1 → e g * h = h * e g) :
    SPartProjection (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ P then ⊤ else J w)
      (⨅ w ∈ P, (J w).comap ((unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ E))) e where
  idem := hi
  comm := hm
  eK k hk := by
    rw [mem_prodUU_iff_forall_cmpUU] at hk ⊢
    intro w
    rw [hc]
    split_ifs
    · exact hk w
    · exact one_mem _
  memP g := by
    rw [mem_prodUU_iff_forall_cmpUU, mem_prodUU_iff_forall_cmpUU]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, hc]
    split_ifs
    · simp only [inv_mul_cancel, one_mem, Subgroup.mem_top]
    · rw [inv_one, one_mul]
  memG γ := by
    rw [mem_prodUU_iff_forall_cmpUU]
    simp only [Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro h w
      rw [hc]
      split_ifs with hw
      · exact h w hw
      · exact one_mem _
    · intro h w hw
      have := h w
      rwa [hc, if_pos hw] at this
end uu
end ProductLevelSPart

open ProductLevelSPart in
theorem glLevelSPartGeometry_of_partGL_of_geoGL (hP : PartGL) (hG : GeneralLinearGeometricData) (hS : GeometricDatumSLevel) : GLLevelSPartGeometry := by
  intro L _ _ m l J S hm hJ
  obtain ⟨e, hc0, hi, hcm, hw⟩ := hP L m (S.filter (· ∈ UnitaryTraceFormula.ovP L l))
  have hc : ∀ g w, localComponentGL w (e g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1 := by
    intro g w
    rw [hc0]
    by_cases hw : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos (Finset.mem_filter.2 ⟨hJ.ell w hw, hw⟩), if_pos hw]
    · rw [if_neg (fun h => hw (Finset.mem_filter.1 h).2), if_neg hw]
  have hL : IsGeneralLinearLevel (prodGL J) := ⟨fun g hg => mem_prod.2 fun w => (hJ.lev.1 w).2 (mem_prod.1 hg w), J, hJ.lev, le_rfl⟩
  have hsp : SPartProjection (rationalToAdelicGL₅ L m) (prodGL J) (NormFunctor.levelAwayFromPrime l J) (NormFunctor.levelArithmeticSubgroup l J) e := splitPart_generalLinear J _ e hc hi hcm
  refine ⟨e, hc, hsp, hw _ hL, ?_⟩
  exact hS (GLq L m) (GLa L m) (RepresentationLines (stdRep L (Fin m))) (RepresentationLines (stdRep L (Fin m))) (rationalToAdelicGL₅ L m) _ _ (NormFunctor.levelArithmeticSubgroup l J) e _ _ _ id
    hsp Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) (hG L m (prodGL J) hm hL hJ.neat)

open ProductLevelSPart in
theorem unitaryLevelSPartGeometry_of_geometricData (hP : UnitarySPartExists) (hG : UnitaryGeometricData) (hS : GeometricDatumSLevel) : UnitaryLevelSPartGeometry := by
  intro _ L _ _ l S₀ S J hU hJ
  obtain ⟨e, hc0, hi, hcm, hw⟩ := hP L S₀ hJ.cj
  have hc : ∀ g w, unitaryLocalComponent w (e g) = if w ∈ S₀ then unitaryLocalComponent w g else 1 := by
    intro g w; rw [hc0]
  have hL : IsUnitaryLevel (unitaryProductLevel₂ J) := ⟨fun g hg => mem_prodUU_iff_forall_cmpUU.2 fun w => (hJ.lev.1 w).2 (mem_prodUU_iff_forall_cmpUU.1 hg w), J, hJ.lev, le_rfl⟩
  have hsp : SPartProjection (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ J) (unitaryProductLevel₂ fun w => if w ∈ S₀ then ⊤ else J w) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) e :=
    splitPart_unitary J S₀ e hc hi hcm
  refine ⟨e, hc, hsp, hw _ hL, ?_⟩
  exact hS (UUq L) (UUa L) (RepresentationLines ((unitaryStandardRep L).comp (MonoidHom.id _))) (RepresentationLines ((unitaryStandardRep L).comp (MonoidHom.id _))) (rationalToAdelicUnitary₂ L) _ _
    (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) e _ _ _ id hsp Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) (hG L (unitaryProductLevel₂ J) hU hL hJ.neat)

end IntegralDuality
end
end
section

open ChangeOfWeight Filter CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace InducedFinitenessVanishing
open Classicality.CoefficientFunctorKernelLift

section
variable {A Γ 𝒢 σ G : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group G] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, Algebra A (R n)]

def IsInducedAtEachLevel {τ : Type} (𝒳 : PrimeToPFunctor A Γ U R) (Q : HeckeMonoidDatum Γ 𝒢 τ) (ι : Γ →* G) (K : Subgroup G) (e : G →* G) : Prop :=
  ∀ a : FiniteCoefficientModule A Q.Δ, (∀ x ∈ 𝒳.I, ∀ v : a.X, x • v = 0) → ∃ κ : Representation A K a.X, (∀ k : K, e k.1 = 1 → κ k = 1) ∧
    ∀ n, IsFiniteKilledByIdealPow 𝒳 n a.X → ∃ ev, AutomorphicCohomology.IsInducedFunctionModule ι K κ (indRep Q (𝒳.F n) a) ev

theorem klEv (𝒳 : PrimeToPFunctor A Γ U R) (X : Type) [AddCommGroup X] [Module A X] (hf : Finite X) (h : ∀ x ∈ 𝒳.I, ∀ v : X, x • v = 0) :
    ∀ᶠ n in (U : Filter ℕ), IsFiniteKilledByIdealPow 𝒳 n X := by
  filter_upwards [tendsto_atTop.1 𝒳.lim 1] with n hn
  refine ⟨hf, (FixedLevelDevissage.kill_iff _).2 fun x hx v => h x ?_ v⟩
  exact Ideal.pow_le_self (by omega) hx

variable {Y : Type} [MulAction Γ Y]

theorem core (hI : IndBd) {τ : Type} (𝒳 : PrimeToPFunctor A Γ U R) (Q : HeckeMonoidDatum Γ 𝒢 τ) (𝒮 : InvariantDownwardFamily Γ Y) (D : ℕ) (ι : Γ →* G)
    (K Kp : Subgroup G) (Γ' : Subgroup Γ) (e : G →* G) (hS : SPartProjection ι K Kp Γ' e) (hw : ∀ g, ∃ γ, e (ι γ * g) ∈ K)
    (hG : HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) D) (hY : Nonempty Y)
    (hP : IsInducedAtEachLevel 𝒳 Q ι K e) (a : FiniteCoefficientModule A Q.Δ) (ha : ∀ x ∈ 𝒳.I, ∀ v : a.X, x • v = 0) :
    ∀ j, ∃ c : ℕ, ∀ n, IsFiniteKilledByIdealPow 𝒳 n a.X → (D < j → CohomologyGroupsVanish 𝒮 (indRep Q (𝒳.F n) a) j) ∧ CohomologyFiniteCardLe 𝒮 (indRep Q (𝒳.F n) a) j c := by
  obtain ⟨κ, hκ, hev⟩ := hP a ha
  intro j
  obtain ⟨c, hc⟩ := hI A Γ G a.X Y ι K Kp Γ' e κ 𝒮 D hS hw hκ hG hY j
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨ev, hm⟩ := hev n hn
  have := hc (MvPolynomial τ (R n)) (indRep Q (𝒳.F n) a) ev hm
  exact ⟨this.1, this.2 a.fin⟩
end

section
variable {A Γ 𝒢 σ G : Type} [CommRing A] [Group Γ] [Group 𝒢] [Group G] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, Algebra A (R n)]

theorem finAllOf (hC : T.Coef) (hK : T.Calc) {Y' : Type} [MulAction Γ Y'] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ)
    (𝒜 ℬ : InvariantDownwardFamily Γ Y') (D : ℕ) (H : ∀ a : FiniteCoefficientModule A P.bare.Δ, (∀ x ∈ 𝒳.I, ∀ v : a.X, x • v = 0) → ∀ j, ∃ c : ℕ, ∀ n,
      IsFiniteKilledByIdealPow 𝒳 n a.X → (D < j → Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) a)) j)) ∧
        Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) a)) j) ∧ Nat.card (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) a)) j) ≤ c) :
    FinAll 𝒳 P 𝒜 ℬ D :=
  DevissageFirstClause.clauseOne hC hK 𝒳 P 𝒜 ℬ D fun M hM j => by
    have hM' := (FixedLevelDevissage.kill_iff _).1 hM
    obtain ⟨c, hc⟩ := H M hM' j
    exact ⟨⟨c, (klEv 𝒳 M.X M.fin hM').mono fun n hn => (hc n hn).2⟩,
      fun hj => (klEv 𝒳 M.X M.fin hM').mono fun n hn => (hc n hn).1 hj⟩

variable {Y : Type} [MulAction Γ Y]

theorem finAll_ind (hC : T.Coef) (hK : T.Calc) (hI : IndBd) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : InvariantDownwardFamily Γ Y) (D : ℕ)
    (ι : Γ →* G) (K Kp : Subgroup G) (Γ' : Subgroup Γ) (e : G →* G) (hS : SPartProjection ι K Kp Γ' e)
    (hw : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (hG : HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) D)
    (hY : Nonempty Y) (hP : IsInducedAtEachLevel 𝒳 P.bare ι K e) :
    (∀ (Y' : Type) [MulAction Γ Y'], Nonempty Y' → FinAll (Y := Y') 𝒳 P InvariantDownwardFamily.all InvariantDownwardFamily.emp D) ∧
      FinAll 𝒳 P InvariantDownwardFamily.all 𝒮 D ∧ FinAll 𝒳 P 𝒮 InvariantDownwardFamily.emp D := by
  refine ⟨fun Y' _ hY' => finAllOf hC hK 𝒳 P _ _ D fun a ha j => ?_, finAllOf hC hK 𝒳 P _ _ D fun a ha j => ?_,
    finAllOf hC hK 𝒳 P _ _ D fun a ha j => ?_⟩
  · obtain ⟨c, hc⟩ := core hI 𝒳 P.bare 𝒮 D ι K Kp Γ' e hS hw hG hY hP a ha j
    exact ⟨c, fun n hn => ⟨fun hj => ((hc n hn).1 hj).1 Y' hY', (hc n hn).2.1 Y' hY'⟩⟩
  · obtain ⟨c, hc⟩ := core hI 𝒳 P.bare 𝒮 D ι K Kp Γ' e hS hw hG hY hP a ha j
    exact ⟨c, fun n hn => ⟨fun hj => ((hc n hn).1 hj).2.1, (hc n hn).2.2.1⟩⟩
  · obtain ⟨c, hc⟩ := core hI 𝒳 P.bare 𝒮 D ι K Kp Γ' e hS hw hG hY hP a ha j
    exact ⟨c, fun n hn => ⟨fun hj => ((hc n hn).1 hj).2.2, (hc n hn).2.2.2⟩⟩

theorem topN_of_isInducedAtEachLevel (hI : IndBd) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒮 : InvariantDownwardFamily Γ Y) (D : ℕ)
    (ι : Γ →* G) (K Kp : Subgroup G) (Γ' : Subgroup Γ) (e : G →* G) (hS : SPartProjection ι K Kp Γ' e)
    (hw : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (hG : HasGeo (ι.comp Γ'.subtype) Kp (𝒮.comap Γ'.subtype id fun _ _ => rfl) D)
    (hY : Nonempty Y) (hP : IsInducedAtEachLevel 𝒳 P ι K e) :
    ∀ (Y' : Type) [MulAction Γ Y'], Nonempty Y' → CohomologyVanishesAbove (Y := Y') 𝒳 P InvariantDownwardFamily.all InvariantDownwardFamily.emp D := by
  intro Y' _ hY' n a j ha hj
  refine FixedLevelDevissage.topLev 𝒳 P InvariantDownwardFamily.all InvariantDownwardFamily.emp n D (fun b hb hbI j hj => ?_) (𝒳.κ n) a ⟨a.fin, ha⟩
    ((FixedLevelDevissage.kill_iff _).1 ha) j hj
  obtain ⟨c, hc⟩ := core hI 𝒳 P 𝒮 D ι K Kp Γ' e hS hw hG hY hP b hbI j
  exact ((hc n hb).1 hj).1 Y' hY'
end
end InducedFinitenessVanishing
end IntegralDuality
end
end
section

open CategoryTheory Rep

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace QuotientProductLevel
variable {Λ T Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)) (Γ₀ : Subgroup Γ)
  [Γ₀.Normal]

def prodQuotientHom : Γ →* 𝒢 × (Γ ⧸ Γ₀) := ι.prod (QuotientGroup.mk' Γ₀)
def levelProdBot : Subgroup (𝒢 × (Γ ⧸ Γ₀)) := K.prod ⊥
def levelFst : levelProdBot K Γ₀ →* K where
  toFun k := ⟨k.1.1, (Subgroup.mem_prod.1 k.2).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
def levelFstRep : Representation Λ (levelProdBot K Γ₀) M := κ.comp (levelFst K Γ₀)
abbrev modQ : Rep.{0} T Γ := coind Γ₀.subtype (res Γ₀.subtype 𝓜)
def evCoind : (modQ 𝓜 Γ₀).V →+ (𝒢 × (Γ ⧸ Γ₀) → M) where
  toFun f p := ev (f.1 (Quotient.out p.2)⁻¹) ((ι (Quotient.out p.2))⁻¹ * p.1)
  map_zero' := by funext p; show ev (0 : 𝓜.V) _ = 0; rw [map_zero]; rfl
  map_add' f f' := by
    funext p; show ev (f.1 _ + f'.1 _) _ = ev (f.1 _) _ + ev (f'.1 _) _; rw [map_add]; rfl

variable {ι K κ 𝓜 ev Γ₀}

theorem evCoind_mk (hM : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (f : (modQ 𝓜 Γ₀).V) (γ : Γ) (g : 𝒢) :
    evCoind ι 𝓜 ev Γ₀ f (g, (γ : Γ ⧸ Γ₀)) = ev (f.1 γ⁻¹) ((ι γ)⁻¹ * g) := by
  show ev (f.1 (Quotient.out (γ : Γ ⧸ Γ₀))⁻¹) ((ι (Quotient.out (γ : Γ ⧸ Γ₀)))⁻¹ * g) = _
  set o := Quotient.out (γ : Γ ⧸ Γ₀)
  have ho : o⁻¹ * γ ∈ Γ₀ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (γ : Γ ⧸ Γ₀))
  have hf := f.2 ⟨(o⁻¹ * γ)⁻¹, inv_mem ho⟩ o⁻¹
  have e1 : ((o⁻¹ * γ)⁻¹ * o⁻¹ : Γ) = γ⁻¹ := by group
  have hf' : f.1 γ⁻¹ = 𝓜.ρ ((o⁻¹ * γ)⁻¹) (f.1 o⁻¹) := by rw [← e1]; exact hf
  rw [hf', hM.act]
  simp only [map_inv, map_mul, inv_inv]
  group

theorem ev_inv (hM : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (f : (modQ 𝓜 Γ₀).V) (γ : Γ) (h : 𝒢) :
    ev (f.1 γ) h = evCoind ι 𝓜 ev Γ₀ f ((ι γ)⁻¹ * h, ((γ⁻¹ : Γ) : Γ ⧸ Γ₀)) := by
  rw [evCoind_mk hM, inv_inv, map_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]

theorem indM_coinduced (hM : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) :
    AutomorphicCohomology.IsInducedFunctionModule (prodQuotientHom ι Γ₀) (levelProdBot K Γ₀) (levelFstRep K κ Γ₀) (modQ 𝓜 Γ₀) (evCoind ι 𝓜 ev Γ₀) where
  inj f f' h := Subtype.ext (funext fun γ => hM.inj (funext fun x => by
    rw [ev_inv hM, ev_inv hM, h]))
  rng F := by
    constructor
    · rintro ⟨f, rfl⟩ k g
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective g.2
      have hk : k.1.2 = 1 := (Subgroup.mem_prod.1 k.2).2
      have e1 : g * k.1 = (g.1 * k.1.1, ((γ : Γ) : Γ ⧸ Γ₀)) := by
        rw [Prod.ext_iff]; simp [hk, hγ]
      have e2 : g = (g.1, ((γ : Γ) : Γ ⧸ Γ₀)) := by rw [Prod.ext_iff]; simp [hγ]
      rw [e1, evCoind_mk hM, e2, evCoind_mk hM, ← mul_assoc]
      exact (hM.rng _).1 ⟨_, rfl⟩ (levelFst K Γ₀ k) _
    · intro hF
      let w : Γ → 𝒢 → M := fun γ h => F ((ι γ)⁻¹ * h, ((γ⁻¹ : Γ) : Γ ⧸ Γ₀))
      have hw : ∀ γ, w γ ∈ Set.range ev := fun γ => (hM.rng _).2 fun k g => by
        have := hF ⟨(k.1, 1), Subgroup.mem_prod.2 ⟨k.2, Subgroup.one_mem _⟩⟩ ((ι γ)⁻¹ * g, ((γ⁻¹ : Γ) : Γ ⧸ Γ₀))
        simp only [w]
        convert this using 2
        · rw [Prod.ext_iff]; simp [mul_assoc]
        · rfl
      choose x hx using hw
      refine ⟨⟨x, fun s h => hM.inj ?_⟩, ?_⟩
      · funext g
        show ev (x (s.1 * h)) g = ev (𝓜.ρ s.1 (x h)) g
        rw [hx, hM.act, hx]
        simp only [w, map_mul, mul_inv_rev, mul_assoc]
        congr 2
        exact QuotientGroup.eq.2 (by simp [mul_assoc, s.2])
      · funext ⟨g, q⟩
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
        rw [evCoind_mk hM]
        show ev (x γ⁻¹) _ = _
        rw [hx]
        simp only [w, map_inv, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  act γ f g := by
    obtain ⟨g, q⟩ := g
    obtain ⟨γ₁, rfl⟩ := QuotientGroup.mk_surjective q
    have e1 : (prodQuotientHom ι Γ₀ γ)⁻¹ * (g, ((γ₁ : Γ) : Γ ⧸ Γ₀)) = ((ι γ)⁻¹ * g, ((γ⁻¹ * γ₁ : Γ) : Γ ⧸ Γ₀)) := by
      rw [Prod.ext_iff]; simp [prodQuotientHom]
    rw [e1, evCoind_mk hM, evCoind_mk hM]
    show ev (f.1 (γ₁⁻¹ * γ)) _ = _
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  sca c f := by
    funext p
    show ev (algebraMap Λ T c • f.1 _) _ = c • ev (f.1 _) _
    rw [hM.sca]; rfl

end QuotientProductLevel
end IntegralDuality
end
end
section

open CategoryTheory ArithmeticGroupCohomology.Top

set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace QuotientProductGeometry
open QuotientProductLevel
variable {Λ Γ 𝒢 M : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
  {ι : Γ →* 𝒢} {K Kp : Subgroup 𝒢} {κ : Representation Λ K M} {Γ' Γ₀ : Subgroup Γ} [Γ₀.Normal] {e : 𝒢 →* 𝒢}

variable (Γ₀) in
def ePartQ (e : 𝒢 →* 𝒢) : 𝒢 × (Γ ⧸ Γ₀) →* 𝒢 × (Γ ⧸ Γ₀) := (e.comp (MonoidHom.fst _ _)).prod 1

theorem splitPart_prodQuotient (h : SPartProjection ι K Kp Γ' e) : SPartProjection (prodQuotientHom ι Γ₀) (levelProdBot K Γ₀) (Kp.prod ⊥) Γ' (ePartQ Γ₀ e) where
  idem g := by simp [ePartQ, h.idem]
  comm g k hk := by
    have hk1 : e k.1 = 1 := congrArg Prod.fst hk
    rw [Prod.ext_iff]; simp [ePartQ, h.comm g.1 k.1 hk1]
  eK k hk := by
    rw [levelProdBot, Subgroup.mem_prod] at hk ⊢
    exact ⟨h.eK _ hk.1, Subgroup.one_mem _⟩
  memP g := by
    rw [levelProdBot, Subgroup.mem_prod, Subgroup.mem_prod, h.memP]
    simp [ePartQ]
  memG γ := by
    rw [levelProdBot, Subgroup.mem_prod, h.memG]
    simp [ePartQ, prodQuotientHom]

theorem weakApproximation_prodQuotient (h : ∀ g, ∃ γ, e (ι γ * g) ∈ K) (g : 𝒢 × (Γ ⧸ Γ₀)) : ∃ γ, ePartQ Γ₀ e (prodQuotientHom ι Γ₀ γ * g) ∈ levelProdBot K Γ₀ := by
  obtain ⟨γ, hγ⟩ := h g.1
  exact ⟨γ, Subgroup.mem_prod.2 ⟨by simpa [ePartQ, prodQuotientHom] using hγ, by simp [ePartQ]⟩⟩

theorem levelFstRep_eq_one (h : ∀ k : K, e k.1 = 1 → κ k = 1) (k : levelProdBot K Γ₀) (hk : ePartQ Γ₀ e k.1 = 1) : levelFstRep K κ Γ₀ k = 1 :=
  h (levelFst K Γ₀ k) (congrArg Prod.fst hk)

variable (Γ₀ Kp) in
def jCos : (𝒢 × (Γ ⧸ Γ₀)) ⧸ (Kp.prod (⊥ : Subgroup (Γ ⧸ Γ₀))) → 𝒢 ⧸ Kp :=
  Quotient.map' Prod.fst fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢; exact (Subgroup.mem_prod.1 hab).1

variable (Γ₀ Kp) in
def sCos : (𝒢 × (Γ ⧸ Γ₀)) ⧸ (Kp.prod (⊥ : Subgroup (Γ ⧸ Γ₀))) → Γ ⧸ Γ₀ :=
  Quotient.lift (s := QuotientGroup.leftRel (Kp.prod (⊥ : Subgroup (Γ ⧸ Γ₀)))) Prod.snd fun a b hab => by
    have := (Subgroup.mem_prod.1 (QuotientGroup.leftRel_apply.mp hab)).2
    rw [Subgroup.mem_bot] at this
    simpa [inv_mul_eq_one] using this

variable (Γ₀ Kp) in
def cosetProdFactors (σ : (𝒢 × (Γ ⧸ Γ₀)) ⧸ (Kp.prod (⊥ : Subgroup (Γ ⧸ Γ₀)))) : (𝒢 ⧸ Kp) × (Γ ⧸ Γ₀) := (jCos Kp Γ₀ σ, sCos Kp Γ₀ σ)

theorem cosetProdFactors_injective : Function.Injective (cosetProdFactors Kp Γ₀) := by
  intro σ σ' h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective σ'
  have h1 : (QuotientGroup.mk a.1 : 𝒢 ⧸ Kp) = QuotientGroup.mk b.1 := congrArg Prod.fst h
  have h2 : a.2 = b.2 := by have h' := congrArg Prod.snd h; exact h'
  apply QuotientGroup.eq.2
  rw [Subgroup.mem_prod]
  exact ⟨QuotientGroup.eq.1 h1, by simp [h2]⟩


theorem hasGeo_prodQuotientHom (hP : GeometricDatumPullback₂) [Finite (Γ ⧸ Γ₀)] {Y : Type} [MulAction Γ' Y] (𝒮 : InvariantDownwardFamily Γ' Y) {n : ℕ}
    (h : HasGeo (ι.comp Γ'.subtype) Kp 𝒮 n) : HasGeo ((prodQuotientHom ι Γ₀).comp Γ'.subtype) (Kp.prod ⊥) 𝒮 n := by
  obtain ⟨X, hX⟩ := h
  have cnt : Countable (Cos ((prodQuotientHom ι Γ₀).comp Γ'.subtype) (Kp.prod ⊥)) := by
    have : Countable (𝒢 ⧸ Kp) := X.nice.cnt
    exact (cosetProdFactors_injective (Kp := Kp) (Γ₀ := Γ₀)).countable
  obtain ⟨X', u, hu⟩ := hP Γ' Γ' Y Y (Cos (ι.comp Γ'.subtype) Kp) (Cos ((prodQuotientHom ι Γ₀).comp Γ'.subtype) (Kp.prod ⊥)) 𝒮 𝒮 n X
    (MonoidHom.id _) id (jCos Kp Γ₀) (fun _ _ h => h) Function.bijective_id (fun _ _ => rfl)
    (fun γ σ => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (s := Kp.prod ⊥) σ
      rfl)
    (fun A => by simp) cnt
    (fun σ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (s := Kp) σ
      refine ⟨Set.range fun q : Γ ⧸ Γ₀ => ((1 : Γ'), (QuotientGroup.mk (g, q) : (𝒢 × (Γ ⧸ Γ₀)) ⧸ (Kp.prod ⊥))),
        Set.finite_range _, fun γ σ' hσ => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (s := Kp.prod ⊥) σ'
      have h1 : a.1⁻¹ * (ι γ.1 * g) ∈ Kp := QuotientGroup.eq.1 hσ
      refine ⟨γ⁻¹, (QuotientGroup.mk' Γ₀ γ.1)⁻¹ * a.2, ?_⟩
      refine Prod.ext (by simp) ?_
      show (QuotientGroup.mk (g, (QuotientGroup.mk' Γ₀ γ.1)⁻¹ * a.2) : (𝒢 × (Γ ⧸ Γ₀)) ⧸ (Kp.prod ⊥)) =
        QuotientGroup.mk (((prodQuotientHom ι Γ₀).comp Γ'.subtype) γ⁻¹ * a)
      apply QuotientGroup.eq.2
      rw [Subgroup.mem_prod]
      refine ⟨?_, by simp [prodQuotientHom]⟩
      have := inv_mem h1
      simpa [prodQuotientHom, mul_assoc] using this)
  refine ⟨X', fun h => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hX h.1
  exact ⟨c, hc, fun ℓ g x => by rw [hu, hu]; exact hc' ℓ g.1 (u x)⟩

end QuotientProductGeometry
end IntegralDuality
end
end
