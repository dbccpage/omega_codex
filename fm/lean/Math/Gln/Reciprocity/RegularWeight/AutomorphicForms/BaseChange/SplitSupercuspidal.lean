import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.PolarisedStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.JacquetModule
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.CliffordPrimeRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.TraceNonvanishing
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SplitSupercuspidalBaseChange

def SupercuspidalBaseChangeExists : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r → IwahoriCharpolyStatements.IsStronglyIrreducible k r → (∀ u ∈ ovP k p, cP u ≠ u ∧ AutomorphicRepresentationsGL.SC (P.loc u)) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) α, w ∉ ovP k p → cP w ≠ w →
  HasIwahoriEigenvector (P.loc w) α →
  ∃ (K : Fld) (_ : NumberField K) (wt : (K →+* ℂ) → Fin (n + 1) → ℤ) (π : Cusp K (Fin (n + 1)))
    (r' : Rep (n + 1) (Ol p)) (B : Finset ℕ) (U : Set (Ideal Zb)) (w' : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w')ˣ) (u : ℕ → Ql p),
    (∃ X : GL (Fin (n + 1)) (Ql p), ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) ∧ FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r' B U ∧
    v.P ∈ U ∧ TameTaylorWilesSystems.Ov w' v.P ∧ TameTaylorWilesSystems.Unif ϖ ∧
    FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w' ϖ u ∧
    (∃ α' : Fin (n + 1) → ℂ, ms α' = ms α ∧ (∀ i, α' i ≠ 0) ∧ ∀ j ≤ n + 1, ι (u j) = refinementEigenvalue w α' (fundamentalCoweight (n + 1) j)) ∧
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ∧ Dec v.P ⊓ Gal k ≤ Gal K ∧
    ∀ φ, IsFrob k v.P φ → ∃ t ∈ Ine v.P ⊓ Gal k, TameTaylorWilesSystems.rc w' v.P (t * φ⁻¹) = ϖ

end EichlerShimuraIwahori.SplitSupercuspidalBaseChange
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SolubleBaseChangeStatements

def IsSolubleChain (k K : Fld) : Prop := Relation.ReflTransGen SolStep k K

def SolubleChainInRangeExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (p m : ℕ) [Fact p.Prime] (S : Finset ℕ) (N : Fld)
    (P₀ : Ideal Zb) (c : G), FiniteDimensional ℚ N → P₀.IsMaximal → PolarisedDeformation.Spl k P₀ → (p : Zb) ∉ P₀ → ¬ Off S P₀ →
    PolarisedDeformation.GreenbergWilesCohomology.Conj c →
  ∃ K : Fld, IsSolubleChain k K ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField p m K ∧ (∀ g ∈ Gal k, Dec (g • P₀) ⊓ Gal k ≤ Gal K) ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off S Q → PolarisedDeformation.Spl K Q) ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off S Q → (∀ g ∈ Gal k, g • P₀ ≠ Q ∧ c • g • P₀ ≠ Q) → loc K Q ≤ Gal N

def SolubleChainToSplitField : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (P₀ : Ideal Zb), P₀.IsMaximal → PolarisedDeformation.Spl k P₀ →
  ∃ K₀ : Fld, IsSolubleChain k K₀ ∧ PolarisedDeformation.Fd K₀ ∧ ∀ g ∈ Gal k, Dec (g • P₀) ⊓ Gal k ≤ Gal K₀

def SolubleBaseChangeApproximant : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r → (∀ u ∈ ovP k p, cP u ≠ u ∧ AutomorphicRepresentationsGL.SC (P.loc u)) →
  ∃ (B₀ : Finset ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ ∧ ∀ (K : Fld) [NumberField K], IsSolubleChain k K →
    AutomorphyLifting.IsDefiniteUnitaryBaseField p (n + 1) K → Irr (Gal K) (gen r) → (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc K Q ≤ Gal N₀) →
    ∃ (wt : (K →+* ℂ) → Fin (n + 1) → ℤ) (π : Cusp K (Fin (n + 1))), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.Wt wt ∧
      AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf (n + 1)) r ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → Off B₀ Q → PolarisedDeformation.Sph π Q ∧ Unram K Q r) ∧
      (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → PolarisedDeformation.Sph π Q) ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Dec v.P ⊓ Gal k ≤ Gal K → ∀ α, HasIwahoriEigenvector (P.loc w) α →
        ∃ α', HasIwahoriEigenvector (π.loc (PolarisedDeformation.pt K v.P v.max).v) α' ∧ EichlerShimuraIwahori.ms α' = EichlerShimuraIwahori.ms α

def LatticeSymmetricPairingExists : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r → IwahoriCharpolyStatements.IsStronglyIrreducible k r →
  ∃ (r' : Rep (n + 1) (Ol p)) (X : GL (Fin (n + 1)) (Ql p)) (c : G) (Y : GL (Fin (n + 1)) (Ol p)),
    (∀ g ∈ Gal k, gen r' g = X * gen r g * X⁻¹) ∧ PolarisedDeformation.GreenbergWilesCohomology.Conj c ∧ FramedDeformation.IsSymmetricPerfectPairing k c r' Y

def RegularSemisimpleImagesSpan : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (P : Cusp k (Fin (n + 1))) (r : Rep (n + 1) (Ol p)),
  IwahoriCharpolyStatements.PrimeRankApproximant k p ι n P r → IwahoriCharpolyStatements.IsStronglyIrreducible k r → ∀ K : Fld, FiniteDimensional ℚ K → Gal K ≤ Gal k →
    Submodule.span (Ql p) ((fun h => (gen r h).val) '' FramedDeformation.RegularSemisimpleElements K r) = ⊤

def IwahoriAtConjugatePlace : Prop := ∀ (K : Fld) [NumberField K] (m : ℕ) (π : Cusp K (Fin m)) (Q : Ideal Zb) (c : G),
  PolarisedDeformation.IsUnitaryConjSelfDual π → PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.HasIwahoriFixedVector π Q → PolarisedDeformation.HasIwahoriFixedVector π (c • Q)

end EichlerShimuraIwahori.SolubleBaseChangeStatements
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SolubleChainConjugation

theorem isSolubleChain_le {k K : Fld} (h : EichlerShimuraIwahori.SolubleBaseChangeStatements.IsSolubleChain k K) : k ≤ K ∧ (FiniteDimensional ℚ k → FiniteDimensional ℚ K) := by
  induction h with
  | refl => exact ⟨le_rfl, id⟩
  | tail _ hs ih => exact ⟨ih.1.trans hs.1, fun _ => hs.2.1⟩

theorem gen_inj {p m : ℕ} [Fact p.Prime] {r r' : Rep m (Ol p)} {g g' : G} (h : gen r g = gen r' g') :
    r g = r' g' := by
  ext i j
  have := congrArg (fun x : GL (Fin m) (Ql p) => x.val i j) h
  simp only [gen, Matrix.GeneralLinearGroup.map_apply] at this
  exact this

theorem gen_eq_one {p m : ℕ} [Fact p.Prime] {r : Rep m (Ol p)} {g : G} (h : gen r g = 1) : r g = 1 := by
  have e : gen r g = gen (fun _ => 1 : Rep m (Ol p)) g := by rw [h]; ext i j; simp [gen]
  exact gen_inj e

theorem exists_max_mem (q : ℕ) (hq : q.Prime) : ∃ Q : Ideal Zb, Q.IsMaximal ∧ (q : Zb) ∈ Q := by
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq) |>.isMaximal
      (by simp [hq.ne_zero])
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by
      intro x hx
      have hx' : ((x : ℤ) : Zb) = 0 := by simpa using hx
      have : x = 0 := by exact_mod_cast hx'
      simp [this])
  refine ⟨Q, hQ, ?_⟩
  have : ((q : ℤ)) ∈ Q.comap (algebraMap ℤ Zb) := by rw [e]; exact Ideal.subset_span rfl
  simpa using this

section conj
variable {p m : ℕ} [Fact p.Prime] {K : Fld} {r r' : Rep m (Ol p)} {X : GL (Fin m) (Ql p)}

theorem unram_conj (hc : ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) {Q : Ideal Zb} (h : Unram K Q r) :
    Unram K Q r' := fun g hg => gen_eq_one (by
  have e : gen r g = 1 := by simp [gen, h g hg]
  rw [hc g hg.2, e]; simp)

theorem charpoly_conj (hc : ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) {g : G} (hg : g ∈ Gal K) :
    (gen r' g).val.charpoly = (gen r g).val.charpoly := by
  rw [hc g hg, Units.val_mul, Units.val_mul]
  have := Matrix.charpoly_units_conj X (gen r g).val
  rwa [← Matrix.coe_units_inv] at this

theorem isRep_mono {k : Fld} (h : IsRep (Gal k) r') (hK : Gal K ≤ Gal k) : IsRep (Gal K) r' :=
  ⟨fun a ha b hb => h.1 a (hK ha) b (hK hb), h.2.mono hK⟩

theorem prg_of_gal_le {k : Fld} {c : G} {Y : GL (Fin m) (Ol p)} (h : FramedDeformation.IsSymmetricPerfectPairing k c r' Y) (hK : Gal K ≤ Gal k) :
    FramedDeformation.IsSymmetricPerfectPairing K c r' Y := ⟨h.1, fun g hg => h.2 g (hK hg)⟩

theorem attached_of_conj [NumberField K] {π : AutomorphicRepresentationsGL.Cusp K (Fin m)} {ι : Ql p ≃+* ℂ} {e : ℤ} (h : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r)
    (hr : IsRep (Gal K) r') (hc : ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹) : AutomorphyLifting.E.IsAttachedHalfExponent π ι e r' := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨hr, B, fun P hP hO => ⟨(hB P hP hO).1, unram_conj hc (hB P hP hO).2.1, fun φ hφ => ?_⟩⟩
  rw [charpoly_conj hc (inv_mem hφ.1)]
  exact (hB P hP hO).2.2 φ hφ

theorem isRep_conj {k : Fld} (h : IsRep (Gal k) r) (hc : ∀ g ∈ Gal k, gen r' g = X * gen r g * X⁻¹) :
    IsRep (Gal k) r' := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e1 : gen (fun _ => r' a * r' b : Rep m (Ol p)) (a * b) = gen r' a * gen r' b := by
      ext i j; simp [gen]
    have e2 : gen r (a * b) = gen r a * gen r b := by
      ext i j; simp [gen, h.1 a ha b hb]
    refine gen_inj (r' := fun _ => r' a * r' b) (g' := a * b) ?_
    rw [e1, hc _ (mul_mem ha hb), hc a ha, hc b hb, e2]
    group
  · have hcont : Continuous fun M : Matrix (Fin m) (Fin m) (Ql p) =>
        (X : Matrix (Fin m) (Fin m) (Ql p)) * M * ((X⁻¹ : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p)) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    refine (hcont.comp_continuousOn h.2).congr fun g hg => ?_
    simp [hc g hg]

theorem big_conj {k : Fld} (hK : Gal K ≤ Gal k) (hc : ∀ g ∈ Gal k, gen r' g = X * gen r g * X⁻¹)
    (h : Submodule.span (Ql p) ((fun h => (gen r h).val) '' FramedDeformation.RegularSemisimpleElements K r) = ⊤) :
    Submodule.span (Ql p) ((fun h => (gen r' h).val) '' FramedDeformation.RegularSemisimpleElements K r') = ⊤ := by
  have hcK : ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹ := fun g hg => hc g (hK hg)
  let f : Matrix (Fin m) (Fin m) (Ql p) →ₗ[Ql p] Matrix (Fin m) (Fin m) (Ql p) :=
    (LinearMap.mulLeft (Ql p) (X : Matrix (Fin m) (Fin m) (Ql p))).comp
      (LinearMap.mulRight (Ql p) ((X⁻¹ : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p)))
  have hf : ∀ A, f A = (X : Matrix (Fin m) (Fin m) (Ql p)) * A * ((X⁻¹ : GL (Fin m) (Ql p)) : Matrix _ _ _) := by
    intro A; simp [f, mul_assoc]
  have hS : FramedDeformation.RegularSemisimpleElements K r' = FramedDeformation.RegularSemisimpleElements K r := by
    ext g
    simp only [FramedDeformation.RegularSemisimpleElements, Set.mem_ofPred_eq]
    exact and_congr_right fun hg => by rw [charpoly_conj hcK (Subgroup.mem_inf.1 hg).1]
  have himg : (fun h => (gen r' h).val) '' FramedDeformation.RegularSemisimpleElements K r' = f '' ((fun h => (gen r h).val) '' FramedDeformation.RegularSemisimpleElements K r) := by
    rw [hS, Set.image_image]
    refine Set.image_congr fun g hg => ?_
    rw [hf, hcK g (Subgroup.mem_inf.1 hg.1).1]
    simp
  rw [himg, ← Submodule.map_span, h, Submodule.map_top, LinearMap.range_eq_top]
  intro A
  refine ⟨((X⁻¹ : GL (Fin m) (Ql p)) : Matrix _ _ _) * A * (X : Matrix (Fin m) (Fin m) (Ql p)), ?_⟩
  rw [hf]
  simp [← mul_assoc]

end conj

end EichlerShimuraIwahori.SolubleChainConjugation
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.HeckeOperatorUniformizerChange

section split
variable {k K : Fld} [NumberField k] [NumberField K] {P : Ideal Zb}

theorem loc_eq (hK : Gal K ≤ Gal k) (hd : Dec P ⊓ Gal k ≤ Gal K) : loc K P = loc k P :=
  le_antisymm (inf_le_inf_left _ hK) (le_inf inf_le_left hd)

theorem residueCard_eq_of_decomposition_le₂ (hP : P.IsMaximal) (hK : Gal K ≤ Gal k) (hd : Dec P ⊓ Gal k ≤ Gal K) : GaloisComparison.qq K P = GaloisComparison.qq k P :=
  TameTaylorWilesSystems.UnitaryFormTowers.residueCard_eq_of_localGroup_eq inferInstance inferInstance hP (loc_eq hK hd)

theorem isFrob_up (hP : P.IsMaximal) (hK : Gal K ≤ Gal k) (hd : Dec P ⊓ Gal k ≤ Gal K) {φ : G}
    (hφ : IsFrob k P φ) : IsFrob K P φ := by
  refine ⟨hd (LocalLiftingRing.B.frob_loc inferInstance hP hφ), fun x => ?_⟩
  have e : Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := residueCard_eq_of_decomposition_le₂ hP hK hd
  rw [e]; exact hφ.2 x

theorem absNorm_eq {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hK : Gal K ≤ Gal k) (hd : Dec v.P ⊓ Gal k ≤ Gal K) :
    Ideal.absNorm (PolarisedDeformation.pt K v.P v.max).v.asIdeal = Ideal.absNorm w.asIdeal := by
  rw [TameTaylorWilesSystems.UnitaryFormTowers.absNorm_pt v.max, residueCard_eq_of_decomposition_le₂ v.max hK hd, ← TameTaylorWilesSystems.UnitaryFormTowers.absNorm_pt (K := k) v.max]
  congr 1
  exact v.ov.symm

theorem rc_frob (hP : P.IsMaximal) (hK : Gal K ≤ Gal k) (hd : Dec P ⊓ Gal k ≤ Gal K) {w' : TameTaylorWilesSystems.Pl K}
    (hO : TameTaylorWilesSystems.Ov w' P) {φ : G} (hφ : IsFrob k P φ) : ∃ t ∈ Ine P ⊓ Gal k, TameTaylorWilesSystems.rc w' P (t * φ⁻¹) = SymplecticTransfer.unif w' := by
  have hF := isFrob_up hP hK hd hφ
  have R := TameTaylorWilesSystems.T.rc K w' P hO
  obtain ⟨g, -, hg, -, -⟩ := R.2.1 (SymplecticTransfer.unif w')
  have hi := EichlerShimuraIwahori.FrobeniusCosetHeckeRoot.frob_coset hO hF EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser hg
  refine ⟨(g⁻¹ * φ⁻¹)⁻¹, ⟨(inv_mem hi).1, hK (inv_mem hi).2⟩, ?_⟩
  have v1 := R.2.2.2 φ hF
  have h1 : TameTaylorWilesSystems.rc w' P φ⁻¹ ≠ 0 := fun h => by
    rw [h, map_zero] at v1; exact WithZero.exp_ne_zero v1.symm
  have e1 : TameTaylorWilesSystems.rc w' P φ = (TameTaylorWilesSystems.rc w' P φ⁻¹)⁻¹ := by
    have := (R.2.2.1 φ⁻¹ φ⁻¹ h1 h1).2; rwa [inv_inv] at this
  have h2 : TameTaylorWilesSystems.rc w' P φ ≠ 0 := by rw [e1]; exact inv_ne_zero h1
  have hg0 : TameTaylorWilesSystems.rc w' P g ≠ 0 := by rw [hg]; exact Units.ne_zero _
  have m1 := (R.2.2.1 φ g h2 hg0).1
  have h3 : TameTaylorWilesSystems.rc w' P (φ * g) ≠ 0 := by rw [m1]; exact mul_ne_zero h2 hg0
  have m2 := (R.2.2.1 (φ * g) φ⁻¹ h3 h1).1
  rw [show (g⁻¹ * φ⁻¹)⁻¹ * φ⁻¹ = φ * g * φ⁻¹ by group, m2, m1, hg, e1]
  field_simp

end split

section iw
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem heckeOperator_mul_right_of_mem {H : Type} [Group H] (ρ : Rp H) (J : Subgroup H) (t e : H) (he : e ∈ J) (y : ρ.Y) :
    UnitaryBaseChange.hk ρ J (t * e) y = UnitaryBaseChange.hk ρ J t y := by
  have h : UnitaryTraceComparison.dc J (t * e) = UnitaryTraceComparison.dc J t := by
    ext c
    simp only [UnitaryTraceComparison.dc, Set.mem_ofPred_eq]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    have : ((u * (t * e) : H) : H ⧸ J) = ((u * t : H) : H ⧸ J) :=
      QuotientGroup.eq.2 (by rw [show (u * (t * e))⁻¹ * (u * t) = e⁻¹ by group]; exact J.inv_mem he)
    rw [this]
  unfold UnitaryBaseChange.hk
  rw [h]

theorem diagonalPowerOnSet_eq_mul_iwahori {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (S : Finset (Fin N)) :
    ∃ e ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w N, TameTaylorWilesSystems.diagonalPowerOnSet ϖ S = TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) S * e := by
  refine ⟨TameTaylorWilesSystems.ParahoricBlocks.dgU fun i => (SymplecticTransfer.unif w ^ (if i ∈ S then (1 : ℤ) else 0))⁻¹ * ϖ ^ (if i ∈ S then (1 : ℤ) else 0),
    TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mem_iwahoriSubgroup TameTaylorWilesSystems.finIdx fun i => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, TameTaylorWilesSystems.ParahoricBlocks.v_zpow hϖ,
      TameTaylorWilesSystems.ParahoricBlocks.v_zpow EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser, inv_mul_cancel₀ WithZero.exp_ne_zero]
  · rw [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.ParahoricBlocks.uniformiserDiagonal_eq, TameTaylorWilesSystems.ParahoricBlocks.uniformiserDiagonal_eq, ← TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mul]
    congr 1
    funext i
    simp

theorem iwahoriHeckeOperator_eq_fundamentalCoweight {ϖ : (TameTaylorWilesSystems.Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (ρ : Rp (GLv (Fin N) w)) {y : ρ.Y}
    (hy : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w N, ρ.π k y = y) (j : ℕ) :
    TameTaylorWilesSystems.hkR ρ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS N j)) y =
      UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N j)) y := by
  have := (TameTaylorWilesSystems.finIdx E w N (fun i => i.val) (fun i => i.val) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS N j))).1
  obtain ⟨e, he, h⟩ := diagonalPowerOnSet_eq_mul_iwahori hϖ (TameTaylorWilesSystems.firstS N j)
  rw [LocallySymmetricDeRham.HeckeIwahoriComparison.heckeOperator_eq_hk_of_fixed ρ _ _ hy, h, heckeOperator_mul_right_of_mem ρ _ _ _ he, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_local_eq_iwahori, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.diagonalPowerOnSet_eq_fundamentalCoweight]

end iw

end EichlerShimuraIwahori.HeckeOperatorUniformizerChange
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.MonomialNonvanishingStatements
def MonoKill : Prop := ∀ (k : Fld) (B : Finset ℕ) (N p : ℕ) [Fact p.Prime], FiniteDimensional ℚ k → N.Prime →
  ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver k L ∧ ∀ r : Rep N (Ol p), IsRep (Gal k) r →
    (∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P r) → MonomialRepresentationLines.IsMonomialRep k r →
    ∃ g ∈ Gal k, ∀ h ∈ Gal L, (gen r (g * h)).val.trace = 0
def NonVan : Prop := ∀ (k L : Fld) (N p : ℕ) [Fact p.Prime] (R₁ : Rep N (Ol p)) (c : G → (Ol p)ˣ),
  FiniteDimensional ℚ k → FiniteDimensional ℚ L → GalOver k L → IsRep (Gal k) R₁ → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R₁) →
  IsHom (Gal k) c →
  (∀ v : Fin N → Ql p, (∀ h ∈ Gal L, (gen R₁ h).val *ᵥ v = ((c h : Ol p) : Ql p) • v) → v = 0) →
  ∀ g ∈ Gal k, ∃ h ∈ Gal L, (gen R₁ (g * h)).val.trace + ((c (g * h) : Ol p) : Ql p) ≠ 0
def ChoiceC : Prop := ∀ (k : Fld) (N p : ℕ) [Fact p.Prime] (R₁ : Rep N (Ol p)) (c : Fin (N + 1) → G → (Ol p)ˣ),
  (∀ i j, i ≠ j → ∀ L : Fld, FiniteDimensional ℚ L → ∃ h ∈ Gal L ⊓ Gal k, c i h ≠ c j h) →
  ∃ i, ∀ L : Fld, FiniteDimensional ℚ L → ∀ v : Fin N → Ql p,
    (∀ h ∈ Gal L ⊓ Gal k, (gen R₁ h).val *ᵥ v = ((c i h : Ol p) : Ql p) • v) → v = 0
def DistinctInfinityTypeCharactersDiffer : Prop := ∀ (k : Fld) [NumberField k] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (χ χ' : AutomorphicRepresentationsGL.Hecke k)
  (a a' : (k →+* ℂ) → ℤ) (ν ν' : G → (Ol l)ˣ), LocalCoefficients.IsRChar ι χ a ν → LocalCoefficients.IsRChar ι χ' a' ν' → a ≠ a' →
  ∀ L : Fld, FiniteDimensional ℚ L → ∃ h ∈ Gal L ⊓ Gal k, ν h ≠ ν' h
end EichlerShimuraIwahori.MonomialNonvanishingStatements
end
end
section
set_option linter.unusedVariables false
noncomputable section
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.PermutationTraceDerangement
section
variable {K : Type} [Field K] {n : ℕ} {ι : Type} {H : Set G}
theorem eig_indep (A : G → Matrix (Fin n) (Fin n) K) (c : ι → G → K) (v : ι → Fin n → K)
    (hv : ∀ i, v i ≠ 0) (he : ∀ i, ∀ h ∈ H, A h *ᵥ v i = c i h • v i)
    (hs : ∀ i j, i ≠ j → ∃ h ∈ H, c i h ≠ c j h) : LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _ i hi; simp at hi
  | @insert j s hj ih =>
    intro g hg
    have key : ∀ h ∈ H, ∑ i ∈ s, (g i * (c i h - c j h)) • v i = 0 := by
      intro h hh
      have h1 := congrArg (fun w => A h *ᵥ w) hg
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero, he _ h hh] at h1
      rw [Finset.sum_insert hj] at hg h1
      have h2 := congrArg (fun w => c j h • w) hg
      simp only [smul_add, Finset.smul_sum, smul_zero] at h2
      have h3 : ∑ i ∈ s, (g i * (c i h - c j h)) • v i =
          (g j • c j h • v j + ∑ i ∈ s, g i • c i h • v i) - (c j h • g j • v j + ∑ i ∈ s, c j h • g i • v i) := by
        rw [smul_comm (c j h) (g j) (v j)]
        simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_sub, sub_smul, mul_smul, mul_smul, smul_comm (c j h) (g i)]
      rw [h3, h1, h2, sub_self]
    have hs0 : ∀ i ∈ s, g i = 0 := by
      intro i hi
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      obtain ⟨h, hh, hne⟩ := hs i j hij
      have := ih (fun i => g i * (c i h - c j h)) (key h hh) i hi
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
    have hgj : g j • v j = 0 := by
      rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun i hi => by rw [hs0 i hi, zero_smul]), add_zero] at hg
      exact hg
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (smul_eq_zero.1 hgj).resolve_right (hv _)
    · exact hs0 i hi
end
end EichlerShimuraIwahori.PermutationTraceDerangement

namespace EichlerShimuraIwahori.PermutationTraceDerangement
theorem choiceC : MonomialNonvanishingStatements.ChoiceC := by
  intro k N p _ R₁ c hc
  by_contra hno
  push Not at hno
  choose L hL v hv hv0 using hno
  let L' : Fld := ⨆ i, L i
  have hfd : FiniteDimensional ℚ L' := by
    have := fun i => hL i
    exact IntermediateField.finiteDimensional_iSup_of_finite
  have hle : ∀ i, Gal L' ⊓ Gal k ≤ Gal (L i) ⊓ Gal k := fun i =>
    inf_le_inf_right _ (Gal_anti (le_iSup L i))
  have hli : LinearIndependent (Ql p) v := by
    refine eig_indep (H := (Gal L' ⊓ Gal k : Subgroup G)) (fun g => (gen R₁ g).val)
      (fun i g => ((c i g : Ol p) : Ql p)) v hv0 (fun i h hh => hv i h (hle i hh)) ?_
    intro i j hij
    obtain ⟨h, hh, hne⟩ := hc i j hij L' hfd
    refine ⟨h, hh, fun e => hne ?_⟩
    exact Units.ext (Subtype.ext e)
  have := hli.fintype_card_le_finrank
  simp at this
end EichlerShimuraIwahori.PermutationTraceDerangement
end
section
open scoped Matrix Classical
namespace EichlerShimuraIwahori.PermutationTraceDerangement
section
variable {K : Type} [Field K] {n : ℕ}
theorem line_eq {l : Submodule K (Fin n → K)} (h1 : Module.finrank K l = 1) {b : Fin n → K} (hb : b ∈ l)
    (hb0 : b ≠ 0) : K ∙ b = l := by
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hb) ?_
  rw [h1, finrank_span_singleton hb0]
theorem trace_perm (S : Finset (Submodule K (Fin n → K))) (hcard : S.card = n)
    (h1 : ∀ l ∈ S, Module.finrank K l = 1) (htop : S.sup id = ⊤) (f : (Fin n → K) →ₗ[K] (Fin n → K))
    (hf : ∀ l ∈ S, l.map f ∈ S ∧ l.map f ≠ l) : LinearMap.trace K _ f = 0 := by
  have hex : ∀ l : S, ∃ b ∈ (l : Submodule K (Fin n → K)), b ≠ 0 := fun l =>
    Submodule.exists_mem_ne_zero_of_ne_bot (fun e => by
      have := h1 l l.2; rw [e, finrank_bot] at this; exact zero_ne_one this)
  choose b hb hb0 using hex
  have hsp : ∀ l : S, K ∙ b l = l := fun l => line_eq (h1 l l.2) (hb l) (hb0 l)
  have hle : ⊤ ≤ Submodule.span K (Set.range b) := by
    rw [← htop]
    refine Finset.sup_le fun l hl => ?_
    have e := hsp ⟨l, hl⟩
    simp only [id]
    calc l = K ∙ b ⟨l, hl⟩ := e.symm
      _ ≤ _ := Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (⟨l, hl⟩ : S)))
  have hc : Fintype.card S = Module.finrank K (Fin n → K) := by
    rw [Fintype.card_coe, hcard, Module.finrank_fin_fun]
  let B := basisOfTopLeSpanOfCardEqFinrank b hle hc
  have hB : ∀ l, B l = b l := fun l => by simp [B]
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hB]
  obtain ⟨hS, hne⟩ := hf l l.2
  have hm : f (b l) ∈ (l : Submodule K (Fin n → K)).map f := Submodule.mem_map_of_mem (hb l)
  have e2 : K ∙ b ⟨_, hS⟩ = (l : Submodule K (Fin n → K)).map f := hsp _
  rw [← e2, Submodule.mem_span_singleton] at hm
  obtain ⟨t, ht⟩ := hm
  rw [← ht, ← hB, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
  intro e
  apply hne
  have : (⟨_, hS⟩ : S) = l := e
  exact congrArg Subtype.val this
end
end EichlerShimuraIwahori.PermutationTraceDerangement
end
section
open scoped Classical
namespace EichlerShimuraIwahori.PermutationTraceDerangement
theorem exists_derangement_of_transitive_prime_card {M X : Type} [Group M] [Fintype X] (φ : M →* Equiv.Perm X)
    (hX : (Fintype.card X).Prime) (ht : ∀ x y, ∃ m, φ m x = y) : ∃ m, ∀ x, φ m x ≠ x := by
  have : Fact (Fintype.card X).Prime := ⟨hX⟩
  have hne : Nonempty X := Fintype.card_pos_iff.1 hX.pos
  obtain ⟨x₀⟩ := hne
  let R := φ.range
  haveI : Fintype R := Fintype.ofFinite R
  have horb : MulAction.orbit R x₀ = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := ht x₀ y
    exact ⟨⟨φ m, m, rfl⟩, hm⟩
  have hdvd : Fintype.card X ∣ Fintype.card R := by
    have h1 := MulAction.index_stabilizer (G := R) x₀
    rw [horb, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
    rw [← h1, ← Nat.card_eq_fintype_card]
    exact Subgroup.index_dvd_card _
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card (Fintype.card X) hdvd
  have ho : orderOf (σ : Equiv.Perm X) = Fintype.card X := by
    rw [Subgroup.orderOf_coe, hσ]
  have hc := Equiv.Perm.isCycle_of_prime_order'' hX ho
  have hsupp : (σ : Equiv.Perm X).support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← hc.orderOf, ho]
  obtain ⟨m, hm⟩ := σ.2
  refine ⟨m, fun x => ?_⟩
  have hx : x ∈ (σ : Equiv.Perm X).support := by rw [hsupp]; exact Finset.mem_univ x
  rw [hm]
  exact Equiv.Perm.mem_support.1 hx
end EichlerShimuraIwahori.PermutationTraceDerangement
end
end
end
section
set_option linter.unusedVariables false
noncomputable section
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.MonomialAnnihilation
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
theorem map_mul' {M : Type} [Group M] (ψ : M →* (V ≃ₗ[K] V)) (a b : M) (l : Submodule K V) :
    l.map (ψ (a * b) : V →ₗ[K] V) = (l.map (ψ b : V →ₗ[K] V)).map (ψ a : V →ₗ[K] V) := by
  rw [← Submodule.map_comp, map_mul]; rfl
theorem map_one' {M : Type} [Group M] (ψ : M →* (V ≃ₗ[K] V)) (l : Submodule K V) :
    l.map (ψ 1 : V →ₗ[K] V) = l := by
  rw [map_one]; exact Submodule.map_id l
def permHom {M : Type} [Group M] (ψ : M →* (V ≃ₗ[K] V)) (S : Finset (Submodule K V))
    (hS : ∀ m, ∀ l ∈ S, l.map (ψ m : V →ₗ[K] V) ∈ S) : M →* Equiv.Perm S where
  toFun m := {
    toFun := fun l => ⟨(l : Submodule K V).map (ψ m : V →ₗ[K] V), hS m l l.2⟩
    invFun := fun l => ⟨(l : Submodule K V).map (ψ m⁻¹ : V →ₗ[K] V), hS m⁻¹ l l.2⟩
    left_inv := fun l => Subtype.ext (by
      simp only; rw [← map_mul', inv_mul_cancel, map_one'])
    right_inv := fun l => Subtype.ext (by
      simp only; rw [← map_mul', mul_inv_cancel, map_one']) }
  map_one' := Equiv.ext fun l => Subtype.ext (map_one' ψ l)
  map_mul' a b := Equiv.ext fun l => Subtype.ext (map_mul' ψ a b l)
theorem permHom_apply {M : Type} [Group M] (ψ : M →* (V ≃ₗ[K] V)) (S : Finset (Submodule K V)) hS m l :
    ((permHom ψ S hS m l : S) : Submodule K V) = (l : Submodule K V).map (ψ m : V →ₗ[K] V) := rfl
end
end EichlerShimuraIwahori.MonomialAnnihilation

namespace EichlerShimuraIwahori.MonomialAnnihilation
open MonomialRepresentationLines
variable {k : Fld} {N p : ℕ} [Fact p.Prime] {r : Rep N (Ol p)}
abbrev PadicColumnSpace (p N : ℕ) [Fact p.Prime] : Type := Fin N → Ql p
theorem trace_lin (A : GL (Fin N) (Ql p)) :
    LinearMap.trace (Ql p) (PadicColumnSpace p N) (lin A : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = A.val.trace := by
  have e : (lin A : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = Matrix.toLin' A.val :=
    LinearMap.ext fun v => by rw [Matrix.toLin'_apply]; exact lin_apply A v
  rw [e, Matrix.trace_toLin'_eq]
theorem map_gen_mul (hr : IsRep (Gal k) r) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) (l : Submodule (Ql p) (PadicColumnSpace p N)) :
    l.map (lin (gen r (a * b)) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) =
      (l.map (lin (gen r b) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N)).map (lin (gen r a) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) := by
  rw [gen_mul hr ha hb, map_mul, ← Submodule.map_comp]; rfl
theorem exists_galois_derangement_of_lines (hr : IsRep (Gal k) r) (hN : N.Prime) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (hc : S.card = N) (hst : ∀ g ∈ Gal k, ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S)
    (htr : ∀ l ∈ S, ∀ l' ∈ S, ∃ g ∈ Gal k, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = l') :
    ∃ g ∈ Gal k, ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ≠ l := by
  let φ := permHom (galoisRepLinearEquivHom hr) S (fun m l hl => hst m m.2 l hl)
  have hcard : (Fintype.card S).Prime := by rw [Fintype.card_coe, hc]; exact hN
  obtain ⟨m, hm⟩ := PermutationTraceDerangement.exists_derangement_of_transitive_prime_card φ hcard (fun x y => by
    obtain ⟨g, hg, e⟩ := htr x x.2 y y.2
    exact ⟨⟨g, hg⟩, Subtype.ext e⟩)
  refine ⟨m, m.2, fun l hl e => hm ⟨l, hl⟩ (Subtype.ext e)⟩
theorem mono_trace (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (hc : S.card = N) (h1 : ∀ l ∈ S, Module.finrank (Ql p) l = 1) (htop : S.sup id = ⊤)
    (hst : ∀ g ∈ Gal k, ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S) {g h : G}
    (hg : g ∈ Gal k) (hmv : ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ≠ l) (hh : h ∈ Gal k)
    (hfix : ∀ l ∈ S, l.map (lin (gen r h) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = l) : (gen r (g * h)).val.trace = 0 := by
  rw [← trace_lin]
  refine PermutationTraceDerangement.trace_perm S hc h1 htop _ fun l hl => ?_
  rw [map_gen_mul hr hg hh, hfix l hl]
  exact ⟨hst g hg l hl, hmv l hl⟩
end EichlerShimuraIwahori.MonomialAnnihilation
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.MonomialAnnihilation
section
variable {K : Type} [Field K] {n : ℕ}
theorem mem_line {b v : Fin n → K} (hb : b ≠ 0) : v ∈ K ∙ b ↔ ∀ i j, v i * b j = v j * b i := by
  constructor
  · rintro h i j
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hc; push Not at hc; exact hb (funext hc)
    refine Submodule.mem_span_singleton.2 ⟨v j / b j, funext fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have := h i j
    field_simp
    linear_combination this.symm
theorem map_line (f : (Fin n → K) ≃ₗ[K] (Fin n → K)) {b : Fin n → K} (hb : b ≠ 0) :
    (K ∙ b).map (f : (Fin n → K) →ₗ[K] (Fin n → K)) = K ∙ b ↔ f b ∈ K ∙ b := by
  have e : (K ∙ b).map (f : (Fin n → K) →ₗ[K] (Fin n → K)) = K ∙ f b := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  rw [e]
  constructor
  · intro h; rw [← h]; exact Submodule.mem_span_singleton_self _
  · intro h
    have h1 : Module.finrank K (K ∙ b) = 1 := finrank_span_singleton hb
    have h0 : f b ≠ 0 := (LinearEquiv.map_ne_zero_iff f).2 hb
    exact PermutationTraceDerangement.line_eq (l := K ∙ b) (b := f b) h1 h h0
end
end EichlerShimuraIwahori.MonomialAnnihilation

namespace EichlerShimuraIwahori.MonomialAnnihilation
open MonomialRepresentationLines MonomialAnnihilation
variable {k : Fld} {N p : ℕ} [Fact p.Prime] {r : Rep N (Ol p)}
def pointwiseLineStabilizer (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) : Subgroup G where
  carrier := {g | g ∈ Gal k ∧ ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = l}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun l hl => by
    rw [map_gen_mul hr ha.1 hb.1, hb.2 l hl, ha.2 l hl]⟩
  one_mem' := ⟨one_mem _, fun l hl => by
    rw [gen_one hr, map_one]; exact Submodule.map_id l⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun l hl => by
    have h1 := map_gen_mul hr (inv_mem ha.1) ha.1 l
    rw [ha.2 l hl, inv_mul_cancel, gen_one hr, map_one] at h1
    exact (h1.symm.trans (Submodule.map_id l))⟩
theorem mem_pointwiseLineStabilizer (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) (g : G) :
    g ∈ pointwiseLineStabilizer hr S ↔ g ∈ Gal k ∧ ∀ l ∈ S, l.map (lin (gen r g) : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) = l := Iff.rfl
theorem pointwiseLineStabilizer_le_gal (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) : pointwiseLineStabilizer hr S ≤ Gal k :=
  fun _ h => h.1
theorem isClosed_pointwiseLineStabilizer (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (h1 : ∀ l ∈ S, Module.finrank (Ql p) l = 1) : IsClosed (pointwiseLineStabilizer hr S : Set G) := by
  have hex : ∀ l : S, ∃ b ∈ (l : Submodule (Ql p) (PadicColumnSpace p N)), b ≠ 0 := fun l =>
    Submodule.exists_mem_ne_zero_of_ne_bot (fun e => by
      have := h1 l l.2; rw [e, finrank_bot] at this; exact zero_ne_one this)
  choose b hb hb0 using hex
  have hsp : ∀ l : S, Ql p ∙ b l = l := fun l => PermutationTraceDerangement.line_eq (h1 l l.2) (hb l) (hb0 l)
  let F : Matrix (Fin N) (Fin N) (Ql p) → S → Fin N → Fin N → Ql p := fun M l i j =>
    (M *ᵥ b l) i * b l j - (M *ᵥ b l) j * b l i
  have hF : Continuous F := by
    refine continuous_pi fun l => continuous_pi fun i => continuous_pi fun j => ?_
    have hv : Continuous fun M : Matrix (Fin N) (Fin N) (Ql p) => M *ᵥ b l :=
      continuous_id.matrix_mulVec continuous_const
    exact (((continuous_apply i).comp hv).mul continuous_const).sub
      (((continuous_apply j).comp hv).mul continuous_const)
  have hc : ContinuousOn (fun g => F (gen r g).val) (Gal k : Set G) := hF.comp_continuousOn hr.2
  have hG : IsClosed (Gal k : Set G) := InfiniteGalois.fixingSubgroup_isClosed k
  have e : (pointwiseLineStabilizer hr S : Set G) = (Gal k : Set G) ∩ (fun g => F (gen r g).val) ⁻¹' {0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_pointwiseLineStabilizer]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      funext l i j
      have := h l l.2
      rw [← hsp l, map_line _ (hb0 l), lin_apply, mem_line (hb0 l)] at this
      simp only [F, Pi.zero_apply]
      rw [this i j, sub_self]
    · intro h l hl
      have := fun i j => congrFun (congrFun (congrFun h ⟨l, hl⟩) i) j
      simp only [F, Pi.zero_apply, sub_eq_zero] at this
      have e2 := hsp ⟨l, hl⟩
      simp only at e2
      rw [← e2, map_line _ (hb0 _), lin_apply, mem_line (hb0 _)]
      exact this
  rw [e]
  exact hc.preimage_isClosed_of_isClosed hG isClosed_singleton
end EichlerShimuraIwahori.MonomialAnnihilation
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.MonomialAnnihilation
open MonomialRepresentationLines MonomialAnnihilation MonomialAnnihilation
variable {k : Fld} {N p : ℕ} [Fact p.Prime] {r : Rep N (Ol p)}
theorem subgroupOf_eq (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (hS : ∀ m : Gal k, ∀ l ∈ S, l.map (galoisRepLinearEquivHom hr m : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S) :
    (pointwiseLineStabilizer hr S).subgroupOf (Gal k) = (permHom (galoisRepLinearEquivHom hr) S hS).ker := by
  ext m
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem_pointwiseLineStabilizer]
  constructor
  · rintro ⟨-, h⟩
    exact Equiv.ext fun l => Subtype.ext (h l l.2)
  · intro h
    refine ⟨m.2, fun l hl => ?_⟩
    have := congrArg Subtype.val (Equiv.ext_iff.1 h ⟨l, hl⟩)
    exact this
theorem relIndex_le (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) (hc : S.card = N)
    (hS : ∀ m : Gal k, ∀ l ∈ S, l.map (galoisRepLinearEquivHom hr m : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S) :
    (pointwiseLineStabilizer hr S).relIndex (Gal k) ≤ N.factorial ∧ (pointwiseLineStabilizer hr S).relIndex (Gal k) ≠ 0 := by
  rw [Subgroup.relIndex, subgroupOf_eq hr S hS, Subgroup.index_ker]
  constructor
  · calc Nat.card (permHom (galoisRepLinearEquivHom hr) S hS).range ≤ Nat.card (Equiv.Perm S) := Subgroup.card_le_card_group _
      _ = N.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hc]
  · exact Nat.card_pos.ne'
end EichlerShimuraIwahori.MonomialAnnihilation

namespace EichlerShimuraIwahori.MonomialAnnihilation
open MonomialRepresentationLines MonomialAnnihilation MonomialAnnihilation
variable {k : Fld} {N p : ℕ} [Fact p.Prime] {r : Rep N (Ol p)}
def omegaF (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) : Fld :=
  IntermediateField.fixedField (pointwiseLineStabilizer hr S)
theorem gal_omegaF_eq_pointwiseLineStabilizer (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (h1 : ∀ l ∈ S, Module.finrank (Ql p) l = 1) : Gal (omegaF hr S) = pointwiseLineStabilizer hr S :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨pointwiseLineStabilizer hr S, isClosed_pointwiseLineStabilizer hr S h1⟩
theorem le_omegaF (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N))) : k ≤ omegaF hr S :=
  fun x hx => (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 (pointwiseLineStabilizer_le_gal hr S hg) x hx
theorem isOpen_pointwiseLineStabilizer (hk : FiniteDimensional ℚ k) (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (hc : S.card = N) (h1 : ∀ l ∈ S, Module.finrank (Ql p) l = 1)
    (hS : ∀ m : Gal k, ∀ l ∈ S, l.map (galoisRepLinearEquivHom hr m : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S) :
    IsOpen (pointwiseLineStabilizer hr S : Set G) := by
  have hG : IsOpen (Gal k : Set G) := IntermediateField.fixingSubgroup_isOpen k
  have hcl : IsClosed ((pointwiseLineStabilizer hr S).subgroupOf (Gal k) : Set (Gal k)) := by
    rw [Subgroup.coe_subgroupOf]
    exact (isClosed_pointwiseLineStabilizer hr S h1).preimage continuous_subtype_val
  have : ((pointwiseLineStabilizer hr S).subgroupOf (Gal k)).FiniteIndex := ⟨(relIndex_le hr S hc hS).2⟩
  have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  have e : Subtype.val '' ((pointwiseLineStabilizer hr S).subgroupOf (Gal k) : Set (Gal k)) = (pointwiseLineStabilizer hr S : Set G) := by
    ext g
    constructor
    · rintro ⟨g', hm, rfl⟩; exact hm
    · intro hg; exact ⟨⟨g, pointwiseLineStabilizer_le_gal hr S hg⟩, hg, rfl⟩
  rw [← e]
  exact hG.isOpenMap_subtype_val _ ho
theorem finiteDimensional_omegaF (hk : FiniteDimensional ℚ k) (hr : IsRep (Gal k) r) (S : Finset (Submodule (Ql p) (PadicColumnSpace p N)))
    (hc : S.card = N) (h1 : ∀ l ∈ S, Module.finrank (Ql p) l = 1)
    (hS : ∀ m : Gal k, ∀ l ∈ S, l.map (galoisRepLinearEquivHom hr m : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S) :
    FiniteDimensional ℚ (omegaF hr S) := by
  refine (InfiniteGalois.isOpen_iff_finite (omegaF hr S)).1 ?_
  have := gal_omegaF_eq_pointwiseLineStabilizer hr S h1
  rw [Gal] at this
  rw [this]
  exact isOpen_pointwiseLineStabilizer hk hr S hc h1 hS
end EichlerShimuraIwahori.MonomialAnnihilation
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.MonomialAnnihilation
open MonomialRepresentationLines MonomialAnnihilation MonomialAnnihilation MonomialAnnihilation
theorem gen_eq_one {N p : ℕ} [Fact p.Prime] {r : Rep N (Ol p)} {g : G} (h : r g = 1) : gen r g = 1 := by
  simp [gen, h]
theorem monoKill : MonomialNonvanishingStatements.MonoKill := by
  intro k B N p _ hk hN
  obtain ⟨M, hM, hH⟩ := WeilDeligneTheory.hermite k B N.factorial hk
  have := hM
  obtain ⟨M', hM', hle, hnorm⟩ := CharactersWithLocalConditions.exists_normal M
  have := hM'
  refine ⟨k ⊔ M', inferInstance, ⟨le_sup_left, fun g hg h hh => ?_⟩, ?_⟩
  · rw [Gal_sup] at hh ⊢
    exact Subgroup.mem_inf.2 ⟨(Gal k).mul_mem ((Gal k).mul_mem hg (Subgroup.mem_inf.1 hh).1) ((Gal k).inv_mem hg),
      hnorm g h (Subgroup.mem_inf.1 hh).2⟩
  intro r hr hun ⟨S, hc, h1, htop, hst, htr⟩
  have hS : ∀ m : Gal k, ∀ l ∈ S, l.map (galoisRepLinearEquivHom hr m : PadicColumnSpace p N →ₗ[Ql p] PadicColumnSpace p N) ∈ S :=
    fun m l hl => hst m m.2 l hl
  have hfd := finiteDimensional_omegaF hk hr S hc h1 hS
  have hΩ : omegaF hr S ≤ M := by
    refine hH _ hfd (le_omegaF hr S) ?_ ?_
    · rw [(relfinrank_eq (le_omegaF hr S)).1, gal_omegaF_eq_pointwiseLineStabilizer hr S h1]
      exact (relIndex_le hr S hc hS).1
    · intro P hP hoff g hg
      rw [gal_omegaF_eq_pointwiseLineStabilizer hr S h1, mem_pointwiseLineStabilizer]
      refine ⟨hg.2, fun l hl => ?_⟩
      rw [gen_eq_one (hun P hP hoff g hg), map_one]
      exact Submodule.map_id l
  have hL : Gal (k ⊔ M') ≤ pointwiseLineStabilizer hr S := by
    rw [← gal_omegaF_eq_pointwiseLineStabilizer hr S h1]
    exact (Gal_anti le_sup_right).trans ((Gal_anti hle).trans (Gal_anti hΩ))
  obtain ⟨g, hg, hmv⟩ := exists_galois_derangement_of_lines hr hN S hc hst htr
  refine ⟨g, hg, fun h hh => ?_⟩
  have hf := hL hh
  exact mono_trace hr S hc h1 htop hst hg hmv hf.1 hf.2
end EichlerShimuraIwahori.MonomialAnnihilation
end
end
end
section
set_option linter.unusedVariables false
noncomputable section
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.TraceCharacterNonvanishing
open MonomialRepresentationLines
variable {k : Fld} {N p : ℕ} [Fact p.Prime]
def galoisMatrixHom {R : Rep N (Ol p)} (hr : IsRep (Gal k) R) : Gal k →* Matrix (Fin N) (Fin N) (Ql p) where
  toFun g := (gen R g).val
  map_one' := by simp [gen_one hr]
  map_mul' a b := by simp [gen_mul hr a.2 b.2]
def galoisCharacterHom {c : G → (Ol p)ˣ} (hc : IsHom (Gal k) c) : Gal k →* Ql p where
  toFun g := ((c g : Ol p) : Ql p)
  map_one' := by
    have h := hc 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    have h1 : c 1 = 1 := by
      have := congrArg (· * (c 1)⁻¹) h; simpa using this.symm
    simp [h1]
  map_mul' a b := by simp [hc a a.2 b b.2]
theorem nonVan : MonomialNonvanishingStatements.NonVan := by
  intro k L N p _ R₁ c hk hL hgal hr hss hc hev g hg
  have hLk : Gal L ≤ Gal k := Gal_anti hgal.1
  let Δ : Subgroup (Gal k) := (Gal L).subgroupOf (Gal k)
  have : Δ.Normal := ⟨fun h hh g => by
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    exact hgal.2 g g.2 h hh⟩
  have hssΓ : ∀ W, SemisimpleRestriction.IsStableUnder (galoisMatrixHom hr) Set.univ W → ∃ W', SemisimpleRestriction.IsStableUnder (galoisMatrixHom hr) Set.univ W' ∧ IsCompl W W' := by
    intro W hW
    obtain ⟨W', hW', hc'⟩ := hss W (fun g hg v hv => hW ⟨g, hg⟩ (Set.mem_univ _) v hv)
    exact ⟨W', fun g _ v hv => hW' g g.2 v hv, hc'⟩
  have hssΔ := SemisimpleRestriction.semis_res Δ hssΓ
  obtain ⟨h, hh, hne⟩ := TraceIdealNonvanishing.nonvan_core Δ (galoisMatrixHom hr) (galoisCharacterHom hc)
    (fun a e => (c a).ne_zero (Subtype.ext e)) hssΔ
    (fun v hv => hev v fun h hh => hv ⟨h, hLk hh⟩ (by rw [Subgroup.mem_subgroupOf]; exact hh)) ⟨g, hg⟩
  exact ⟨h, hh, hne⟩
end EichlerShimuraIwahori.TraceCharacterNonvanishing
end
section
open scoped NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EichlerShimuraIwahori.TraceCharacterNonvanishing
theorem farC : MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer := by
  intro k _ l _ ι χ χ' a a' ν ν' h h' hne L hL
  by_contra hno
  push Not at hno
  obtain ⟨τ₀, hτ⟩ : ∃ τ, a τ ≠ a' τ := Function.ne_iff.1 hne
  obtain ⟨j, hj⟩ := PadicHodge.exists_ext (k := k) (ι.symm.toRingHom.comp τ₀)
  obtain ⟨P, hP⟩ := PadicHodge.exists_P j
  have hmax := hP.max
  have hl := LarsenPink.Ind.mem hP
  have e : ι.toRingHom.comp (j.comp (algebraMap k Qb)) = τ₀ := RingHom.ext fun x => by
    simp [hj x]
  obtain ⟨d, -, -⟩ := LocalCoefficients.rChar_at_l h P hmax hl
  obtain ⟨d', -, -⟩ := LocalCoefficients.rChar_at_l h' P hmax hl
  have hfd : FiniteDimensional ℚ (k ⊔ L : Fld) := inferInstance
  have hle : loc (k ⊔ L) P ≤ loc k P := inf_le_inf_left _ (Gal_anti le_sup_left)
  have iso : Iso (loc (k ⊔ L) P) (gen (WeilDeligneTheory.r1 ν)) (gen (WeilDeligneTheory.r1 ν')) := ⟨1, fun g hg => by
    have hg' : g ∈ Gal L ⊓ Gal k := by
      have := hg.2; rw [Gal_sup] at this; exact ⟨this.2, this.1⟩
    have := hno g hg'
    have e2 : WeilDeligneTheory.r1 ν g = WeilDeligneTheory.r1 ν' g := by simp only [WeilDeligneTheory.r1, TensorProductLifting.dg, this]
    simp [gen, e2]⟩
  have iso' : Iso (loc (k ⊔ L) P) (gen (WeilDeligneTheory.r1 ν')) (gen (WeilDeligneTheory.r1 ν')) := ⟨1, fun g _ => by simp⟩
  have r := PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hfd hle iso d
  have r' := PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hfd hle iso' d'
  have u := (r.2 j hP).2.uniq (r'.2 j hP).2
  simp only [e] at u
  exact hτ (Multiset.singleton_inj.1 u)
end EichlerShimuraIwahori.TraceCharacterNonvanishing
end
end
end
