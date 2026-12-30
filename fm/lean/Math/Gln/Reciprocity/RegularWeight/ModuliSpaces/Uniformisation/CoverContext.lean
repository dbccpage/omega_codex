import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.PELDatum
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
noncomputable section
namespace IwahoriModel
structure CoverUniformisationData (F : Type) [Field F] [NumberField F] [IsCMField F] : Type 1 where
  c : UnitaryPELSetting F
  i : IwahoriModel.SG.Lev c.D
  i' : IwahoriModel.SG.Lev c.D
  R : Type
  [cr : CommRing R]
  [dd : IsDedekindDomain R]
  [al : Algebra R ℂ]
  s₀ : 𝓞 c.k →+* R
  S : IwahoriModel.SG.Sh i s₀
  S' : IwahoriModel.SG.Sh i' s₀
  p : S'.X ⟶ S.X
  ω : UnitaryShimuraModels.Coc S.X
  o : IwahoriModel.SG.HodgeBundleLieFrames S ω
  XC : EtaleCohomologyTheory.SmallScheme₂
  gC : XC ⟶ Sp ℂ
  b' : XC ⟶ S'.X
  J : Type
  [fj : Fintype J]
  x : J → GUa F
  ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex Rank.r
  π : J → UnitaryCusps.InfiniteFrame F → (Sp ℂ ⟶ XC)
  unr : UnitaryLift.Unr F
  inj₀ : Function.Injective s₀
  injC : Function.Injective (algebraMap R ℂ)
  comp : (algebraMap R ℂ).comp s₀ = c.sC
  ok : i.Ok s₀
  ok' : i'.Ok s₀
  ten : 4 * Rank.r + 10 ≤ i.n
  level_lower_bound : 4 * Rank.r + 10 ≤ i'.n
  r0 : i.r = 0
  le : i'.K ≤ i.K
  hk : IwahoriModel.SG.HeckePointDescription S S' 1 p
  pb : IsPullback b' gC S'.f (specMapOfRingHom₂ (algebraMap R ℂ))
  reps : IsReps c i' x
  spec : ∀ j Z, UnitaryCusps.IsNeg Z → π j Z ≫ gC = 𝟙 _ ∧ IsUniformisedPoint c S' (algebraMap R ℂ) Z (x j) (π j Z ≫ b')
  eqi : ∀ j j' Z Z', UnitaryCusps.IsNeg Z → UnitaryCusps.IsNeg Z' → (π j Z = π j' Z' ↔
    j = j' ∧ ∃ γ ∈ arithmeticStabilizer c i' (x j), ∃ h, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h)
attribute [instance] CoverUniformisationData.cr CoverUniformisationData.dd CoverUniformisationData.al CoverUniformisationData.fj
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev CoverUniformisationData.pt (u : CoverUniformisationData F) (j : u.J) (Z : UnitaryCusps.InfiniteFrame F) : Sp ℂ ⟶ u.S.X := u.π j Z ≫ u.b' ≫ u.p
abbrev CoverUniformisationData.phi (u : CoverUniformisationData F) (a : u.ω.I) (j : u.J) (Z : UnitaryCusps.InfiniteFrame F) : ℂ := phiValue u.c u.ε u.o a (u.pt j Z) Z (u.x j)
def ValueIndependentOfDatum : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a : u.ω.I) (j : u.J)
  (Z : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z → ∃ φ, PhiAt u.c u.ε u.o a (u.pt j Z) Z (u.x j) φ
def PhiNe : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a : u.ω.I) (j : u.J)
  (Z : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z → ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a → u.phi a j Z ≠ 0
def PhiInv : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a : u.ω.I) (j : u.J)
  (Z : UnitaryCusps.InfiniteFrame F), UnitaryCusps.IsNeg Z → ∀ γ ∈ arithmeticStabilizer u.c u.i' (u.x j), u.phi a j (UnitaryCusps.actF γ.val Z) = u.phi a j Z
def PhiChg : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a a' : u.ω.I) (j : u.J)
  (Z : UnitaryCusps.InfiniteFrame F) (h : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ (u.ω.U a ⊓ u.ω.U a')), UnitaryCusps.IsNeg Z →
  u.phi a j Z = evalAt _ _ h (u.ω.c a a' : Γ(u.S.X, u.ω.U a ⊓ u.ω.U a')) * u.phi a' j Z
def PhiHol : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a : u.ω.I) (T : Type)
  [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T]
  (y : Sp T ⟶ u.XC) (σ₀ : T →ₐ[ℂ] ℂ), y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T) → ⊤ ≤ (y ≫ u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a →
  ∃ (ch : UnitaryShimuraModels.Chart T e σ₀) (j : u.J) (v : (Fin e → ℂ) → UnitaryCusps.InfiniteFrame F), DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
    DifferentiableOn ℂ (fun z => u.phi a j (v z)) (Metric.ball 0 ch.r) ∧
    ∀ z ∈ Metric.ball 0 ch.r, UnitaryCusps.IsNeg (v z) ∧ u.π j (v z) = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ y
def PhiHodgeBound : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (u : CoverUniformisationData F) (a : u.ω.I),
  ∃ (c₀ : Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)) (T : Finset Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)) (N : ℕ) (C : ℝ),
    c₀ ∈ nonZeroDivisors Γ(u.XC, (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a) ∧
    ∀ j Z (h : ⊤ ≤ u.π j Z ⁻¹ᵁ ((u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a)), UnitaryCusps.IsNeg Z →
      ‖u.phi a j Z‖ * ‖evalAt _ _ h c₀‖ ^ N ≤ C * (1 + ∑ s ∈ T, ‖evalAt _ _ h s‖) ^ N * UnitaryCusps.petF Z
theorem phiIn (wd : ValueIndependentOfDatum) (ne : PhiNe) (iv : PhiInv) (cg : PhiChg) (hl : PhiHol) (hb : PhiHodgeBound) : PhiIn := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' p ω o XC gC b' J _ x ε π hU hs hi hψ ok ok' hn hn' hr hle hk hP hx hsp heq
  let u : CoverUniformisationData F :=
    { c := c
      i := i
      i' := i'
      R := R
      s₀ := s₀
      S := S
      S' := S'
      p := p
      ω := ω
      o := o
      XC := XC
      gC := gC
      b' := b'
      J := J
      x := x
      ε := ε
      π := π
      unr := hU
      inj₀ := hs
      injC := hi
      comp := hψ
      ok := ok
      ok' := ok'
      ten := hn
      level_lower_bound := hn'
      r0 := hr
      le := hle
      hk := hk
      pb := hP
      reps := hx
      spec := hsp
      eqi := heq }
  refine ⟨u.phi, fun a j Z hZ => PhiValueChangeOfFrame.phiValue_spec (wd F u a j Z hZ), fun a j Z _ hn => PhiValueChangeOfFrame.phiValue_eq_zero_of_not_le hn,
    ne F u, ?_, iv F u, cg F u, hl F u, hb F u⟩
  intro a j Z h hZ hd
  have hh : ∀ w, IsUnit (h w).det := fun w =>
    isUnit_iff_ne_zero.2 fun e => hd (Finset.prod_eq_zero (Finset.mem_univ w) e)
  have e1 : UnitaryCusps.actF (1 : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val Z = Z := by
    funext w; simp [UnitaryCusps.actF]
  have hZ' : UnitaryCusps.IsNeg (UnitaryCusps.changeFrame₂ Z h) := by
    have := «un-hol».negAct hZ (GUq F).one_mem hh
    rwa [e1] at this
  have e2 : π j Z = π j (UnitaryCusps.changeFrame₂ Z h) :=
    (heq j j Z _ hZ hZ').2 ⟨rfl, 1, (arithmeticStabilizer c i' (x j)).one_mem, h, hd, by rw [e1]⟩
  show phiValue c ε o a (π j (UnitaryCusps.changeFrame₂ Z h) ≫ b' ≫ p) (UnitaryCusps.changeFrame₂ Z h) (x j) =
    UnitaryCusps.placeDetProduct h ^ 2 * phiValue c ε o a (π j Z ≫ b' ≫ p) Z (x j)
  rw [← e2]
  exact PhiValueChangeOfFrame.phiValue_change_frame hd (wd F u a j Z hZ)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicSimilitudeCharacter
def kLevel (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) : Subgroup (GUa F) := (i.K).map c.eG.toMonoidHom
theorem swap_iff {A : Type} [CommRing A] [StarRing A] (g : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) :
    g * UnitaryLift.EvenFormMatrix Rank.r A * gᴴ = UnitaryLift.EvenFormMatrix Rank.r A ↔ gᴴ * UnitaryLift.EvenFormMatrix Rank.r A * g = UnitaryLift.EvenFormMatrix Rank.r A := by
  have hS : UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A = 1 := UnitaryLift.evenFormMatrix_mul_self
  constructor
  · intro h
    have h1 : g * (UnitaryLift.EvenFormMatrix Rank.r A * gᴴ * UnitaryLift.EvenFormMatrix Rank.r A) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
    have h2 := mul_eq_one_comm.1 h1
    calc gᴴ * UnitaryLift.EvenFormMatrix Rank.r A * g = (UnitaryLift.EvenFormMatrix Rank.r A * UnitaryLift.EvenFormMatrix Rank.r A) * (gᴴ * UnitaryLift.EvenFormMatrix Rank.r A * g) := by rw [hS, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix Rank.r A * ((UnitaryLift.EvenFormMatrix Rank.r A * gᴴ * UnitaryLift.EvenFormMatrix Rank.r A) * g) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one]
  · intro h
    have h1 : (UnitaryLift.EvenFormMatrix Rank.r A * gᴴ * UnitaryLift.EvenFormMatrix Rank.r A) * g = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, h, hS]
    have h2 := mul_eq_one_comm.1 h1
    calc g * UnitaryLift.EvenFormMatrix Rank.r A * gᴴ = (g * (UnitaryLift.EvenFormMatrix Rank.r A * gᴴ * UnitaryLift.EvenFormMatrix Rank.r A)) * UnitaryLift.EvenFormMatrix Rank.r A := by
          simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = _ := by rw [h2, Matrix.one_mul]
def eMap : IwahoriModel.VH.UUq F →* GUq F :=
  (UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r F)).subtype.codRestrict (GUq F) fun g => ⟨1, one_pos, by
    have h : g.1.val * UnitaryLift.EvenFormMatrix Rank.r F * g.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r F := g.2
    have := (swap_iff _).1 h
    simpa using this⟩
def epsMap : IwahoriModel.VH.UUa F →* GUa F :=
  (UnitaryLift.UG (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).subtype.codRestrict (GUa F) fun g => ⟨1, by
    have h : g.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := g.2
    have := (swap_iff _).1 h
    simpa using this⟩
theorem eMap_inj : Function.Injective (eMap (F := F)) := fun a b h =>
  Subtype.ext (congrArg (fun x : GUq F => x.1) h)
theorem epsMap_inj : Function.Injective (epsMap (F := F)) := fun a b h =>
  Subtype.ext (congrArg (fun x : GUa F => x.1) h)
def qCoe (c : ℚ) : UnitarySimilitudeShimura.RationalFiniteAdeles F := ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F),
  Subring.le_topologicalClosure _ ⟨c, by simp⟩⟩
def qUnit (c : ℚ) (hc : c ≠ 0) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  val := qCoe c
  inv := qCoe c⁻¹
  val_inv := Subtype.ext (by
    have h : (c : F) * ((c⁻¹ : ℚ) : F) = 1 := by
      have : (c : F) ≠ 0 := by exact_mod_cast hc
      push_cast; exact mul_inv_cancel₀ this
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) = 1
    rw [← map_mul, h, map_one])
  inv_val := Subtype.ext (by
    have h : ((c⁻¹ : ℚ) : F) * (c : F) = 1 := by
      have : (c : F) ≠ 0 := by exact_mod_cast hc
      push_cast; exact inv_mul_cancel₀ this
    show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) = 1
    rw [← map_mul, h, map_one])
theorem rat_sim (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (c : ℚ) (h : γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val = (c : F) • UnitaryLift.EvenFormMatrix Rank.r F) :
    (rationalToAdelicGL₂ γ).valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (rationalToAdelicGL₂ γ).val =
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  have e : (rationalToAdelicGL₂ γ).val = γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := rfl
  have s : (UnitaryLift.EvenFormMatrix Rank.r F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
  rw [e, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext i j; simp
theorem rat_mem (γ : GUq F) : rationalToAdelicGL₂ γ.1 ∈ GUa F := by
  obtain ⟨c, h0, h⟩ := γ.2
  exact ⟨qUnit c h0.ne', rat_sim γ.1 c h⟩
def iotaMap : GUq F →* GUa F :=
  ((Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).comp (GUq F).subtype).codRestrict (GUa F) rat_mem
theorem nu_unique {ν ν' : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ} (h : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) =
    ((ν' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : ν = ν' := by
  have := congrFun (congrFun h (.inl ⟨0, Rank.pos⟩)) (.inr ⟨0, Rank.pos⟩)
  simp only [Matrix.smul_apply, UnitaryLift.EvenFormMatrix, fromBlocks_apply₁₂, one_apply_eq, smul_eq_mul, mul_one] at this
  exact Units.ext (Subtype.ext this)
def similitudeFactor (x : GUa F) : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ := x.2.choose
theorem similitudeFactor_spec (x : GUa F) :
    x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((similitudeFactor x : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  x.2.choose_spec
def adelicSimilitude : GUa F →* (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ where
  toFun x := similitudeFactor x
  map_one' := nu_unique ((similitudeFactor_spec 1).symm.trans (by simp))
  map_mul' a b := nu_unique ((similitudeFactor_spec (a * b)).symm.trans (by
    have ha := similitudeFactor_spec a
    have hb := similitudeFactor_spec b
    rw [Subgroup.coe_mul, Units.val_mul, conjTranspose_mul, show b.1.valᴴ * a.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (a.1.val * b.1.val) =
      b.1.valᴴ * (a.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * a.1.val) * b.1.val by simp only [Matrix.mul_assoc], ha, Matrix.mul_smul,
      Matrix.smul_mul, hb, smul_smul]
    simp))
theorem adelicSimilitude_spec (x : GUa F) :
    x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((adelicSimilitude x : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  similitudeFactor_spec x
theorem adelicSimilitude_eq (x : GUa F) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ)
    (h : x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : adelicSimilitude x = ν :=
  nu_unique ((adelicSimilitude_spec x).symm.trans h)
theorem adelicSimilitude_eps (u : IwahoriModel.VH.UUa F) : adelicSimilitude (epsMap u) = 1 := adelicSimilitude_eq _ _ (by
  have h : u.1.val * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.valᴴ = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := u.2
  have := (swap_iff _).1 h
  show u.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u.1.val = _
  simpa using this)
theorem range_eq : (epsMap (F := F)).range = (adelicSimilitude (F := F)).ker := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩; exact adelicSimilitude_eps u
  · intro h
    have h1 : x.1.valᴴ * UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x.1.val = UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      rw [adelicSimilitude_spec, MonoidHom.mem_ker.1 h]; simp
    exact ⟨⟨x.1, (swap_iff _).2 h1⟩, rfl⟩
theorem range_normal : (epsMap (F := F)).range.Normal := by
  rw [range_eq]; exact MonoidHom.normal_ker _
theorem sq_eq (γ : IwahoriModel.VH.UUq F) : iotaMap (eMap γ) = epsMap (IwahoriModel.VH.rationalToAdelicUnitary₂ F γ) := rfl
end AdelicSimilitudeCharacter
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace RationalLevelSimilitude
open AdelicSimilitudeCharacter
section dat
variable {k : Type} [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k)
theorem no_prime (δ : D.G) (hΛ : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) (p q : ℕ) (hc : Nat.Coprime p q)
    (h : ∀ y y', q • D.ψ (δ • y) (δ • y') = p • D.ψ y y') (l : ℕ) (hl : l.Prime) (hq : l ∣ q) : False := by
  have hl0 : (l : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
  let j₀ : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  let y : D.V := (l : ℚ)⁻¹ • D.e j₀
  have hy : l • y = D.e j₀ := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  have hny : y ∉ D.Λ := by
    intro hm
    have := D.e_ind l (Pi.single j₀ 1) y hm (by simpa [Pi.single_apply] using hy.symm) j₀
    simp only [Pi.single_eq_same] at this
    exact hl.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  apply hny
  refine (D.perf y).2 fun y' hy' => ?_
  obtain ⟨q', rfl⟩ := hq
  have h1 : l • D.ψ y y' = 0 := by
    rw [← AddMonoidHom.smul_apply, ← map_nsmul, hy]
    exact (D.perf _).1 (D.e_mem j₀) y' hy'
  have h2 : p • D.ψ y y' = 0 := by
    have e2 : l • δ • y = δ • D.e j₀ := by
      rw [← hy]; exact (map_nsmul (DistribSMul.toAddMonoidHom D.V δ) l y).symm
    have e3 : l • D.ψ (δ • y) (δ • y') = 0 := by
      rw [← AddMonoidHom.smul_apply, ← map_nsmul, e2]
      exact (D.perf _).1 ((hΛ _).2 (D.e_mem j₀)) _ ((hΛ _).2 hy')
    rw [← h y y', mul_comm, mul_smul, e3, smul_zero]
  have h4 : Nat.gcd l p = 1 := Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hc.symm
  have h3 : addOrderOf (D.ψ y y') ∣ 1 := h4 ▸
    Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.2 h1) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h2)
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.1 h3
theorem ratio_one (δ : D.G) (hΛ : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) (r : ℚ) (hr : 0 < r)
    (h : ∀ y y', r.den • D.ψ (δ • y) (δ • y') = r.num.natAbs • D.ψ y y') : r = 1 := by
  have hc : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h1 : r.den = 1 := by
    by_contra hne
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
    exact no_prime D δ hΛ _ _ hc h l hl hd
  have h2 : r.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd hne
    refine no_prime D δ⁻¹ (fun y => ?_) _ _ hc.symm (fun y y' => ?_) l hl hd
    · rw [← hΛ (δ⁻¹ • y), smul_inv_smul]
    · have := h (δ⁻¹ • y) (δ⁻¹ • y')
      rw [smul_inv_smul, smul_inv_smul] at this
      exact this.symm
  have h3 : r.num = 1 := by
    have := Rat.num_pos.2 hr
    omega
  rw [← Rat.num_div_den r, h1, h3]; simp
end dat
theorem psi_sim (c : UnitaryPELSetting F) (δ : c.D.G) (y y' : c.D.V) : c.D.ψ (δ • y) (δ • y') =
    c.χ (((adelicSimilitude (c.eG δ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ *
      (star (c.eV y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ c.eV y')))) := by
  rw [c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    adelicSimilitude_spec, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm]
theorem level_rat (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (x : GUa F) (hx : x ∈ kLevel c i) (r : ℚ) (hr : 0 < r)
    (h : adelicSimilitude x = qUnit r hr.ne') : r = 1 := by
  obtain ⟨δ, hδ, rfl⟩ := hx
  refine ratio_one c.D δ hδ.1 r hr fun y y' => ?_
  have hν : ((adelicSimilitude (c.eG δ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (r : F) := by
    have h' : adelicSimilitude (c.eG δ) = qUnit r hr.ne' := h
    rw [h']; rfl
  rw [psi_sim, hν, c.ψ_eq y y', ← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
  congr 2
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, r.num.natAbs = N ∧ (N : ℤ) = r.num :=
    ⟨_, rfl, Int.natAbs_of_nonneg (Rat.num_pos.2 hr).le⟩
  have e : (r.den : ℚ) * r = (N : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num, ← hN', Int.cast_natCast]
  rw [hN]
  calc (r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (r : F) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((r.den : F) * (r : F)) := by
        rw [map_mul, map_natCast]
    _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) := by
        congr 1; exact_mod_cast e
    _ = _ := map_natCast _ _
theorem rat_level (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (γ : GUq F) (k : GUa F) (hk : k ∈ kLevel c i)
    (h : iotaMap γ * k ∈ (epsMap (F := F)).range) : γ ∈ (eMap (F := F)).range := by
  obtain ⟨r, h0, hr⟩ := γ.2
  have e1 : adelicSimilitude (iotaMap γ) = qUnit r h0.ne' := adelicSimilitude_eq _ _ (AdelicSimilitudeCharacter.rat_sim γ.1 r hr)
  have e2 : adelicSimilitude (iotaMap γ * k) = 1 := by rw [range_eq] at h; exact h
  have e3 : adelicSimilitude k = qUnit r⁻¹ (inv_pos.2 h0).ne' := by
    rw [map_mul, e1] at e2
    exact (eq_inv_of_mul_eq_one_right e2).trans (Units.ext rfl)
  have e4 := level_rat c i k hk r⁻¹ (inv_pos.2 h0) e3
  have e5 : r = 1 := by simpa using e4
  subst e5
  exact ⟨⟨γ.1, (swap_iff _).2 (by simpa using hr)⟩, Subtype.ext rfl⟩
end RationalLevelSimilitude
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory
open _root_.IwahoriModel
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
def rationalPointsSubgroup : Subgroup (GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :=
  (GUq F).map (Matrix.GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
def levelToAdelicMatrix : i.K →* GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := (GUa F).subtype.comp (c.eG.toMonoidHom.comp i.K.subtype)
theorem eKh_apply (k : i.K) : levelToAdelicMatrix c i k = (c.eG k.1).1 := rfl
theorem eKh_mem (k : i.K) : ∃ k' ∈ Kof c i, k'.1 = levelToAdelicMatrix c i k := ⟨c.eG k.1, ⟨k.1, k.2, rfl⟩, rfl⟩
def levelConjugation₃ (x : GUa F) : i.K →* GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := (MulAut.conj x.1).toMonoidHom.comp (levelToAdelicMatrix c i)
theorem levelConjugation_apply (x : GUa F) (k : i.K) : levelConjugation₃ c i x k = x.1 * levelToAdelicMatrix c i k * x.1⁻¹ := rfl
variable {c i} {J : Type} (xj : J → GUa F) {Δ : Type} [Group Δ] (π : i.K →* Δ)
def LevelRationalStabilizer (j : J) : Subgroup i.K := (rationalPointsSubgroup (F := F)).comap (levelConjugation₃ c i (xj j))
def DeckRationalStabilizer (j : J) : Subgroup Δ := (LevelRationalStabilizer xj j).map π
abbrev ComponentIndex : Type := Σ j : J, Quotient (QuotientGroup.rightRel (DeckRationalStabilizer xj π j))
instance [Finite J] [Finite Δ] : Finite (ComponentIndex xj π) := inferInstance
variable {π}
def kapRep (hπ : Function.Surjective π) (m : ComponentIndex xj π) : i.K :=
  if m.2 = Quotient.mk _ 1 then 1 else Function.surjInv hπ m.2.out
theorem kap_spec (hπ : Function.Surjective π) (m : ComponentIndex xj π) : Quotient.mk _ (π (kapRep xj hπ m)) = m.2 := by
  unfold kapRep
  split_ifs with h
  · rw [map_one, h]
  · rw [Function.surjInv_eq hπ]; exact Quotient.out_eq _
theorem kap_one (hπ : Function.Surjective π) (j : J) : kapRep xj hπ ⟨j, Quotient.mk _ 1⟩ = 1 := by
  simp [kapRep]
def xRep (hπ : Function.Surjective π) (m : ComponentIndex xj π) : GUa F := xj m.1 * c.eG (kapRep xj hπ m).1
theorem xRep_val (hπ : Function.Surjective π) (m : ComponentIndex xj π) : (xRep xj hπ m).1 = (xj m.1).1 * levelToAdelicMatrix c i (kapRep xj hπ m) := rfl
theorem xRep_mk_one (hπ : Function.Surjective π) (j : J) : xRep xj hπ ⟨j, Quotient.mk _ 1⟩ = xj j := by
  simp [xRep, kap_one]
theorem mem_levelRationalStabilizer {j : J} {k : i.K} : k ∈ LevelRationalStabilizer xj j ↔ ∃ γ ∈ GUq F, rationalToAdelicGL₂ γ = (xj j).1 * levelToAdelicMatrix c i k * (xj j).1⁻¹ := by
  simp only [LevelRationalStabilizer, Subgroup.mem_comap, rationalPointsSubgroup, Subgroup.mem_map, levelConjugation_apply]
theorem quotEq {j : J} {d d' : Δ} : (Quotient.mk (QuotientGroup.rightRel (DeckRationalStabilizer xj π j)) d = Quotient.mk _ d') ↔
    d' * d⁻¹ ∈ DeckRationalStabilizer xj π j := by
  rw [Quotient.eq]; exact QuotientGroup.rightRel_apply
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups

namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i i' : IwahoriModel.SG.Lev c.D}
  {J : Type} {xj : J → GUa F} {Δ : Type} [Group Δ] {π : i.K →* Δ}
theorem exists_level_iff_levelToAdelicMatrix {g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} : (∃ k ∈ Kof c i, k.1 = g) ↔ ∃ k : i.K, levelToAdelicMatrix c i k = g := by
  constructor
  · rintro ⟨k, ⟨k0, hk0, rfl⟩, rfl⟩; exact ⟨⟨k0, hk0⟩, rfl⟩
  · rintro ⟨k, rfl⟩; exact eKh_mem c i k
theorem reps (hR : IsReps c i xj) (hπ : Function.Surjective π) (hker : ∀ x, π x = 1 ↔ x.1 ∈ i'.K)
    (hKK : i'.K ≤ i.K) : IsReps c i' (xRep xj hπ) := by
  constructor
  · intro g
    obtain ⟨j, γ, hγ, k, hk, hg⟩ := hR.1 g
    obtain ⟨k0, hk0⟩ := exists_level_iff_levelToAdelicMatrix.1 ⟨k, hk, rfl⟩
    rw [← hk0] at hg
    set m : ComponentIndex xj π := ⟨j, Quotient.mk _ (π k0)⟩
    have hm := kap_spec xj hπ m
    set κ := kapRep xj hπ m
    obtain ⟨h1, hh1, he⟩ := (quotEq xj).1 hm
    obtain ⟨γ1, hγ1, e1⟩ := (mem_levelRationalStabilizer xj).1 hh1
    set t := κ⁻¹ * h1⁻¹ * k0
    have ht : π t = 1 := by simp [t, he]
    refine ⟨m, γ * γ1, (GUq F).mul_mem hγ hγ1, c.eG t.1, ⟨t.1, (hker t).1 ht, rfl⟩, ?_⟩
    have hk0 : k0 = h1 * κ * t := by simp only [t]; group
    rw [hg, xRep_val, show (c.eG t.1).1 = levelToAdelicMatrix c i t from rfl, show rationalToAdelicGL₂ (γ * γ1) = rationalToAdelicGL₂ γ * rationalToAdelicGL₂ γ1 from map_mul _ _ _,
      e1, hk0, map_mul, map_mul]
    simp only [m]; group
    rfl
  · intro m1 m2 γ hγ k hk he
    obtain ⟨k1, hk1, hk1e⟩ := hk
    set k0 : i.K := ⟨k1, hKK hk1⟩
    have hk0' : k0.1 ∈ i'.K := hk1
    have hk0 : levelToAdelicMatrix c i k0 = k.1 := by rw [← hk1e]; rfl
    rw [xRep_val, xRep_val, ← hk0] at he
    set κ1 := kapRep xj hπ m1
    set κ2 := kapRep xj hπ m2
    have hj : m1.1 = m2.1 := by
      obtain ⟨kk, hkk, hkke⟩ := eKh_mem c i (κ2 * k0 * κ1⁻¹)
      refine hR.2 m1.1 m2.1 γ hγ kk hkk ?_
      rw [hkke, map_mul, map_mul, map_inv, ← mul_assoc, eq_mul_inv_iff_mul_eq, he]
      simp only [mul_assoc]
    obtain ⟨j1, q1⟩ := m1
    obtain ⟨j2, q2⟩ := m2
    dsimp only at hj
    subst hj
    have h2 := kap_spec xj hπ ⟨j1, q1⟩
    have h3 := kap_spec xj hπ ⟨j1, q2⟩
    have hmem : κ1 * k0⁻¹ * κ2⁻¹ ∈ LevelRationalStabilizer xj j1 := by
      refine (mem_levelRationalStabilizer xj).2 ⟨γ, hγ, ?_⟩
      rw [map_mul, map_mul, map_inv, map_inv]
      have : rationalToAdelicGL₂ γ = (xj j1).1 * levelToAdelicMatrix c i κ1 * (levelToAdelicMatrix c i κ2 * levelToAdelicMatrix c i k0)⁻¹ * (xj j1).1⁻¹ := by
        rw [he]; group
      rw [this]; group
    have hpk : π k0 = 1 := (hker k0).2 hk0'
    have : π κ1 * (π κ2)⁻¹ ∈ DeckRationalStabilizer xj π j1 := ⟨_, hmem, by simp [hpk]⟩
    have e := (quotEq xj).2 this
    simp only at h2 h3
    rw [h2, h3] at e
    rw [e]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry
open _root_.IwahoriModel
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
open _root_.UnitaryCusps
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {i i' : IwahoriModel.SG.Lev c.D}
  {R : Type} [CommRing R] [Algebra R ℂ] {s₀ : 𝓞 c.k →+* R}
theorem decomp {J : Type} (xj : J → GUa F) {Δ : Type} [Group Δ] {π : i.K →* Δ} (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 1 ↔ x.1 ∈ i'.K) (j : J) (k0 : i.K) : ∃ m : ComponentIndex xj π, m.1 = j ∧ ∃ h1 ∈ LevelRationalStabilizer xj j,
    ∃ t : i.K, t.1 ∈ i'.K ∧ k0 = h1 * kapRep xj hπ m * t := by
  set m : ComponentIndex xj π := ⟨j, Quotient.mk _ (π k0)⟩
  obtain ⟨h1, hh1, he⟩ := (quotEq xj).1 (kap_spec xj hπ m)
  refine ⟨m, rfl, h1, hh1, (kapRep xj hπ m)⁻¹ * h1⁻¹ * k0, (hker _).1 ?_, by group⟩
  simp [he]
theorem uni_mem {a : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} (ha : UnitaryCusps.IsUni a) : a ∈ GUq F :=
  ⟨1, one_pos, by rw [Rat.cast_one, one_smul]; exact ha⟩
theorem isUnit_discriminant_complex (hsC : (algebraMap R ℂ).comp s₀ = c.sC) (hok : i.Ok s₀) : IsUnit (c.sC c.D.dis) := by
  rw [← hsC]; exact hok.2.2.map (algebraMap R ℂ)
theorem same_pt (ui : UnIff) (lc : IwahoriModel.SG.LevelStructureCalculus) (hsC : (algebraMap R ℂ).comp s₀ = c.sC) (hok : i.Ok s₀)
    {S : IwahoriModel.SG.Sh i s₀} {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {y y' : Sp ℂ ⟶ S.X} (hZ : UnitaryCusps.IsNeg Z)
    (hZ' : UnitaryCusps.IsNeg Z') (hy : IsUniformisedPoint c S (algebraMap R ℂ) Z x y) (hy' : IsUniformisedPoint c S (algebraMap R ℂ) Z' x' y')
    (γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F) (hγ : γ ∈ GUq F) (h : UnitaryCusps.PlacewiseMatrix F) (hh : UnitaryCusps.placeDetProduct h ≠ 0)
    (hZZ : Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) (k : i.K) (hx : x'.1 = rationalToAdelicGL₂ γ * x.1 * levelToAdelicMatrix c i k) : y = y' := by
  obtain ⟨-, p, o, hl, hu, hc⟩ := hy
  obtain ⟨-, p', o', hl', hu', hc'⟩ := hy'
  have hr : IwahoriModel.SG.Rel k.1 p p' := (ui F c p p' Z Z' x x' k.1 hZ hZ' hu hu').2 ⟨γ, hγ, ⟨h, hh, hZZ⟩, hx⟩
  have hi : o.Iso o' := ((lc c.k c.D ℂ c.sC i (isUnit_discriminant_complex hsC hok)).2.2 p p' o o' hl hl').2 ⟨k.1, k.2, hr⟩
  have e : y ≫ S.c = y' ≫ S.c := by rw [hc, hc', (S.pt_iff _ o o').2 hi]
  have := S.cl
  exact (cancel_mono S.c).1 e
theorem img_pt (ui : UnIff) (us : UniformisationSurjective) (en : IwahoriModel.SG.Entry) (hsC : (algebraMap R ℂ).comp s₀ = c.sC)
    (hψ : Function.Injective (algebraMap R ℂ))
    {S : IwahoriModel.SG.Sh i s₀} {S' : IwahoriModel.SG.Sh i' s₀} {f : S'.X ⟶ S.X} {δ : c.D.G} (hf : IwahoriModel.SG.HeckePointDescription S S' δ f)
    {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} {y : Sp ℂ ⟶ S'.X} (hZ : UnitaryCusps.IsNeg Z) (hy : IsUniformisedPoint c S' (algebraMap R ℂ) Z x y) :
    IsUniformisedPoint c S (algebraMap R ℂ) Z (x * c.eG δ) (y ≫ f) := by
  obtain ⟨hy0, p, o, hl, hu, hc⟩ := hy
  obtain ⟨p', hu'⟩ := us F c Z (x * c.eG δ) hZ
  obtain ⟨o', hl'⟩ := en _ c.D ℂ c.sC i p'
  have H := hf.2 ℂ (algebraMap R ℂ)
  rw [hsC] at H
  have e := H p p' o o' y hψ (RelOfUniformization.rel_of_translate ui c δ hZ hu hu') hl hl' hc
  refine ⟨?_, p', o', hl', hu', by rw [Category.assoc]; exact e⟩
  rw [Category.assoc, hf.1, hy0]
end IwahoriModel.UnitaryUniformisation.UniformizationStabilizerGroups
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
def CMe {k : Type} [Field k] [NumberField k] (D : Dat k) (j : D.I) (m : ℕ) {T : Type} [CommRing T] (s : 𝓞 k →+* T)
    (X : AbS T D.g) : Prop :=
  ∃ (β : End X) (d : X.Lie), β * β - ((m : ℤ) * D.t₀) • β + ((m : ℤ) ^ 2 * D.m₀) • (1 : End X) = 0 ∧
    Lie.IsDifferentialOf d d (End.h β) (((m : T) * s (D.τ j (D.a : D.O))) • LinearMap.id)
def ComponentsContainCMPoint {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀)
    {K : Type} [Field K] (s : R →+* K) : Prop :=
  ∀ (Z : SmallScheme₄) (h : Z ⟶ Sp K) (a : Z ⟶ S.X), IsPullback a h S.f (spm s) → ∀ U : Set Z, IsClopen U → U.Nonempty →
    ∃ (z : Sp K ⟶ Z) (o : NaiveModuliObject i K) (j : D.I) (m : ℕ), z ≫ h = 𝟙 _ ∧ z (closedPoint K) ∈ U ∧ z ≫ a ≫ S.c = S.pt s o ∧
      0 < m ∧ CMe D j m (s.comp s₀) o.X
def CMPointsOfDenseHeckeOrbit : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R] [IsDedekindDomain R]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (s : R →+* ℂ) (p : InfiniteLevelPoint D (s.comp s₀)) (j : D.I) (m : ℕ), Function.Injective s →
  Function.Injective s₀ → i.Ok s₀ → 0 < m → CMe D j m (s.comp s₀) p.X →
  (∀ (S' : Sh i (s.comp s₀)) (U : Set S'.X), IsClopen U → U.Nonempty →
    ∃ (δ : D.G) (p' : InfiniteLevelPoint D (s.comp s₀)) (o : NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S'.X), Rel δ p p' ∧ IsImageAtLevel i p' o ∧
      y ≫ S'.f = 𝟙 _ ∧ y ≫ S'.c = S'.pt (RingHom.id ℂ) o ∧ y (closedPoint ℂ) ∈ U) → ComponentsContainCMPoint S s
def CMDown : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R] [IsNoetherianRing R]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (K K' : Type) [Field K] [IsAlgClosed K] [Field K'] (ψ : R →+* K) (σ : K →+* K'),
  ComponentsContainCMPoint S (σ.comp ψ) → ComponentsContainCMPoint S ψ
def CMSpread : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [Algebra.FiniteType ℤ R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (K : Type) [Field K] (ψ : R →+* K) (x : Sp K ⟶ S.X) (o : NaiveModuliObject i K)
  (j : D.I) (m : ℕ), x ≫ S.c = S.pt ψ o → CMe D j m (ψ.comp s₀) o.X →
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra.FiniteType ℤ B) (χ : B →+* K) (s : R →+* B) (y : Sp B ⟶ S.X),
    χ.comp s = ψ ∧ spm χ ≫ y = x ∧ y ≫ S.f = spm s ∧
    ∀ (κ : Type) [Field κ] (ρ : B →+* κ) (v : NaiveModuliObject i κ), spm ρ ≫ y ≫ S.c = S.pt (ρ.comp s) v →
      CMe D j m ((ρ.comp s).comp s₀) v.X
def CMPointOrdinaryAtSplitPrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (L : SplitPlaceIdempotents c.D.O c.D.I) (κ : Type) [Field κ]
  [IsAlgClosed κ] (s : 𝓞 c.k →+* κ) (X : AbelianSchemeWithAction c.D.O κ c.D.g) (j : c.D.I) (m : ℕ), OvL L s → IsUnit (s c.D.dis) →
  KottwitzCondition c.D s X.X X.i → 0 < m → ¬ L.l ∣ m → ¬ (L.l : ℤ) ∣ c.D.t₀ ^ 2 - 4 * c.D.m₀ → CMe c.D j m s X.X →
  Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ c.D.g
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.OrdinaryCMPointLift
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG

theorem differential_sub_intSmul {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie) (β : End X) (μ : R) (z : ℤ)
    (h : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) :
    Lie.IsDifferentialOf d d (End.h (β - z • (1 : End X))) ((μ - z) • LinearMap.id) := by
  have hD := _root_.UnitaryShimuraModels.lieD_holds
  have e := _root_.UnitaryShimuraModels.Adm.eq_Dv_of_isD d hD β _ h
  have := _root_.UnitaryShimuraModels.Adm.isD_Dv d hD (β - z • (1 : End X))
  rw [map_sub, map_zsmul, map_one, ← e] at this
  convert this using 1
  ext v
  simp [sub_smul, Int.cast_smul_eq_zsmul]

theorem ord_core {k : Type} [Field k] [NumberField k] (D : Dat k) (L : SplitPlaceIdempotents D.O D.I) {κ : Type} [Field κ]
    [IsAlgClosed κ] (s : 𝓞 k →+* κ) (X : AbelianSchemeWithAction D.O κ D.g) (j : D.I) (m : ℕ) (oc : OrdinaryCMPoints₂) (hL : OvL L s)
    (hneg : D.t₀ ^ 2 < 4 * D.m₀) (hRk : L.HasHeightAndDimension X) (hc : Fintype.card D.I * Rank.r = D.g) (hm : 0 < m)
    (hlm : ¬ L.l ∣ m) (hdisc : ¬ (L.l : ℤ) ∣ D.t₀ ^ 2 - 4 * D.m₀) (h : CMe D j m s X.X) :
    ∀ w, L.IsOrdinaryAtPlace₂ w X := by
  obtain ⟨β, d, hβ, hd⟩ := h
  have mz : ∀ {x : κ}, x ∈ maximalIdeal κ → x = 0 := fun hx => by
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at hx
  have l0 : (L.l : κ) = 0 := mz hL.1
  have : CharP κ L.l := (CharP.charP_iff_prime_eq_zero L.prime).2 l0
  obtain ⟨n₀, b', hb⟩ := L.split j (D.a : D.O)
  let ρ : D.O →+* κ := s.comp (D.τ j)
  have h1 : ρ (L.e j) = 1 := by
    have := mz (hL.2.2 j j)
    rw [if_pos rfl, sub_eq_zero] at this
    exact this
  have hn : ρ (D.a : D.O) = n₀ := by
    have := congrArg ρ hb
    simpa [h1, l0] using this
  have htr := congrArg ρ D.a_tr
  have hnm := congrArg ρ D.a_mul_star
  rw [map_add, hn, map_intCast] at htr
  rw [map_mul, hn, map_intCast] at hnm
  have hst : ρ (star (D.a : D.O)) = D.t₀ - n₀ := by rw [← htr]; ring
  rw [hst] at hnm
  have hq : (L.l : ℤ) ∣ n₀ ^ 2 - D.t₀ * n₀ + D.m₀ := by
    rw [← CharP.intCast_eq_zero_iff κ L.l]
    push_cast
    rw [← hnm]; ring
  have hpr : Prime (L.l : ℤ) := Nat.prime_iff_prime_int.1 L.prime
  have hA : ¬ (L.l : ℤ) ∣ (m : ℤ) * (2 * n₀ - D.t₀) := fun hd' => by
    rcases hpr.dvd_or_dvd hd' with h' | h'
    · exact hlm (Int.natCast_dvd_natCast.1 h')
    · refine hdisc ?_
      have e : D.t₀ ^ 2 - 4 * D.m₀ = (2 * n₀ - D.t₀) * (2 * n₀ - D.t₀) - 4 * (n₀ ^ 2 - D.t₀ * n₀ + D.m₀) := by ring
      rw [e]
      exact dvd_sub (h'.mul_left _) (hq.mul_left _)
  have hlie := differential_sub_intSmul d β _ ((m : ℤ) * (D.t₀ - n₀)) hd
  have hμ : (m : κ) * s (D.τ j (D.a : D.O)) - (((m : ℤ) * (D.t₀ - n₀) : ℤ) : κ) =
      (((m : ℤ) * (2 * n₀ - D.t₀) : ℤ) : κ) := by
    have : s (D.τ j (D.a : D.O)) = n₀ := hn
    rw [this]; push_cast; ring
  rw [hμ] at hlie
  refine (oc D.O D.I L D.g κ l0 X hRk hc).2.2 (β - ((m : ℤ) * (D.t₀ - n₀)) • (1 : End X.X))
    ((m : ℤ) * (2 * n₀ - D.t₀)) ((m : ℤ) ^ 2 * (n₀ ^ 2 - D.t₀ * n₀ + D.m₀)) d _ ?_ ?_ (hq.mul_left _) ?_ hlie
  · rw [← hβ]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub]
    module
  · have : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
    nlinarith [mul_pos this (sub_pos.2 hneg)]
  · rwa [Ne, CharP.intCast_eq_zero_iff κ L.l]

theorem disc_neg {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) :
    c.D.t₀ ^ 2 < 4 * c.D.m₀ := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom⟩
  let ψ : c.D.O →+* ℂ := φ.comp ((algebraMap (𝓞 F) F).comp c.eO.toRingHom)
  have hs : ψ (star (c.D.a : c.D.O)) = (starRingEnd ℂ) (ψ (c.D.a : c.D.O)) := by
    change φ ((c.eO (star (c.D.a : c.D.O)) : 𝓞 F) : F) = _
    rw [c.orderEquiv_star]; exact IsCMField.complexEmbedding_complexConj F φ _
  have htr := congrArg ψ c.D.a_tr
  have hnm := congrArg ψ c.D.a_mul_star
  rw [map_add, hs, map_intCast, Complex.add_conj] at htr
  rw [map_mul, hs, map_intCast, Complex.mul_conj, Complex.normSq_apply] at hnm
  have h1 : (2 * (ψ (c.D.a : c.D.O)).re : ℝ) = c.D.t₀ := by exact_mod_cast htr
  have h2 : (ψ (c.D.a : c.D.O)).re * (ψ (c.D.a : c.D.O)).re + (ψ (c.D.a : c.D.O)).im * (ψ (c.D.a : c.D.O)).im
      = c.D.m₀ := by exact_mod_cast hnm
  have h3 : (c.D.t₀ : ℝ) ^ 2 ≤ 4 * c.D.m₀ := by
    rw [← h1, ← h2]; nlinarith [mul_self_nonneg (ψ (c.D.a : c.D.O)).im]
  have h4 : c.D.t₀ ^ 2 ≤ 4 * c.D.m₀ := by exact_mod_cast h3
  refine lt_of_le_of_ne h4 fun h5 => ?_
  obtain ⟨b, hb⟩ := c.D.odd
  rw [hb] at h5
  have h6 : (2 * b + 1) ^ 2 = 4 * (b * b + b) + 1 := by ring
  omega

end IwahoriModel.IsogenyCorrespondence.OrdinaryCMPointLift
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (HasImagQuadraticSplitAtTwo SplitsCompletelyIn)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def principalLevelOfType {k : Type} [Field k] [NumberField k] (D : IwahoriModel.SG.Dat k) (n t : ℕ) (hn : 3 ≤ n) (ht : 4 ≤ t) : IwahoriModel.SG.Lev D := ⟨n, t, 0, 1, Fin.elim0, hn, ht, one_pos, fun s => s.elim0⟩
def UniEnd : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  ∃ (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F),
    (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) ∧ (∀ x : IwahoriModel.VH.UUa F, (e𝒢 (g.ε x)).1 = x.1) ∧
    ∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType c.D n t (by omega) ht) ∧
    ∀ S : IwahoriModel.SG.Sh (principalLevelOfType c.D n t (by omega) ht) c.sC, ∃ (V : UniformisedComplexVariety g n) (e : V.X ≅ S.X) (eD : V.D ≃ₜ HermitianDomain F),
      e.hom ≫ S.f = V.j ≫ V.f ∧ (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ (x : g.𝒢), PtOf c (principalLevelOfType c.D n t (by omega) ht) S (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)
def LocEnd : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F), UnitaryLift.Unr F →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (s : 𝓞 c.k →+* R), (ℓ : R) ∈ IsLocalRing.maximalIdeal R →
  ∃ (L : SplitPlaceIdempotents c.D.O c.D.I) (u : c.D.I → AdelicSymplecticBasics.Pl F), L.l = ℓ ∧ IwahoriModel.SG.OvL L s ∧
    (∀ j, (ℓ : 𝓞 F) ∈ (u j).asIdeal ∧ (c.eO (L.e j) : 𝓞 F) - 1 ∈ (u j).asIdeal ∧
      ∀ j', j' ≠ j → (c.eO (L.e j') : 𝓞 F) ∈ (u j).asIdeal) ∧
    (∀ j, UnitaryLift.cP (u j) = u (L.c j)) ∧ Function.Injective u ∧
    ∀ j, ∃ W : IwahoriModel.SG.PELLocalDataAtPlace c.D L j (u j),
      (∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F (u j)) →* IwahoriModel.VH.UUa F), IwahoriModel.VH.IsLocalUnitaryEmbedding (u j) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1) ∧
      ∀ (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (ht : 4 ≤ t), ¬ ℓ ∣ n → ∀ δ ∈ UnitarySimilitudeShimura.KOs (u j) (2 * Rank.r),
        W.inc δ ∈ (principalLevelOfType c.D n t (by omega) ht).K
def CMPointExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D),
  UnitaryLift.Unr F → ∃ (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (β : UnitaryShimuraModels.AbS.End p.X) (j : c.D.I) (m : ℕ), 0 < m ∧
    β * β - ((m * c.D.t₀ : ℤ) : UnitaryShimuraModels.AbS.End p.X) * β + ((m ^ 2 * c.D.m₀ : ℤ) : UnitaryShimuraModels.AbS.End p.X) = 0 ∧
    ∃ (d : p.X.Lie) (Dβ : Module.End ℂ d.V), UnitaryShimuraModels.AbS.Lie.IsDifferentialOf d d (UnitaryShimuraModels.AbS.End.h β) Dβ ∧
      Dβ = ((m : ℂ) * c.sC (c.D.τ j (c.D.a : c.D.O))) • (1 : Module.End ℂ d.V)
def Orb : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D)
  (S : IwahoriModel.SG.Sh i c.sC) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (U : Set S.X), UnitaryLift.Unr F → IsClopen U → U.Nonempty →
  ∃ (δ : c.D.G) (p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (o : IwahoriModel.SG.NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S.X), IwahoriModel.SG.Rel δ p p' ∧ IwahoriModel.SG.IsImageAtLevel i p' o ∧
    y ≫ S.f = 𝟙 _ ∧ y ≫ S.c = S.pt (RingHom.id ℂ) o ∧ y (IsLocalRing.closedPoint ℂ) ∈ U
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
variable [Rank]
open _root_.MiddleDegreeVanishing (HasImagQuadraticSplitAtTwo SplitsCompletelyIn)
def OrdAll : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (i : IwahoriModel.SG.Lev c.D) (R : Type)
  [CommRing R] [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ →+* ℂ)
  (s₀ : 𝓞 c.k →+* R) (S : IwahoriModel.SG.Sh i s₀) (dm : ℕ) [SmoothOfRelativeDimension dm S.f], HasImagQuadraticSplitAtTwo F → UnitaryLift.Unr F →
  Function.Injective ψ → (σ.comp ψ).comp s₀ = c.sC → i.Ok s₀ →
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ →
  ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ →
  (ℓ : 𝒪) ∈ maximalIdeal 𝒪 → ∀ (Z : SmallScheme₂) (h : Z ⟶ Sp (ResidueField 𝒪)) (a : Z ⟶ S.X),
  IsPullback a h S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)) → ∀ U : Set Z, IsClopen U → U.Nonempty →
  ∃ (z : Sp (ResidueField 𝒪) ⟶ Z) (v : IwahoriModel.SG.NaiveModuliObject i (ResidueField 𝒪)), z ≫ h = 𝟙 _ ∧ z (closedPoint _) ∈ U ∧
    z ≫ a ≫ S.c = S.pt ((residue 𝒪).comp ρ) v ∧ Nat.card {x : v.X.P (ResidueField 𝒪) // ℓ • x = 0} = ℓ ^ c.D.g
def AlgebraicValuationRingsAbovePrime : Prop := (∀ ℓ : ℕ, ℓ.Prime → ∃ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
    (_ : EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)), (ℓ : 𝒪) ∈ maximalIdeal 𝒪) ∧
  ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] (ψ : R →+* AlgebraicClosure ℚ) (r : R), ψ r ≠ 0 →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → ∀ 𝒪 : ValuationSubring (AlgebraicClosure ℚ), (ℓ : 𝒪) ∈ maximalIdeal 𝒪 →
      ∃ ρ : R →+* 𝒪, 𝒪.subtype.comp ρ = ψ ∧ IsUnit (ρ r)
def InjOf (p : ℕ) [Fact p.Prime] : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (n : ℕ) (Z : SmallScheme₂) (h : Z ⟶ Sp κ)
  [SmoothOfRelativeDimension n h] (U₀ : Z.Opens), (p : κ) ≠ 0 → UniformisedCompactification.IsFibreCompactification p n h U₀ →
  ∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ Z) [IsClosedImmersion i], Set.range i = (U₀ : Set Z)ᶜ →
    ∀ b : ℤ, b < n → Function.Injective (EtaleCohomologyTheory.puL (ZMod p) i b)
def InjOfOf : Prop := ∀ (p : ℕ) [Fact p.Prime], EtaleDuality.ProjectiveCorrespondenceStatement (ZMod p) p → InjOf p
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace IwahoriModel
variable [Rank]
def IsHeckeCorrespondenceComplex : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F)
  (eΓ : g.Γ ≃* GUq F) (n t : ℕ) (hn : 4 * Rank.r + 10 ≤ n) (h3 : 3 ≤ n) (ht : 4 ≤ t) (V : UniformisedComplexVariety g n)
  (SX : IwahoriModel.SG.Sh (principalLevelOfType c.D n t h3 ht) c.sC) (e : V.X ≅ SX.X) (eD : V.D ≃ₜ HermitianDomain F)
  (L : SplitPlaceIdempotents c.D.O c.D.I) (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [CharZero O₀]
  (s₀ : 𝓞 c.k →+* O₀) (inj : Function.Injective s₀) (ok : (principalLevelOfType c.D n t h3 ht).Ok s₀) (ov : IwahoriModel.SG.OvL L s₀)
  (hn' : ¬ L.l ∣ n) (ht' : ¬ L.l ∣ t) (hm' : ¬ L.l ∣ 1) (S : IwahoriModel.SG.Sh (principalLevelOfType c.D n t h3 ht) s₀)
  (dm : ℕ) [SmoothOfRelativeDimension dm S.f] (Xb : EtaleCohomologyTheory.SmallScheme₂) (fb : Xb ⟶ Sp O₀) (proj : EtaleCohomologyTheory.IsProj fb) (jX : S.X ⟶ Xb)
  [IsOpenImmersion jX] (jf : jX ≫ fb = S.f) (s : O₀ →+* ℂ) (a : SX.X ⟶ S.X) (w : c.D.I) (u : AdelicSymplecticBasics.Pl F)
  (lw : IwahoriModel.SG.PELLocalDataAtPlace c.D L w u) (j : ℕ)
  (J : IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme ⟨c.k, c.D, principalLevelOfType c.D n t h3 ht, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, dm, Xb, fb, proj, jX, jf⟩ w j)
  (δ : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F u)) (C' : EtaleCohomologyTheory.SmallScheme₂) (bC : C' ⟶ J.C) (c₁ c₂ : C' ⟶ V.X),
  UnitaryLift.Unr F → (g.K n).map e𝒢.toMonoidHom = Kof c (principalLevelOfType c.D n t h3 ht) → e.hom ≫ SX.f = V.j ≫ V.f →
  (∀ x : IwahoriModel.VH.UUa F, (e𝒢 (g.ε x)).1 = x.1) → Function.Injective s → s.comp s₀ = c.sC → IsPullback a SX.f S.f (specMapOfRingHom₂ s) →
  (∀ (o : IwahoriModel.SG.NaiveModuliObject (principalLevelOfType c.D n t h3 ht) ℂ) (y : Sp ℂ ⟶ SX.X), y ≫ SX.c = SX.pt (RingHom.id ℂ) o →
    y ≫ a ≫ S.c = S.pt s o) →
  (∀ ζ (x : g.𝒢), PtOf c (principalLevelOfType c.D n t h3 ht) SX (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom)) →
  (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) →
  (∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) →
  (∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F u) →* IwahoriModel.VH.UUa F), IwahoriModel.VH.IsLocalUnitaryEmbedding u jl → ∀ δ, (c.eG (lw.inc δ)).1 = (jl δ).1) →
  1 ≤ j → j ≤ 2 * Rank.r → δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) j → c₂ ≫ V.j ≫ V.f = c₁ ≫ V.j ≫ V.f → IsPullback bC c₂ J.c₂ (e.hom ≫ a) → c₁ ≫ e.hom ≫ a = bC ≫ J.c₁ →
  IwahoriModel.IsogenyCorrespondence.HeckeCorrGeometricPoints → IwahoriModel.IsogenyCorrespondence.HeckeCorrLegsFiniteEtale → V.IsHeckeCorrespondence (e𝒢.symm (c.eG (lw.inc δ))) c₁ c₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel
def PackOf : Prop := UniEnd → LocEnd → IsHeckeCorrespondenceComplex → IwahoriModel.SG.V4All → IwahoriModel.SG.ShEx → IsogenyCorrespondence.CorLoc → IsogenyCorrespondence.HeckeCorrGeometricPoints → IsogenyCorrespondence.HeckeCorrLegsFiniteEtale → IsogenyCorrespondence.ObjAt →
  MiddleDegreeVanishing.HeckeCorrespondence.ClosedPointsClosure → OrdAll → AlgebraicValuationRingsAbovePrime → UniformisedCompactification.Cmp → (∀ (p : ℕ) [Fact p.Prime], EtaleDuality.StS (ZMod p) p ∧ InjOf p) → Pack
end IwahoriModel
end
end
