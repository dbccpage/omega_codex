import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.Projectivity
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.SplitPlaces
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DegreeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.HeckeFunctionLevel
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.DoubleCosetSum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IntegralPointUniqueness
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LocalScalars
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.HeckeRelationCalculus

theorem hom_z (isog : IsogOf) (fac : Factor) {c : Ctx} {δ : c.D.G} {p p' : c.P} (h : Rel δ p p') (z : c.D.Z)
    (hz : ∀ v ∈ c.D.Λ, (z : c.D.O) • δ⁻¹ • v ∈ c.D.Λ) :
    ∃ φ : Hom p.X p'.X, ∀ v, Hom.app φ _ (p.μ.η (δ • v)) = p'.μ.η ((z : c.D.O) • v) := by
  obtain ⟨m, c₁, c₂, φ₀, hm, -, -, -, -, hη⟩ := h
  let ψ := Hom.comp φ₀ (End.h (p.i (z : c.D.O)))
  have hψ : ∀ v, Hom.app ψ _ (p.μ.η (δ • v)) = p'.μ.η (m • (z : c.D.O) • v) := fun v => by
    have e : Hom.app (End.h (p.i (z : c.D.O))) _ (p.μ.η (δ • v)) = p.μ.η ((z : c.D.O) • δ • v) :=
      (p.μ.lin _ _).symm
    rw [Hom.comp_app, e, ← LocalAnnihilatorLattice.G_z, hη]
  obtain ⟨θ, hθ, -⟩ := hfac isog fac ψ m hm fun x hx => by
    obtain ⟨u, rfl⟩ := p.μ.surj x m hm hx
    rw [← map_nsmul, p.μ.ker] at hx
    rw [← smul_inv_smul δ u, hψ, (p'.μ.ker _).2]
    have e : m • (z : c.D.O) • δ⁻¹ • u = (z : c.D.O) • δ⁻¹ • (m • u) := by
      rw [smul_nsmul' δ⁻¹, smul_comm]
    rw [e]
    exact hz _ hx
  refine ⟨θ, fun v => ?_⟩
  have e1 : δ • v = m • δ • ((m : ℚ)⁻¹ • v) := by rw [← smul_nsmul', div_nsmul m hm]
  rw [e1, map_nsmul, ← Hom.app_nsmul_id m, ← Hom.comp_app, hθ, hψ, smul_comm, div_nsmul m hm]
end IwahoriModel.IwahoriLevelModel₂.TorsionValuationIsogeny
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.CentralMultiplierConjugation
open UnitarySimilitudeShimura UnitaryShimuraModels.Tw
open UnitaryShimuraModels (cj)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : UnitarySimilitudeShimura.Inf k B N}
  {T : UnitarySimilitudeShimura.Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C}

theorem evalAtPoint_eq_of_point_eq {Y : SmallScheme₃} {x x' : Sp Qb ⟶ Y} (e : x = x') {U : Y.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U) (hx' : ⊤ ≤ x' ⁻¹ᵁ U)
    (s : Γ(Y, U)) : evQ x hx s = evQ x' hx' s := by subst e; rfl

theorem evalAtPoint_appLE {Y Y' : SmallScheme₃} (x : Sp Qb ⟶ Y) (f : Y ⟶ Y') {U : Y'.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hx : ⊤ ≤ x ⁻¹ᵁ V) (hx' : ⊤ ≤ (x ≫ f) ⁻¹ᵁ U) (s : Γ(Y', U)) :
    evQ x hx (f.appLE U V e s) = evQ (x ≫ f) hx' s := by
  unfold evQ
  rw [← Scheme.Hom.appLE_comp_appLE x f U V ⊤ e hx]
  rfl

theorem ptC (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (p : T.Pt) :
    (T.pt (cj h K) p).1 ≫ conjugatedModelMap M h hK = (T.pt K (T.act p h)).1 ≫ M.j := by
  rw [conjugatedModelMap, ← Category.assoc, T.pt_t]

theorem kerS_conj (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ) (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) :
    kerS ψ' δ = kerS ψ (h⁻¹ * δ * h) := by
  simp only [kerS, hc]

def conjugateModelDegreeData (M : UnitarySimilitudeShimura.Model T E₀ K ψ) (hK : T.sm K) (hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ)
    (hc' : ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ) (x : TorsionValuationDeterminantData M) : TorsionValuationDeterminantData (conjModel₂ M hK hc hc') where
  ν := x.ν
  ν_mul := x.ν_mul
  ν_int := x.ν_int
  ν_w := x.ν_w
  val v p := x.val v (T.act p h)
  val_nn v p := x.val_nn v _
  val_zero v p := x.val_zero v _
  val_pos v p := x.val_pos v _
  val_act v p δ y h1 h2 := by
    show x.val v (T.act p h) _ ≤ x.val v (T.act (T.act p δ) h) _
    rw [act_conj]
    have h1' : IsIntegralLocalMatrix₂ (UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h)⁻¹) := by rw [UnitaryShimuraModels.Tw.conj_inv, hc]; exact h1
    have h2' : ¬ IsIntegralVector₆ (UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h)⁻¹ *ᵥ y) := by rw [UnitaryShimuraModels.Tw.conj_inv, hc]; exact h2
    have := x.val_act v (T.act p h) (h⁻¹ * δ * h) y h1' h2'
    rwa [UnitaryShimuraModels.Tw.conj_inv, hc] at this
  A := x.A
  U := x.U
  aff := x.aff
  cov := x.cov
  g := x.g
  θ p δ a a' := x.θ (T.act p h) (h⁻¹ * δ * h) a a'
  θ_ne p δ a a' h1 h2 := by
    change ⊤ ≤ ((T.pt (cj h K) p).1 ≫ conjugatedModelMap M h hK) ⁻¹ᵁ x.U a at h1
    change ⊤ ≤ ((T.pt (cj h K) (T.act p δ)).1 ≫ conjugatedModelMap M h hK) ⁻¹ᵁ x.U a' at h2
    rw [ptC] at h1 h2
    rw [act_conj] at h2
    exact x.θ_ne _ _ a a' h1 h2
  θ_K p δ a a' y hy y' hy' := by
    show x.θ (T.act (T.act p y) h) _ a a' = _
    rw [act_conj, show h⁻¹ * (y⁻¹ * δ * y') * h = (h⁻¹ * y * h)⁻¹ * (h⁻¹ * δ * h) * (h⁻¹ * y' * h) by group]
    exact x.θ_K _ _ a a' _ (cjK y hy) _ (cjK y' hy')
  θ_chg p δ a b a' b' h1 h2 := by
    have e1 : (T.pt (cj h K) p).1 ≫ (conjModel₂ M hK hc hc').j = (T.pt K (T.act p h)).1 ≫ M.j := ptC M hK p
    have e2 : (T.pt (cj h K) (T.act p δ)).1 ≫ (conjModel₂ M hK hc hc').j =
        (T.pt K (T.act (T.act p h) (h⁻¹ * δ * h))).1 ≫ M.j := by
      rw [← act_conj]; exact ptC M hK _
    have h1' := h1
    rw [e1] at h1'
    have h2' := h2
    rw [e2] at h2'
    have := x.θ_chg (T.act p h) (h⁻¹ * δ * h) a b a' b' h1' h2'
    convert this using 2
    · exact evalAtPoint_eq_of_point_eq e1 _ _ _
    · exact evalAtPoint_eq_of_point_eq e2 _ _ _
  θ_mul p δ δ' a a' a'' h1 := by
    change ⊤ ≤ ((T.pt (cj h K) (T.act p δ)).1 ≫ conjugatedModelMap M h hK) ⁻¹ᵁ x.U a' at h1
    rw [ptC, act_conj] at h1
    show x.θ _ (h⁻¹ * (δ * δ') * h) a a'' = x.θ _ _ a a' * x.θ (T.act (T.act p δ) h) _ a' a''
    rw [show h⁻¹ * (δ * δ') * h = (h⁻¹ * δ * h) * (h⁻¹ * δ' * h) by group, act_conj]
    exact x.θ_mul _ _ _ a a' a'' h1
  θ_reg δ K' s s₀ h₁ h₂ a a' := by
    set K₀ := cj h⁻¹ K' with hK₀
    have s₁ : T.sm K₀ := T.sm_conj K' h⁻¹ s
    have m₀ : ∀ b ∈ K', h⁻¹ * b * h ∈ K₀ := fun b hb => mem_conjSubgroup_iff₉.2 (by simpa [mul_assoc] using hb)
    have m₁ : ∀ b ∈ K₀, h * b * h⁻¹ ∈ K' := fun b hb => by simpa using mem_conjSubgroup_iff₉.1 hb
    have hle' : K' ≤ cj h K := fun b hb => by simpa using h₁ b hb
    have le₀ : K₀ ≤ K := fun b hb => by
      have := cjK _ (hle' (m₁ b hb))
      rwa [UnitaryShimuraModels.Tw.conj_conj] at this
    have c1 : ∀ b ∈ K₀, (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)⁻¹ * b * 1 ∈ K := fun b hb => by simpa using le₀ hb
    have c₀ : ∀ b ∈ K₀, (h⁻¹ * δ * h)⁻¹ * b * (h⁻¹ * δ * h) ∈ K := fun b hb => by
      have := cjK _ (h₂ _ (m₁ b hb))
      have e : h⁻¹ * (δ⁻¹ * (h * b * h⁻¹) * δ) * h = (h⁻¹ * δ * h)⁻¹ * b * (h⁻¹ * δ * h) := by group
      rwa [e] at this
    have d1 : ∀ b ∈ K', h⁻¹ * b * h ∈ K := fun b hb => le₀ (m₀ b hb)
    have d2 : ∀ b ∈ K', (δ * h)⁻¹ * b * (δ * h) ∈ K := fun b hb => by
      have := cjK _ (h₂ b hb)
      have e : h⁻¹ * (δ⁻¹ * b * δ) * h = (δ * h)⁻¹ * b * (δ * h) := by group
      rwa [e] at this
    obtain ⟨Θ₀, hΘ⟩ := x.θ_reg (h⁻¹ * δ * h) K₀ s₁ hK c1 c₀ a a'
    have E1 : T.t 1 K' (cj h K) s s₀ h₁ ≫ (conjModel₂ M hK hc hc').j =
        T.t h K' K₀ s s₁ m₀ ≫ (T.t 1 K₀ K s₁ hK c1 ≫ M.j) := by
      show T.t 1 K' (cj h K) s s₀ h₁ ≫ (T.t h (cj h K) K (T.sm_conj K h hK) hK cjK ≫ M.j) = _
      rw [← Category.assoc, ← Category.assoc, t_comp' T (mul_one h) s s₁ hK m₀ c1 d1,
        t_comp' T (one_mul h) s _ hK h₁ cjK d1]
    have E2 : T.t δ K' (cj h K) s s₀ h₂ ≫ (conjModel₂ M hK hc hc').j =
        T.t h K' K₀ s s₁ m₀ ≫ (T.t (h⁻¹ * δ * h) K₀ K s₁ hK c₀ ≫ M.j) := by
      show T.t δ K' (cj h K) s s₀ h₂ ≫ (T.t h (cj h K) K (T.sm_conj K h hK) hK cjK ≫ M.j) = _
      rw [← Category.assoc, ← Category.assoc, t_comp' T (by group : h * (h⁻¹ * δ * h) = δ * h) s s₁ hK m₀ c₀ d2,
        t_comp' T rfl s _ hK h₂ cjK d2]
    have le : (T.t 1 K' (cj h K) s s₀ h₁ ≫ (conjModel₂ M hK hc hc').j) ⁻¹ᵁ x.U a ⊓
        (T.t δ K' (cj h K) s s₀ h₂ ≫ (conjModel₂ M hK hc hc').j) ⁻¹ᵁ x.U a' ≤
        T.t h K' K₀ s s₁ m₀ ⁻¹ᵁ ((T.t 1 K₀ K s₁ hK c1 ≫ M.j) ⁻¹ᵁ x.U a ⊓
          (T.t (h⁻¹ * δ * h) K₀ K s₁ hK c₀ ≫ M.j) ⁻¹ᵁ x.U a') := by
      rw [E1, E2]
      exact fun z hz => hz
    refine ⟨(T.t h K' K₀ s s₁ m₀).appLE _ _ le Θ₀, fun p hh => ?_⟩
    have hh' : ⊤ ≤ ((T.pt K' p).1 ≫ T.t h K' K₀ s s₁ m₀) ⁻¹ᵁ ((T.t 1 K₀ K s₁ hK c1 ≫ M.j) ⁻¹ᵁ x.U a ⊓
          (T.t (h⁻¹ * δ * h) K₀ K s₁ hK c₀ ≫ M.j) ⁻¹ᵁ x.U a') := by
      rw [Scheme.Hom.comp_preimage]
      exact hh.trans (Scheme.Hom.preimage_mono _ le)
    rw [evalAtPoint_appLE _ _ le hh hh']
    have e3 : (T.pt K' p).1 ≫ T.t h K' K₀ s s₁ m₀ = (T.pt K₀ (T.act p h)).1 := T.pt_t _ _ _ _ _ _ _
    rw [evalAtPoint_eq_of_point_eq e3 hh' (e3 ▸ hh'), hΘ]
  θ_val v p δ a a' h1 h2 h3 := by
    show x.ν v (x.θ _ _ a a') = N * ∑ᶠ y ∈ kerS ψ' δ, x.val v (T.act p h) y
    change ⊤ ≤ (M.red v (T.act (T.act p δ) h)).1 ⁻¹ᵁ x.U a' at h3
    rw [act_conj] at h3
    rw [kerS_conj hc]
    refine x.θ_val v _ _ a a' ?_ h2 h3
    rw [UnitaryShimuraModels.Tw.conj_inv, hc]; exact h1
  θ_pi v p δ a a' c n h1 h2 h3 h4 := by
    change ⊤ ≤ (M.red v (T.act (T.act p δ) h)).1 ⁻¹ᵁ x.U a' at h4
    rw [act_conj] at h4
    refine x.θ_pi v _ _ a a' c n ?_ h2 h3 h4
    rw [UnitaryShimuraModels.Tw.conj_inv, hc]; exact h1

theorem modelConjX_of (hm : XMatConj) (hw : XMatWConj) : ModelConjX := by
  intro k E₀ _ _ B _ _ _ _ N _ C I T K w ψ ψ' h M hK hψ ⟨x⟩ hx hxw
  have hc : ∀ δ, UnitarySimilitudeShimura.cw ψ (h⁻¹ * δ * h) = UnitarySimilitudeShimura.cw ψ' δ := fun δ => by
    rw [← hψ, UnitaryShimuraModels.Tw.conj_conj']
  exact ⟨conjModel₂ M hK hc hψ, ⟨conjugateModelDegreeData M hK hc hψ x⟩, hm k E₀ B N C I T K w ψ ψ' h M hK hc hψ hx,
    hw k E₀ B N C I T K w ψ ψ' h M hK hc hψ hxw⟩
end IwahoriModel.IwahoriLevelModel₂.CentralMultiplierConjugation
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.ShimuraVarietyModelAssembly
open UnitaryShimuraModels UnitaryShimuraModels.ModelsAtPlaces UnitarySimilitudeShimura UnitarySimilitudeShimura.B1 Crystallinity Crystallinity.ShimuraVarietyDatum UnitaryShimuraModels.Done

variable (c : UnitaryAlgebraSetting)

theorem firstX (mx : ModelExistsWithDegreeData) (mc : ModelConjX) (dq : DivisionPlaceOverPrime) (sp : ShProjE)
    (sat : PELDatumExistence.Sat c.b) (stab : ∀ u, conjPlace c.k u ≠ u → PELDatumExistence.Stab c.b u) (T : UnitarySimilitudeShimura.Tower c.C c.I) (lk : ShimuraTowerIdentification₂ c T)
    (w : Pl c.k) (ψ : Spl c.B c.D.N w) (K₁ : Subgroup (UnitarySimilitudeGroupType c.B c.C)) (hs : SplitE c.E₀ w)
    (ho : IsOpen (K₁ : Set (UnitarySimilitudeGroupType c.B c.C))) (hc : IsCompact (K₁ : Set (UnitarySimilitudeGroupType c.B c.C))) (hg : GoodAt c.E₀ K₁ ψ) :
    ∃ K ≤ K₁, T.sm K ∧ GoodAt c.E₀ K ψ ∧ ∃ M : Model T c.E₀ K ψ, Nonempty (TorsionValuationDeterminantData M) ∧ ReductionFrobeniusMatching c.E₀ M ∧ ReductionConnectedLineMatching M := by
  have top : IsTopologicalGroup (UnitarySimilitudeGroupType c.B c.C) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.tg
  obtain ⟨-, -, -, -, d5⟩ := pelDatumDictionary_holds₂ c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base
  obtain ⟨l, ψ₀, hl⟩ := c.loc w hs ⟨ψ⟩
  obtain ⟨-, -, -, -, e5, e6, e7⟩ := d5 w l ψ₀ hl hs
  obtain ⟨h, hA, hcw⟩ := e7 ψ
  obtain ⟨i, hi, hle⟩ := e6 _ (isOpen_conjSubgroup₂ h⁻¹ ho) (good_conj hA hcw hg)
  obtain ⟨S⟩ := (shEx c.k c.D i (LocalizedIntegers w) (sW w) (GenericFibreUniqueness.injective_toLocalRing w) (admissible_of_good c l hi)).1
  obtain ⟨M₀, x₀, m₀, w₀⟩ := mx c T lk w l ψ₀ i S hl hs (proj_at c dq sp shProj sat stab hl hs hi S) hi
  obtain ⟨gd, -⟩ := modelConj_holds c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ h M₀ (sm_level_of_shimuraTowerIdentification c lk i) hcw
  obtain ⟨M', x', m', w'⟩ := mc c.k c.E₀ c.B c.D.N c.C c.I T (c.b.K i) w ψ₀ ψ h M₀ (sm_level_of_shimuraTowerIdentification c lk i) hcw x₀ m₀ w₀
  refine ⟨cj h (c.b.K i), fun x hx => ?_, (lk.sm _).2 ⟨i, h, rfl⟩, gd (e5 i hi), M', x', m', w'⟩
  rw [mem_conjSubgroup₂] at hx
  have := hle hx
  rw [mem_conjSubgroup₂, inv_inv] at this
  simpa [mul_assoc] using this

theorem shVarX_of (mx : ModelExistsWithDegreeData) (mc : ModelConjX) (dq : DivisionPlaceOverPrime) (sp : ShProjE) : ShVarX := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S base _ odd one dat
  let φ₀ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨D, b, rfl, sat, stab, hloc, hdiv⟩ := existsSaturatedStableDatum₂ k E₀ B N C S φ₀ base one dat
  obtain ⟨ψ, h1, h2⟩ := dat.definite (φ₀.comp (algebraMap k Qb))
  let I : UnitarySimilitudeShimura.Inf k B D.N := ⟨φ₀, ψ, ⟨h1, h2⟩⟩
  obtain ⟨sg, hsg, u1, u2⟩ := UnitarySimilitudeShimura.un
  let c : UnitaryAlgebraSetting := { k := k, E₀ := E₀, B := B, C := C, S := S, D := D, I := I, b := b, base := base, one_lt := one,
                                     odd := odd, dat := dat, loc := hloc, div := hdiv, sg := sg, hsg := hsg, un1 := u1, un2 := u2 }
  obtain ⟨T, ⟨lk⟩⟩ := tower_exists shEx heckeMap genFib (genSmooth_of perEx pelDatumDictionary_holds₂) glue_holds₂ relCalc act entry levelStructureCalculus_holds₂
    pelDatumDictionary_holds₂ towerPointCalculus_holds uniformisationExists_holds₂ unIff cmPointsAlgebraic_holds₂ c
  have hMo' : ModelEx := fun c T L w l ψ i S loc spl far hi =>
    modelExP c T L w l ψ i S loc spl (PointsWithModels.proj hi S shProj far) hi
  exact ⟨I, T, fun w ψ K₁ hs ho hc hg => firstX c mx mc dq sp sat stab T lk w ψ K₁ hs ho hc hg,
    (ModelsAtPlaces.core c pelDatumDictionary_holds₂ hMo' modelConj_holds
      (affEx_of_hodgeBundleAmple shEx shProj hodgeBundleExists_holds₂ perEx (UnitarySimilitudeShimura.amp UnitarySimilitudeShimura.poincareSeriesOnBall_holds) ampleSpread_holds hasse genFib (genSmooth_of perEx pelDatumDictionary_holds₂)
        shimuraFieldBaseChange_holds moduliObjectBaseChange_holds) manyW_holds shEx T lk).2⟩

theorem shVarX_of' (mx : ModelExistsWithDegreeData) (mc : ModelConjX) : ShVarX := shVarX_of mx mc Crystallinity.divisionPlaceOverPrime₂ Crystallinity.shProj

theorem shVarX_of'' (mx : ModelExistsWithDegreeData) (xc : XMatConj) (xw : XMatWConj) : ShVarX :=
  shVarX_of' mx (CentralMultiplierConjugation.modelConjX_of xc xw)
end IwahoriModel.IwahoriLevelModel₂.ShimuraVarietyModelAssembly
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.ModelFamilyExistence
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Crystallinity Crystallinity.ShimuraVarietyDatum UnitaryShimuraModels.Done

set_option maxHeartbeats 1000000 in
theorem modelExistsWithFamily_holds : ModelExistsWithFamily := by
  intro c T L w l ψ i hi S hp X H hN loc spl hpj
  obtain ⟨v₀⟩ := over_ex w
  obtain ⟨S', j, pb, hj⟩ := gen_ex hi S H.rd.sh
  obtain ⟨ε, hε⟩ := iso_ex L (toK_comp_eq_algebraMap w) S'
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    letI := localRingAlgebra₂ w
    haveI := localRing_frac w
    exact shSmooth ((X v₀).ctx hi) ((X v₀).primeProjectiveModelSetting hi S hp) c.k _ S'.f j (auxiliary_finiteness w) pb
      (pure (genPure_of perEx) (toK_comp_eq_algebraMap w) S')
  have hsm' : Smooth S.f := SmoothOfRelativeDimension.smooth (c.D.N - 1) _
  obtain ⟨-, dN, -, dF, -⟩ := (pelDatumDictionary_holds₂ c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ loc spl
  have cw := loc.1
  have dP : ∀ δ, l.InP δ ↔ UnitarySimilitudeShimura.InP ψ (c.b.eG δ) := fun δ => by rw [Loc.InP, cw]; rfl
  have dS : ∀ δ, l.Slope δ ↔ UnitarySimilitudeShimura.Slope ψ (c.b.eG δ) := fun δ => by rw [Loc.Slope, dP, cw]; rfl
  have gpr : ∀ (K : Type) [Field K] [Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) K] [IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) K] (j : Lev c.D)
      (T : Sh j ((algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) K).comp (sW w))), IsProper T.f := fun K _ _ _ j T => by
    haveI := charZero_ow w
    have inj := IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) K
    haveI : CharZero K := charZero_of_injective_ringHom inj
    exact proper_of (genFib c K _ (inj.comp (toLocalRing_injective w)) j T)
  have hj' : ∀ (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (u : NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ (ε.hom ≫ j) ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u := fun p u h => by
    have := hj Qb (algebraMap c.k Qb) u (_ ≫ ε.hom) ((Category.assoc _ _ _).trans (hε.2 p u h))
    rw [Category.assoc] at this ⊢
    exact this
  let F := fun v => Cx.fam (X v) hi S hp L H hN
  refine ⟨{
    X := S.X
    f := S.f
    sp := ⟨hsm, hpj⟩
    j := ε.hom ≫ j
    pb := ?_
    corr := corr hi S L (X v₀) hp hsm' H.rd.sh genFib heckeMap glue_holds₂ H.rd.ent corrEx S' j pb hj hε
    red := fun v => Cx.red (X v) hi S hp L H hN
    red_spec := fun v p x hx => Cx.red_spec (X v) hi S hp L H hN _ hj' p x hx
    red_surj := fun v => Cx.red_surj (X v) hi S hp L H hN
    W := fun v p => (F v).W p
    W_act := fun v p δ => ?_
    W_ne := fun v p => (F v).W_ne H p
    W_red := fun v p p' e => (F v).W_red H ((Cx.red_iff (X v) hi S hp L H hN p p').1 e)
    frob := fun v p δ c' a h1 h2 h3 h4 h5 => ?_
    Ig := fun v p p' => (F v).IsSameIgusaPointInFamily p p'
    igusa_standard_line := fun v p p' h => ⟨h.1, (show (F v).W p' = _ from h.2.1).trans (show (F v).W p = _ from h.1).symm⟩
    ig_N := fun v p δ h1 h2 => ?_
    ig_symm := fun v p p' => (F v).isSameIgusaPoint_symm
    ig_trans := fun v p p' p'' => (F v).isSameIgusaPoint_trans
    ig_act := fun v p p' δ h1 h2 => ?_
    ig_red := fun v p p' h1 h2 => ?_
    ig_free := fun v p a h1 h2 => ?_
    lift := fun v p δ h1 h2 => ?_
    lift_uniq := fun v p p' δ n n' h1 h2 h3 h4 h5 h6 => ?_
    lie := fun v p τ γ lam δ h1 h2 h3 => ?_ },
    ⟨⟨Iso.refl _, (Category.id_comp _).symm, fun p u h => ?_, fun v p => ?_⟩, fun v p => rfl, fun v p p' => Iff.rfl⟩⟩
  · have := (IsPullback.of_horiz_isIso (fst := ε.hom) (snd := T.f _) (f := S'.f) (g := 𝟙 _)
      ⟨by rw [hε.1, Category.comp_id]⟩).paste_horiz pb
    rwa [Category.id_comp] at this
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]; exact (F v).W_act H p δ
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨c', rfl⟩ := c.b.eG.surjective c'
    rw [← map_inv, ← cw] at h2
    rw [← cw] at h3 h4
    obtain ⟨e1, e2⟩ := dF δ c' a h1 h2 h4 h5
    rw [← map_mul]
    exact Cx.red_frob (X v) hi S hp L H hN e1 (by rw [e2]; exact h3)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act_of_inN H h1 ((dN δ).2 h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act H h1 ((dP δ).2 h2)
  · refine (Cx.red_iff (X v) hi S hp L H hN p p').trans (((F v).reduction_eq_iff_isSameIgusaPoint H h1.1 h2.1).trans ⟨?_, ?_⟩)
    · rintro ⟨a, a1, a2, a3⟩
      exact ⟨_, mem_K.2 a1, (dP a).1 a2, a3⟩
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨a, rfl⟩ := c.b.eG.surjective a
      exact ⟨a, mem_K.1 a1, (dP a).2 a2, a3⟩
  · obtain ⟨a, rfl⟩ := c.b.eG.surjective a
    exact (dN a).1 ((F v).inN_of_isSameIgusaPoint_act H (mem_K.1 h1) h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨p', n, a1, a2, a3⟩ := (F v).lift H (auxiliary_finiteness w) hsm' gpr ((dP δ).2 h1.1) h2
    exact ⟨p', c.b.eG n, a1, (dN n).1 a2, by rw [← map_mul]; exact a3⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨n, rfl⟩ := c.b.eG.surjective n
    obtain ⟨n', rfl⟩ := c.b.eG.surjective n'
    rw [← map_mul] at h5 h6
    obtain ⟨m, a1, a2⟩ := (F v).uniq H (slope_r ((dS δ).2 h1) ((dN n).2 h3)) (slope_r ((dS δ).2 h1) ((dN n').2 h4))
      h5 h6 h2
    exact ⟨_, (dN m).1 a1, a2⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]
    exact Cx.lie (X v) hi S hp L H hN lieMdl lieScalEx towerPointCalculus_holds unIff p τ γ lam δ h1 h2 ((dS δ).2 h3)
  · show (T.pt (c.b.K i) (L.cls p)).1 ≫ (ε.hom ≫ j) ≫ 𝟙 S.X ≫ S.c = _
    rw [Category.id_comp]
    exact hj' p u h
  · exact Category.comp_id _
end IwahoriModel.IwahoriLevelModel₂.ModelFamilyExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

section mat
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

theorem comap_span (A A' : Matrix (Fin N) (Fin N) (Ew k w)) (h1 : A' * A = 1) (h2 : A * A' = 1)
    (x : Fin N → Ew k w) : (Submodule.span (Ew k w) {x}).comap A.mulVecLin = Submodule.span (Ew k w) {A' *ᵥ x} := by
  ext y
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← Matrix.mulVec_smul, ht, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← ht, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩

theorem le_one_of_le_exp {x : WithZero (Multiplicative ℤ)} {a : ℤ} (h : x ≤ WithZero.exp a) (ha : a ≤ 0) : x ≤ 1 :=
  h.trans (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 ha)

theorem lt_one_of_le_exp {x : WithZero (Multiplicative ℤ)} {a : ℤ} (h : x ≤ WithZero.exp a) (ha : a < 0) : x < 1 :=
  h.trans_lt (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 ha)

theorem mul_mul_le_exp_add_add {x y z : WithZero (Multiplicative ℤ)} {a b c : ℤ} (hx : x ≤ WithZero.exp a)
    (hy : y ≤ WithZero.exp b) (hz : z ≤ WithZero.exp c) : x * y * z ≤ WithZero.exp (a + b + c) := by
  rw [WithZero.exp_add, WithZero.exp_add]; exact mul_le_mul' (mul_le_mul' hx hy) hz

theorem valuation_diagonal_conj_lt_one {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (c : Fin N)
    {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) (hr : SmallOffRow c (A - 1)) :
    IsIntegralLocalMatrix₂ (IntegralBaseValuation.dgMat ϖ N c.val * A * IntegralBaseValuation.diagonalUniformizerInverse ϖ N c.val) ∧
      ∀ i l : Fin N, l < i → Valued.v ((IntegralBaseValuation.dgMat ϖ N c.val * A * IntegralBaseValuation.diagonalUniformizerInverse ϖ N c.val) i l) < 1 := by
  have hs : ∀ i l, i ≠ c → i ≠ l → Valued.v (A i l) ≤ WithZero.exp (-1 : ℤ) := fun i l hi hil => by
    have := hr i l hi
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hil, sub_zero] at this
  have hA' : ∀ i l, Valued.v (A i l) ≤ WithZero.exp 0 := fun i l => (hA i l).trans_eq WithZero.exp_zero.symm
  have vi : Valued.v ϖ⁻¹ = WithZero.exp 1 := by rw [map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
  have e1 : ∀ i : Fin N, Valued.v (if i.val < c.val then ϖ⁻¹ else 1) ≤
      WithZero.exp (if i.val < c.val then 1 else 0) := fun i => by
    split_ifs <;> simp [vi]
  have e2 : ∀ l : Fin N, Valued.v (if l.val < c.val then ϖ else 1) ≤
      WithZero.exp (if l.val < c.val then -1 else 0) := fun l => by
    split_ifs <;> simp [hϖ]
  have entry : ∀ i l, (IntegralBaseValuation.dgMat ϖ N c.val * A * IntegralBaseValuation.diagonalUniformizerInverse ϖ N c.val) i l =
      (if i.val < c.val then ϖ⁻¹ else 1) * A i l * (if l.val < c.val then ϖ else 1) := fun i l => by
    rw [IntegralBaseValuation.dgMat, IntegralBaseValuation.diagonalUniformizerInverse, diagonal_mul_mul_diagonal_apply]
  refine ⟨fun i l => ?_, fun i l hli => ?_⟩
  · rw [entry, map_mul, map_mul]
    by_cases hi : i.val < c.val
    · have hic : i ≠ c := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      by_cases hl : l.val < c.val
      · exact le_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hA' i l) (e2 l)) (by simp [hi, hl])
      · have hil : i ≠ l := fun h => by rw [h] at hi; exact hl hi
        exact le_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hs i l hic hil) (e2 l)) (by simp [hi, hl])
    · refine le_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hA' i l) (e2 l)) ?_
      simp only [if_neg hi]; split_ifs <;> norm_num
  · rw [entry, map_mul, map_mul]
    have hil : i ≠ l := ne_of_gt hli
    have hli' : l.val < i.val := hli
    by_cases hi : i.val < c.val
    · have hic : i ≠ c := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      exact lt_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hs i l hic hil) (e2 l))
        (by simp [hi, show l.val < c.val by omega])
    · by_cases hl : l.val < c.val
      · exact lt_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hA' i l) (e2 l)) (by simp [hi, hl])
      · have hic : i ≠ c := fun h => by rw [h] at hli'; exact hl hli'
        exact lt_one_of_le_exp (mul_mul_le_exp_add_add (e1 i) (hs i l hic hil) (e2 l)) (by simp [hi, hl])

theorem smallOffRow_inv_sub_one {c : Fin N} {Z Z' : Matrix (Fin N) (Fin N) (Ew k w)} (h : Z * Z' = 1) (hr : SmallOffRow c (Z - 1))
    (hZ' : IsIntegralLocalMatrix₂ Z') : SmallOffRow c (Z' - 1) := by
  have e : Z' - 1 = (1 - Z) * Z' := by rw [sub_mul, one_mul, h]
  have hr1 : SmallOffRow c (1 - Z) := fun i j hi => by
    have h2 := hr i j hi
    calc Valued.v ((1 - Z) i j) = Valued.v ((Z - 1) i j) := by
          rw [← Valuation.map_neg, Matrix.sub_apply, Matrix.sub_apply, neg_sub]
      _ ≤ _ := h2
  rw [e]; exact smallOffRow_mul_integral hr1 hZ'
end mat

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

set_option maxHeartbeats 1000000 in
theorem conj_mem_iwahori_of_smallOffRow (hs : IsStandardIwahoriSetup E₀ T K KI ψ) {ϖ : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (c : Fin N)
    (g : UnitarySimilitudeGroupType B C) (hw : AtW w g) (hg : cw ψ g = IntegralBaseValuation.dgMat ϖ N c.val) {z : UnitarySimilitudeGroupType B C} (hz : z ∈ K)
    (hr : SmallOffRow c (cw ψ z - 1)) : g * z * g⁻¹ ∈ KI := by
  have h0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hgi : cw ψ g⁻¹ = IntegralBaseValuation.diagonalUniformizerInverse ϖ N c.val := IntegralBaseValuation.cw_inv_eq_dgInv ϖ h0 _ g hg
  have hZ : IsIntegralLocalMatrix₂ (cw ψ z) := hs.2.1.1 z hz
  have hZ' : IsIntegralLocalMatrix₂ (cw ψ z⁻¹) := hs.2.1.1 _ (K.inv_mem hz)
  have hr' : SmallOffRow c (cw ψ z⁻¹ - 1) := smallOffRow_inv_sub_one (localComponent_mul_inv z) hr hZ'
  have hh := valuation_diagonal_conj_lt_one (A := cw ψ z) hϖ c hZ hr
  have hh' := valuation_diagonal_conj_lt_one (A := cw ψ z⁻¹) hϖ c hZ' hr'
  have ecw : ∀ x : UnitarySimilitudeGroupType B C, cw ψ (g * x * g⁻¹) = IntegralBaseValuation.dgMat ϖ N c.val * cw ψ x * IntegralBaseValuation.diagonalUniformizerInverse ϖ N c.val :=
    fun x => by rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, hg, hgi]
  have hK : g * z * g⁻¹ ∈ K := by
    have hx : g * z * g⁻¹ * z⁻¹ ∈ K := by
      refine hs.2.1.2.1 _ ?_ ?_ ?_
      · have := UnitaryShimuraModels.Tw.atPlace_conj₂ z⁻¹ g⁻¹ (IntegralBaseValuation.concentratedAt_inv_of_concentratedAt hw)
        rw [inv_inv] at this
        rw [show g * z * g⁻¹ * z⁻¹ = g * (z * g⁻¹ * z⁻¹) by group]
        exact IntegralBaseValuation.concentratedAt_mul_of_concentratedAt hw this
      · rw [IntegralBaseValuation.localComponent_mul, ecw]; exact IntegralBaseValuation.intMat_mul hh.1 hZ'
      · rw [show (g * z * g⁻¹ * z⁻¹)⁻¹ = z * (g * z⁻¹ * g⁻¹) by group, IntegralBaseValuation.localComponent_mul, ecw]
        exact IntegralBaseValuation.intMat_mul hZ hh'.1
    rw [show g * z * g⁻¹ = g * z * g⁻¹ * z⁻¹ * z by group]
    exact K.mul_mem hx hz
  refine (hs.2.2.1 _).2 ⟨hK, fun i l hli => ?_⟩
  rw [ecw]; exact hh.2 i l hli
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

set_option maxHeartbeats 4000000 in
theorem unique_lift_of_reduction_eq_of_matching (Z : ITower M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (D : TorsionValuationDeterminantData M) (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (d : Fin (N - 1) → ℕ) (p : T.Pt)
    (hp : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j) :
    ∃ g : UnitarySimilitudeGroupType B C, (∀ a ∈ KI, g⁻¹ * a * g ∈ K) ∧ ∀ p₁ : T.Pt, (∃ a ∈ K, T.act p g = T.act (T.act p₁ g) a) →
      Z.rd KI v p₁ = Z.rd KI v p → ∃ a ∈ KI, p = T.act p₁ a := by
  obtain ⟨u, hWu, hIV, hu1, hlt⟩ := FrobeniusReducedCount.cell_line_unit_coordinate h0.2.2.2.2 D v p d hp
  obtain ⟨ϖ, hϖ⟩ := IwahoriLevelReduction.exV (k := k) (w := w) 1
  have hϖ' : Valued.v ϖ = WithZero.exp (-1 : ℤ) := by rw [hϖ]; norm_num
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; rw [map_zero] at hϖ'; exact WithZero.exp_ne_zero hϖ'.symm
  obtain ⟨g, hw, hg⟩ := h0.2.2.2.2 ⟨IntegralBaseValuation.dgMat ϖ N (FrobeniusReducedCount.cellIndex₂ d).val, IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val,
    IntegralBaseValuation.dgMat_mul_diagonalUniformizerInverse ϖ hϖ0 _, IntegralBaseValuation.diagonalUniformizerInverse_mul_dgMat ϖ hϖ0 _⟩
  have hg' : cw ψ g = IntegralBaseValuation.dgMat ϖ N (FrobeniusReducedCount.cellIndex₂ d).val := hg
  have hgK : ∀ a ∈ KI, g⁻¹ * a * g ∈ K := IntegralBaseValuation.conj_mem h0 ϖ hϖ' _ g hw hg'
  refine ⟨g, hgK, fun p₁ ⟨a, haK, hpa⟩ hrd => ?_⟩
  have hT : T.sm K := h0.1
  have hK : GoodAt E₀ K ψ := h0.2.1
  have hLKI : IsOpenCompactConjugateInto K KI := h0.2.2.2.1.1
  have hL2 : IsOpenCompactConjugateInto K (kpG hK 2) := principalSubgroup_isLevel hT hK 2
  have hL1 : IsOpenCompactConjugateInto K (kpG hK 1) := principalSubgroup_isLevel hT hK 1
  have hlevelTwoSubset : ∀ y ∈ kpG hK 2, y ∈ KI := fun y hy => mem_iwahori_of_mem_principalSubgroup h0 (by norm_num) hy
  have h3 : ∀ y ∈ kpG hK 2, (1 : UnitarySimilitudeGroupType B C)⁻¹ * y * 1 ∈ KI := fun y hy => by simpa using hlevelTwoSubset y hy
  have hz : (spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt (kpG hK 2) v p₁).1) ≫ Z.f (kpG hK 2) = spectrumMap₂ v.toRes := by
    rw [Category.assoc, (Z.pt (kpG hK 2) v p₁).2]
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  obtain ⟨a₁, ha₁, hza⟩ := Z.orb (kpG hK 2) KI hL2 hLKI h3 v
    (fun x hx y hy => conj_mem_principalSubgroup hK 2 ((h0.2.2.1 x).1 hx).1 hy) ⟨_, hz⟩ p (by
      show (spectrumMap₂ (IsLocalRing.residue _) ≫ (Z.pt (kpG hK 2) v p₁).1) ≫ Z.τ 1 (kpG hK 2) KI hL2 hLKI h3 = _
      rw [Category.assoc, Z.pt_τ, T.act_one]; exact hrd)
  have hr1 : Z.rd (kpG hK 2) v (T.act p a₁) = Z.rd (kpG hK 2) v p₁ := hza.symm
  obtain ⟨j, hj, hWj⟩ := hW Z 2 (kpG hK 2) v (T.act p a₁) p₁ (coe_principalSubgroup hK 2) hr1
  have he : a₁ * j ∈ KI := KI.mul_mem ha₁ (hlevelTwoSubset j hj)
  have hpe : Z.pt (kpG hK 2) v (T.act p a₁) = Z.pt (kpG hK 2) v (T.act p (a₁ * j)) :=
    (Z.pt_eq (kpG hK 2) v _ _ hL2).2 ⟨j, hj, T.act_mul _ _ _⟩
  have hrdJ2 : Z.rd (kpG hK 2) v p₁ = Z.rd (kpG hK 2) v (T.act p (a₁ * j)) := by
    rw [← hr1]; unfold ITower.rd; rw [hpe]
  have he' : g⁻¹ * (a₁ * j) * g ∈ K := hgK _ he
  have hτ : ∀ y ∈ kpG hK 2, g⁻¹ * y * g ∈ kpG hK 1 := fun y hy => conj_mem_principalSubgroup_one_of_mem_two h0 ϖ hϖ' _ g hw hg' hy
  have hPe : T.act (T.act p (a₁ * j)) g = T.act (T.act p g) (g⁻¹ * (a₁ * j) * g) := by
    rw [← T.act_mul, ← T.act_mul]; congr 1; group
  have hrdJ1 : Z.rd (kpG hK 1) v (T.act p₁ g) = Z.rd (kpG hK 1) v (T.act (T.act p g) (g⁻¹ * (a₁ * j) * g)) := by
    unfold ITower.rd
    rw [← Z.pt_τ g _ _ hL2 hL1 hτ v p₁, ← hPe, ← Z.pt_τ g _ _ hL2 hL1 hτ v (T.act p (a₁ * j)), ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ Z.τ g _ _ hL2 hL1 hτ) hrdJ2
  have hPP : T.act (T.act p g) a⁻¹ = T.act p₁ g := by rw [hpa, ← T.act_mul, mul_inv_cancel, T.act_one]
  have hWP : M.W v (T.act p g) = Submodule.span (Ew k w) {IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u} := by
    rw [M.W_act, hWu, hg']
    exact comap_span _ _ (IntegralBaseValuation.diagonalUniformizerInverse_mul_dgMat ϖ hϖ0 _) (IntegralBaseValuation.dgMat_mul_diagonalUniformizerInverse ϖ hϖ0 _) u
  have huP : ∀ i, (IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u) i =
      (if i.val < (FrobeniusReducedCount.cellIndex₂ d).val then ϖ else 1) * u i := fun i => by
    rw [IntegralBaseValuation.diagonalUniformizerInverse, mulVec_diagonal]
  have huPc : Valued.v ((IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u) (FrobeniusReducedCount.cellIndex₂ d)) = 1 := by
    rw [huP, if_neg (lt_irrefl _), one_mul, hu1]
  have huPs : ∀ i, i ≠ FrobeniusReducedCount.cellIndex₂ d →
      Valued.v ((IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u) i) ≤ WithZero.exp (-1 : ℤ) := fun i hi => by
    rw [huP, map_mul]
    by_cases h : i.val < (FrobeniusReducedCount.cellIndex₂ d).val
    · rw [if_pos h, hϖ']
      calc _ ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul' le_rfl (hIV i)
        _ = _ := mul_one _
    · rw [if_neg h, map_one, one_mul]
      have hci : FrobeniusReducedCount.cellIndex₂ d < i := by
        rw [Fin.lt_def]; have : i.val ≠ (FrobeniusReducedCount.cellIndex₂ d).val := fun e => hi (Fin.ext e); omega
      exact IntegralBaseValuation.le_exp_neg_one (hlt i hci)
  obtain ⟨κ, hκ, hκW⟩ := UnitarySimilitudeShimura.B1.exists_k (M.W v (T.act p g)) (M.W_ne v _)
  obtain ⟨r₀, hr₀w, hr₀⟩ := h0.2.2.2.2 κ
  have hr₀i : cw ψ r₀⁻¹ = (κ⁻¹ : GL (Fin N) (Ew k w)).val := by
    calc cw ψ r₀⁻¹ = cw ψ r₀⁻¹ * (κ.val * (κ⁻¹).val) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = _ := by rw [← mul_assoc, ← hr₀, IntegralBaseValuation.localComponent_inv_mul, one_mul]
  have hr₀K : r₀ ∈ K := hK.2.1 r₀ hr₀w (by rw [hr₀]; exact hκ.1) (by rw [hr₀i]; exact hκ.2)
  rw [hWP, Submodule.mem_span_singleton] at hκW
  obtain ⟨t, ht⟩ := hκW
  have hcol : ∀ i, κ.val i 0 = t * (IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u) i := fun i => by
    have h1 : (κ.val *ᵥ Pi.single 0 1) i = κ.val i 0 := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← h1, ← ht, Pi.smul_apply, smul_eq_mul]
  have ht1 : Valued.v t ≤ 1 := by
    have := hκ.1 (FrobeniusReducedCount.cellIndex₂ d) 0
    rwa [hcol, map_mul, huPc, mul_one] at this
  have hcolS : ∀ i, i ≠ FrobeniusReducedCount.cellIndex₂ d → Valued.v (κ.val i 0) ≤ WithZero.exp (-1 : ℤ) := fun i hi => by
    rw [hcol, map_mul]
    calc _ ≤ 1 * WithZero.exp (-1 : ℤ) := mul_le_mul' ht1 (huPs i hi)
      _ = _ := one_mul _
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h1 : κ.val *ᵥ Pi.single 0 1 = 0 := by rw [← ht, zero_smul]
    have h2 := congrArg (fun x => (κ⁻¹).val *ᵥ x) h1
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    exact absurd (congrFun h2 0) (by simp)
  have hWQ : M.W v (T.act (T.act p g) r₀) = Submodule.span (Ew k w) {Pi.single 0 1} := by
    rw [M.W_act, hWP, hr₀, comap_span _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])]
    have e1 : IntegralBaseValuation.diagonalUniformizerInverse ϖ N (FrobeniusReducedCount.cellIndex₂ d).val *ᵥ u = t⁻¹ • (κ.val *ᵥ Pi.single 0 1) := by
      rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero ht0)) _
  have hr₁K : (g⁻¹ * (a₁ * j) * g)⁻¹ * r₀ ∈ K := K.mul_mem (K.inv_mem he') hr₀K
  have hWj' : M.W v p₁ = M.W v (T.act p (a₁ * j)) := by rw [hWj, T.act_mul]
  have hWP₁ : M.W v (T.act p₁ g) = M.W v (T.act (T.act p g) (g⁻¹ * (a₁ * j) * g)) := by
    rw [M.W_act, hWj', ← M.W_act, hPe]
  have hWQ₁ : M.W v (T.act (T.act p₁ g) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀)) = M.W v (T.act (T.act p g) r₀) := by
    rw [M.W_act, hWP₁, ← M.W_act, ← T.act_mul,
      show g⁻¹ * (a₁ * j) * g * ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀) = r₀ by group]
  have hτr : ∀ y ∈ kpG hK 1, ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀)⁻¹ * y * ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀) ∈ kpG hK 1 :=
    fun y hy => by
      have := conj_mem_principalSubgroup hK 1 (K.inv_mem hr₁K) hy
      rwa [inv_inv] at this
  have hQe : T.act (T.act p g) r₀ =
      T.act (T.act (T.act p g) (g⁻¹ * (a₁ * j) * g)) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀) := by
    rw [← T.act_mul (T.act p g)]; congr 1; group
  have hrdQ : Z.rd (kpG hK 1) v (T.act (T.act p₁ g) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀)) =
      Z.rd (kpG hK 1) v (T.act (T.act p g) r₀) := by
    rw [hQe]; unfold ITower.rd
    rw [← Z.pt_τ _ _ _ hL1 hL1 hτr v (T.act p₁ g), ← Z.pt_τ _ _ _ hL1 hL1 hτr v, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ Z.τ _ _ _ hL1 hL1 hτr) hrdJ1
  have hIgQ : M.Ig v (T.act (T.act p g) r₀) (T.act (T.act p g) r₀) := by
    have := M.ig_N v _ 1 hWQ inN_one'; rwa [T.act_one] at this
  have hIgQ₁ : M.Ig v (T.act (T.act p₁ g) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀))
      (T.act (T.act p₁ g) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀)) := by
    have := M.ig_N v _ 1 (hWQ₁.trans hWQ) inN_one'; rwa [T.act_one] at this
  obtain ⟨b, hbK, hbP, hbL, hIg⟩ := hX Z 1 0 (kpG hK 1) v _ _ 1 1 (RingHom.id _) (coe_principalSubgroup hK 1) hIgQ hIgQ₁
    (fun x => by simp) (by rw [hrdQ]; simp [spectrumMap₂]) concentratedAt_one
    (fun i j hij => by simp [IntegralBaseValuation.localComponent_one, Matrix.one_apply_ne hij]) (fun i _ => by simp [IntegralBaseValuation.localComponent_one])
    (by simp [IntegralBaseValuation.localComponent_one]) isCz_one_pow_zero
  rw [mul_one, T.act_one] at hIg
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = b⁻¹ * (r₀⁻¹ * a⁻¹ * (g⁻¹ * (a₁ * j) * g)⁻¹ * r₀) := ⟨_, rfl⟩
  have hQ₁ : T.act (T.act p₁ g) ((g⁻¹ * (a₁ * j) * g)⁻¹ * r₀) = T.act (T.act (T.act (T.act p g) r₀) b) kk := by
    rw [← hPP, hkk]; simp only [← T.act_mul]; congr 1; group
  have hkK : kk ∈ K := by
    rw [hkk]
    exact K.mul_mem (K.inv_mem hbK) (K.mul_mem (K.mul_mem (K.mul_mem (K.inv_mem hr₀K) (K.inv_mem haK))
      (K.inv_mem he')) hr₀K)
  rw [hQ₁] at hIg
  obtain ⟨hkP, -, hkI, -⟩ := M.ig_free v _ _ hkK hIg
  have hYr : ∀ l m, l ≠ 0 → Valued.v ((cw ψ b * cw ψ kk - 1) l m) ≤ WithZero.exp (-1 : ℤ) := by
    intro l m hl
    rw [Matrix.sub_apply, Matrix.mul_apply]
    by_cases hm : m = 0
    · subst hm
      have hs0 : ∑ n, cw ψ b l n * cw ψ kk n 0 = 0 := Finset.sum_eq_zero fun n _ => by
        by_cases hn : n = 0
        · subst hn; rw [hbP l hl, zero_mul]
        · rw [hkP n hn, mul_zero]
      rw [hs0, Matrix.one_apply_ne hl, sub_zero, map_zero]; exact zero_le
    · have hs1 : ∑ n, cw ψ b l n * cw ψ kk n m = cw ψ b l m := by
        rw [Finset.sum_eq_single m (fun n _ hnm => ?_) (fun h => absurd (Finset.mem_univ m) h)]
        · rw [hkI m m hm hm, if_pos rfl, mul_one]
        · by_cases hn : n = 0
          · subst hn; rw [hbP l hl, zero_mul]
          · rw [hkI n m hn hm, if_neg hnm, mul_zero]
      rw [hs1]
      have := hbL l m hl hm
      rw [Matrix.sub_apply] at this
      exact this.trans_eq (by simp)
  have hzr : SmallOffRow (FrobeniusReducedCount.cellIndex₂ d) (cw ψ (r₀ * (b * kk) * r₀⁻¹) - 1) := by
    rw [IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, IntegralBaseValuation.localComponent_mul, hr₀, hr₀i]
    exact smallOffRow_conj_sub_one (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hκ.1 hκ.2 hcolS
      (IntegralBaseValuation.intMat_mul (hK.1 b hbK) (hK.1 _ hkK)) hYr
  have hzK : r₀ * (b * kk) * r₀⁻¹ ∈ K := K.mul_mem (K.mul_mem hr₀K (K.mul_mem hbK hkK)) (K.inv_mem hr₀K)
  have hgz := conj_mem_iwahori_of_smallOffRow h0 hϖ' (FrobeniusReducedCount.cellIndex₂ d) g hw hg' hzK hzr
  refine ⟨g * a * g⁻¹, ?_, ?_⟩
  · have e : g * a * g⁻¹ = (g * (r₀ * (b * kk) * r₀⁻¹) * g⁻¹ * (a₁ * j))⁻¹ := by rw [hkk]; group
    rw [e]; exact KI.inv_mem (KI.mul_mem hgz he)
  · calc p = T.act (T.act p g) g⁻¹ := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
      _ = T.act (T.act (T.act p₁ g) a) g⁻¹ := by rw [hpa]
      _ = T.act p₁ (g * a * g⁻¹) := by rw [← T.act_mul, ← T.act_mul, mul_assoc]
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix NearbyCycles
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

theorem finiteEtale_baseChange_congr {R A : Type} [CommRing R] [CommRing A] {Y X : SmallScheme₃} {f : X ⟶ Sp R} {f' : Y ⟶ Sp R} (q : Y ⟶ X)
    (φ : R →+* A) (h : q ≫ f = f') (hq : IsFiniteEtale (bcMap (f := f') (f' := f) φ q h)) :
    IsFiniteEtale (bcMap (f := q ≫ f) (f' := f) φ q rfl) := by
  subst h
  exact hq

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem level_over_self {KI : Subgroup (UnitarySimilitudeGroupType B C)} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ) : IsOpenCompactConjugateInto K K :=
  ⟨(T.small_isOpen_isCompact _ h0.1).1, (T.small_isOpen_isCompact _ h0.1).2, 1, fun a ha => by simpa using ha⟩

theorem tower_model_smoothOfRelativeDimension (Z : ITower M) : SmoothOfRelativeDimension (N - 1) (Z.f K) := by
  have := M.sp.1
  have h : SmoothOfRelativeDimension (0 + (N - 1)) (Z.e.hom ≫ M.f) := inferInstance
  rw [Z.e_over, zero_add] at h
  exact h

theorem unique_lift_of_reduction_eq (Z : ITower M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (D : TorsionValuationDeterminantData M) (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (d : Fin (N - 1) → ℕ) (p : T.Pt)
    (hp : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j) :
    ∃ g : UnitarySimilitudeGroupType B C, (∀ a ∈ KI, g⁻¹ * a * g ∈ K) ∧ ∀ p₁ : T.Pt, (∃ a ∈ K, T.act p g = T.act (T.act p₁ g) a) →
      Z.rd KI v p₁ = Z.rd KI v p → ∃ a ∈ KI, p = T.act p₁ a :=
  unique_lift_of_reduction_eq_of_matching Z D h0 hX hW d p hp

theorem integralPoint_lift_unique_of_cell {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {D : TorsionValuationDeterminantData M} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hD : DegF D b Δ) (d : Fin (N - 1) → ℕ) (hd : ∀ j, d j ≤ 1) (y' : b.X.Pt)
    (hy' : ∀ j, Δ.deg j y' = d j) : ∃ (g : UnitarySimilitudeGroupType B C) (h₃ : ∀ a ∈ KI, g⁻¹ * a * g ∈ K),
      ∀ y₁ : Sp (ClosureValuationRing v.P) ⟶ Z.Z KI, y₁ ≫ Z.f KI = spectrumMap₂ v.toO →
        y₁ ≫ Z.τ g KI K h0.2.2.2.1.1 (level_over_self h0) h₃ = y'.1 ≫ b.e ≫ Z.τ g KI K h0.2.2.2.1.1 (level_over_self h0) h₃ →
        spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ y₁ = spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ y'.1 ≫ b.e →
        y₁ = y'.1 ≫ b.e := by
  have h₁ : IsOpenCompactConjugateInto K KI := h0.2.2.2.1.1
  obtain ⟨p, rfl⟩ := b.ptI_surj y'
  have hp : ∀ j : Fin (N - 1), ∑ᶠ x ∈ TorsionFlagSubgroup k w N (j.val + 1), D.val v p x = d j := fun j => by
    rw [← hD j p, hy' j]
  obtain ⟨g, h₃, hu⟩ := unique_lift_of_reduction_eq Z D h0 hX hW d p hp
  refine ⟨g, h₃, fun y₁ hf e₁ e₂ => ?_⟩
  have hpe := b.ptI_e p
  rw [← Category.assoc (b.ptI p).1, hpe] at e₁
  rw [hpe] at e₂ ⊢
  obtain ⟨p₁, hp₁⟩ := Z.pt_surj KI v h₁ ⟨y₁, hf⟩
  have hy₁ : y₁ = (Z.pt KI v p₁).1 := by rw [hp₁]
  rw [hy₁] at e₁ e₂ ⊢
  rw [Z.pt_τ, Z.pt_τ] at e₁
  obtain ⟨a, ha, hpa⟩ := (Z.pt_eq K v _ _ (level_over_self h0)).mp (Subtype.ext e₁)
  obtain ⟨a', ha', hpa'⟩ := hu p₁ ⟨a, ha, hpa⟩ e₂
  rw [(Z.pt_eq KI v p₁ p h₁).mpr ⟨a', ha', hpa'⟩]
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix EtaleCohomologyTheory NearbyCycles
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

theorem max_ne_bot {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) :
    IsLocalRing.maximalIdeal O ≠ ⊥ := by
  have := Trait.dom (O := O) (K := K)
  obtain ⟨a, ha, h1⟩ := ν.sur 1 zero_le_one
  intro hm
  have hu : IsUnit a := by
    by_contra hn
    have : a ∈ IsLocalRing.maximalIdeal O := hn
    rw [hm] at this
    exact ha this
  have h0 : ν.v 1 = 0 := by
    have := ν.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linarith
  have := (ν.dvd a 1 ha one_ne_zero).mp (isUnit_iff_dvd_one.mp hu)
  rw [h0] at this
  push_cast at h1
  linarith

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem exists_smooth_nhd_of_attained_cell {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {D : TorsionValuationDeterminantData M} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (het : EtOne) (hic : IntCrit) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hD : DegF D b Δ) (d : Fin (N - 1) → ℕ) (hd : ∀ j, d j ≤ 1) (y' : b.X.Pt)
    (hy' : ∀ j, Δ.deg j y' = d j) : ∃ W : (Z.Z KI).Opens, SmoothOfRelativeDimension (N - 1) (W.ι ≫ Z.f KI) ∧
      b.e.base y'.red.pt ∈ W := by
  obtain ⟨g, h₃, hu⟩ := integralPoint_lift_unique_of_cell h0 hX hW b ν Δ hD d hd y' hy'
  have h₁ : IsOpenCompactConjugateInto K KI := h0.2.2.2.1.1
  let q := Z.τ g KI K h₁ (level_over_self h0) h₃
  have hsm := tower_model_smoothOfRelativeDimension Z
  have hy0 : y'.1 ≫ b.e ≫ Z.f KI = UnitarySimilitudeShimura.spectrumMap₂ v.toO := by
    rw [b.e_isPullback.w, ← Category.assoc, show y'.1 ≫ b.X.f = 𝟙 _ from y'.2, Category.id_comp]
  let y : Pts (q ≫ Z.f K) v.toO := ⟨y'.1 ≫ b.e, by rw [Z.τ_over]; exact hy0⟩
  have hz : UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ y'.1 ≫ b.e ≫ Z.f KI = UnitarySimilitudeShimura.spectrumMap₂ v.toRes := by
    rw [hy0]
    simp only [Over.toRes, UnitarySimilitudeShimura.spectrumMap₂, Spec.map_comp, CommRingCat.ofHom_comp]
  let z : Pts (q ≫ Z.f K) v.toRes := ⟨UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue _) ≫ y'.1 ≫ b.e, by
    rw [Z.τ_over]; simpa only [Category.assoc] using hz⟩
  have hfl : Flat (q ≫ Z.f K) := by rw [Z.τ_over]; exact Z.flat KI h₁
  have hfe := finiteEtale_baseChange_congr q (LocalizedIntegers.toK w) (Z.τ_over g KI K h₁ (level_over_self h0) h₃) (Z.transition_finiteEtale g KI K h₁ (level_over_self h0) h₃)
  obtain ⟨V, hV, hVe⟩ := het k w v (Z.Z KI) (Z.Z K) (Z.f K) q z y hsm.smooth (Z.τ_fin g KI K h₁ (level_over_self h0) h₃) hfl
    hfe rfl fun y₁ e₁ e₂ => Subtype.ext (hu y₁.1 (by rw [← Z.τ_over g KI K h₁ (level_over_self h0) h₃]; exact y₁.2) e₁ e₂)
  refine ⟨V, ?_, ?_⟩
  · have : Etale (V.ι ≫ q) := hVe
    have h2 : SmoothOfRelativeDimension (0 + (N - 1)) ((V.ι ≫ q) ≫ Z.f K) := inferInstance
    rw [Category.assoc, Z.τ_over, zero_add] at h2
    exact h2
  · exact hV (Set.mem_univ _)

theorem exists_special_cell_of_attained_degree {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {D : TorsionValuationDeterminantData M} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (het : EtOne) (hic : IntCrit) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hD : DegF D b Δ) (hFZ : IsPulledBackFromIwahoriModel b Δ) (d : Fin (N - 1) → ℕ)
    (hd : ∀ j, d j ≤ 1) : ∃ V : b.X.M.Opens, SmoothOfRelativeDimension (N - 1) (V.ι ≫ b.X.f) ∧
      (∀ y : b.X.Pt, (∀ j, Δ.deg j y = d j) → y.red.pt ∈ V) ∧
      ∀ a j (t : ClosureValuationRing v.P), t ≠ 0 → ν.v t = d j →
        Associated (rsF (inf_le_left : Δ.U a ⊓ V ≤ _) (Δ.δ a j)) (b.X.cst _ t) := by
  let P : b.X.Pt → Prop := fun y => ∀ j, Δ.deg j y = d j
  have hZ : ∀ y' : {y' : b.X.Pt // P y'}, ∃ W : (Z.Z KI).Opens,
      SmoothOfRelativeDimension (N - 1) (W.ι ≫ Z.f KI) ∧ b.e.base y'.1.red.pt ∈ W :=
    fun y' => exists_smooth_nhd_of_attained_cell h0 het hic hX hW b ν Δ hD d hd y'.1 y'.2
  choose W hW hmW using hZ
  let V₀ : b.X.M.Opens := ⨆ y' : {y' : b.X.Pt // P y'}, b.e ⁻¹ᵁ W y'
  have sm0 : SmoothOfRelativeDimension (N - 1) (V₀.ι ≫ b.X.f) :=
    smoothOfRelativeDimension_iSup b.X.f (N - 1) _ fun y' => smoothOfRelativeDimension_preimage b.e_isPullback (N - 1) (W y') (hW y')
  have hle : ∀ y', b.e ⁻¹ᵁ W y' ≤ V₀ := fun y' => le_iSup (fun y' => b.e ⁻¹ᵁ W y') y'
  have mem0 : ∀ y' : b.X.Pt, P y' → y'.red.pt ∈ V₀ := fun y' hP => hle ⟨y', hP⟩ (hmW ⟨y', hP⟩)
  refine exists_cell_of_smooth_open b.X Δ (N - 1) d V₀ sm0 mem0 ?_
  intro y' hP a j t hU hass
  obtain ⟨Vz, δ₀, hUV, hδ⟩ := hFZ a
  obtain ⟨c, hc, hdz⟩ := (hδ j).2
  rw [(hδ j).1] at hass ⊢
  obtain ⟨W', h, hx, hA⟩ := local_content_pullback_associated b (N - 1) (W ⟨y', hP⟩) (hW ⟨y', hP⟩) hUV (δ₀ j) c hc hdz y' hU (hmW ⟨y', hP⟩) t hass
  exact ⟨W', h.trans (inf_le_inf_left _ (hle _)), hx, hA⟩

theorem exists_cell_of_attained_degree {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {D : TorsionValuationDeterminantData M} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (het : EtOne) (hic : IntCrit) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hD : DegF D b Δ) (hFZ : IsPulledBackFromIwahoriModel b Δ) (d : Fin (N - 1) → ℕ)
    (hd : ∀ j, d j ≤ 1) : ∃ Y : b.X.M.Opens, Δ.Lim (N - 1) d Y := by
  obtain ⟨V, smV, memV, assV⟩ := exists_special_cell_of_attained_degree h0 het hic hX hW b ν Δ hD hFZ d hd
  have memV' : ∀ y : b.X.Pt, y.red.pt ∈ V ↔ ∀ j, Δ.deg j y = d j :=
    fun y => ⟨fun h j => deg_eq_of_associated_const b.X Δ d V assV y h j, memV y⟩
  exact ⟨V ⊔ genericFibreOpen b.X, lim_sup b.X Δ (N - 1) d V b.sm (max_ne_bot (K := Qb) ν) smV memV' assV⟩

theorem exists_cell_of_degree_vector {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} {D : TorsionValuationDeterminantData M} (h0 : IsStandardIwahoriSetup E₀ T K KI ψ)
    (het : EtOne) (hic : IntCrit) (hX : ReductionFrobeniusMatching E₀ M) (hW : ReductionConnectedLineMatching M) (b : IwahoriBase Z KI v) (ν : NearbyCycles.TraitValuation (ClosureValuationRing v.P))
    (Δ : NearbyCycles.DegreeFunctions ν b.X (Fin (N - 1))) (hD : DegF D b Δ) (hFZ : IsPulledBackFromIwahoriModel b Δ) (d : Fin (N - 1) → ℕ)
    (hd : ∀ j, d j ≤ 1) : ∃ Y : b.X.M.Opens, Δ.Lim (N - 1) d Y := by
  by_cases h : ∃ y : b.X.Pt, ∀ j, Δ.deg j y = d j
  · exact exists_cell_of_attained_degree h0 het hic hX hW b ν Δ hD hFZ d hd
  · exact ⟨genericFibreOpen b.X, lim_gen b.X Δ (N - 1) d b.sm (max_ne_bot (K := Qb) ν) fun y hy => h ⟨y, hy⟩⟩
end IwahoriModel.DegreeCellExistence
end
end
