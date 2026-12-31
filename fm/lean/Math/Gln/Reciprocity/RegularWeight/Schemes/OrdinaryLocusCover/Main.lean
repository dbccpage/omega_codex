import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ZariskiMainChart
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.CuspInstances
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.LocalisedLattice
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdaptedCorrespondence
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GaloisCovers
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Main
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.PolynomialDivisibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.ProductsOfForms
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.BoundedHolomorphicLimits
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.SchwarzPick
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.QuasiAffineCharts
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdelicToComplexMatrices
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.AxisLineCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.ChartDifferential
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.BorelElements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.UnramifiedCMField
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.LiftToCover
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.DescentToInvariants
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.ContractionFiniteAlgebra
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.IntegralClosure
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.RelativeNormalisation
import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.ProjectivityAndDimension
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev rho jp In_jp_of_isAffineOpen eval_pointOfRingHom complexPointsOver_ext_of_ev_eq ev_of ev_res rho_res in_basicOpen fromSpec_f)
noncomputable section
namespace UnitaryCusps.Cdx
variable [IwahoriModel.Rank]
open UniformisedCompactification (CharactersAndPoints pointEvalRingHom pointEvalRingHom_apply restrictSection₂ sectionsStructureHom)

theorem fin_chars {A₀ A : Type} [CommRing A₀] [CommRing A] (φ : A₀ →+* A) (hf : φ.Finite) (χ₀ : A₀ →+* ℂ) :
    {ρ : A →+* ℂ | ρ.comp φ = χ₀}.Finite := by
  let _ := φ.toAlgebra
  have : Module.Finite A₀ A := hf
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule A₀ A).FG)
  have hint : ∀ a : A, ∃ p : Polynomial A₀, p.Monic ∧ Polynomial.eval₂ φ a p = 0 :=
    fun a => (Algebra.IsIntegral.isIntegral a : IsIntegral A₀ a)
  choose p hp1 hp2 using hint
  have hroot : ∀ ρ : A →+* ℂ, ρ.comp φ = χ₀ → ∀ a, ρ a ∈ ((p a).map χ₀).rootSet ℂ := by
    intro ρ h a
    rw [Polynomial.mem_rootSet]
    refine ⟨((hp1 a).map _).ne_zero, ?_⟩
    have := congrArg ρ (hp2 a)
    rw [Polynomial.hom_eval₂, map_zero, h] at this
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have hfin : (Set.pi Set.univ fun a : S => ((p a).map χ₀).rootSet ℂ).Finite :=
    Set.Finite.pi fun a => Polynomial.rootSet_finite _ _
  refine Set.Finite.of_injOn (f := fun ρ (a : S) => ρ a.1) ?_ ?_ hfin
  · intro ρ h a _
    exact hroot ρ h a
  · intro ρ h ρ' h' e
    ext a
    have ha : a ∈ Submodule.span A₀ (S : Set A) := by rw [hS]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx => exact congrFun e ⟨x, hx⟩
    | zero => simp
    | add x y _ _ h1 h2 => simp [h1, h2]
    | smul c x _ h1 =>
      have e1 : ρ (algebraMap A₀ A c) = χ₀ c := by rw [← show ρ.comp φ = χ₀ from h]; rfl
      have e2 : ρ' (algebraMap A₀ A c) = χ₀ c := by rw [← show ρ'.comp φ = χ₀ from h']; rfl
      rw [Algebra.smul_def, map_mul, map_mul, h1, e1, e2]

theorem eps_ex {e : ℕ} {η : MvPolynomial (Fin (e + 1)) ℂ} (mon : (MvPolynomial.finSuccEquiv ℂ e η).Monic)
    (c : Fin (e + 1) → ℂ) : ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε →
      MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0 := by
  let p : Polynomial ℂ := (MvPolynomial.finSuccEquiv ℂ e η).map (MvPolynomial.eval (Fin.tail c))
  have hp : p.Monic := mon.map _
  have hev : ∀ s, MvPolynomial.eval (c + Pi.single 0 s) η = p.eval (c 0 + s) := by
    intro s
    have : c + Pi.single 0 s = Fin.cons (c 0 + s) (Fin.tail c) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.tail]
    rw [this, MvPolynomial.eval_eq_eval_mv_eval']
  have hfin : {s : ℂ | s ≠ 0 ∧ p.eval (c 0 + s) = 0}.Finite := by
    refine ((p.roots.toFinset.finite_toSet).image (fun w => w - c 0)).subset ?_
    rintro s ⟨-, h⟩
    refine ⟨c 0 + s, ?_, by simp⟩
    simpa [hp.ne_zero] using h
  have hmem : {s : ℂ | s ≠ 0 ∧ p.eval (c 0 + s) = 0}ᶜ ∈ 𝓝 (0 : ℂ) :=
    hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨ε, hε, fun s hs hlt h0 => hb (by simpa using hlt) ⟨hs, ?_⟩⟩
  rw [← hev]; exact h0

theorem log_ex {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : s ≠ 0) (hlt : ‖s‖ < ε) :
    ∃ v : ℂ, 0 < v.im ∧ |v.re| ≤ 1 ∧ s = ε * Complex.exp (2 * Real.pi * Complex.I * v) ∧
      ‖s‖ = ε * Real.exp (-(2 * Real.pi) * v.im) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hq : s / ε ≠ 0 := div_ne_zero hs hε'
  set w := Complex.log (s / ε) with hw
  have hpi := Real.pi_pos
  have hnorm : ‖s / ε‖ = ‖s‖ / ε := by simp [abs_of_pos hε]
  have hre : w.re < 0 := by
    rw [hw, Complex.log_re, hnorm]
    exact Real.log_neg (div_pos (norm_pos_iff.2 hs) hε) ((div_lt_one hε).2 hlt)
  let v : ℂ := ⟨w.im / (2 * Real.pi), -w.re / (2 * Real.pi)⟩
  have hv : 2 * Real.pi * Complex.I * v = w := by
    apply Complex.ext
    · simp [v]; field_simp
    · simp [v]; field_simp
  have hexp : s = ε * Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [hv, hw, Complex.exp_log hq]; field_simp
  refine ⟨v, div_pos (by linarith) (by linarith), ?_, hexp, ?_⟩
  · have h1 : |w.im| ≤ Real.pi := by rw [hw, Complex.log_im]; exact Complex.abs_arg_le_pi _
    show |w.im / (2 * Real.pi)| ≤ 1
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * Real.pi), div_le_one (by linarith)]
    linarith
  · have e1 : -(2 * Real.pi) * v.im = w.re := by
      show -(2 * Real.pi) * (-w.re / (2 * Real.pi)) = w.re
      field_simp
    rw [e1, hw, Complex.log_re, hnorm, Real.exp_log (div_pos (norm_pos_iff.2 hs) hε)]
    field_simp

section pts
variable {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ} [LocallyOfFiniteType f]

theorem arc_map {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) {T : Type} [CommRing T]
    [Algebra ℂ T] (lam : Γ(Y, U) →+* T) (hc : ∀ c, lam (sectionsStructureHom f U c) = algebraMap ℂ T c) (hg : IsUnit (lam g)) :
    ∃ yT : Sp T ⟶ Y, yT ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) ∧ ∀ χ : T →ₐ[ℂ] ℂ, ∃ p : ComplexPointsOver f,
      p.1 = specMapOfRingHom₂ χ.toRingHom ≫ yT ∧ In p (Y.basicOpen g) ∧ ∀ t, ev U t p = χ (lam t) := by
  have := isLocalization_basicOpen_of_qcqs (UniformisedCompactification.Ctx.open_compact f U) (UniformisedCompactification.Ctx.opens_isQuasiSeparated f U) g
  let σ : Γ(Y, Y.basicOpen g) →+* T := IsLocalization.Away.lift g hg
  have hσ : ∀ x, σ (restrictSection₂ (Y.basicOpen_le g) x) = lam x := fun x => IsLocalization.Away.lift_eq g hg x
  have hσc : ∀ c, σ (rho f _ c) = algebraMap ℂ T c := fun c => by
    rw [← rho_res (Y.basicOpen_le g) c]; exact (hσ _).trans (hc c)
  refine ⟨Spec.map (CommRingCat.ofHom σ) ≫ hW.fromSpec, ?_, fun χ => ?_⟩
  · rw [Category.assoc, fromSpec_f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hσc
  · let σ' : Γ(Y, Y.basicOpen g) →+* ℂ := χ.toRingHom.comp σ
    have hc' : ∀ c, σ' (rho f _ c) = c := fun c => by
      show χ (σ _) = c
      rw [hσc]; exact χ.commutes c
    refine ⟨jp hW σ' hc', ?_, In_jp_of_isAffineOpen hW σ' hc', fun t => ?_⟩
    · show Spec.map (CommRingCat.ofHom σ') ≫ hW.fromSpec = _
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    · have hin := In_jp_of_isAffineOpen hW σ' hc'
      have hU : In (jp hW σ' hc') U := hin.mono (Y.basicOpen_le _)
      rw [← ev_res (Y.basicOpen_le g) t hin, eval_pointOfRingHom hW σ' hc']
      show χ (σ _) = _
      rw [show σ _ = lam t from hσ t]

theorem char_pt (hP : CharactersAndPoints) {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) (χ : Γ(Y, U) →+* ℂ)
    (hχ : ∀ c, χ (sectionsStructureHom f U c) = c) (hg : χ g ≠ 0) : ∃ p : ComplexPointsOver f, In p U ∧ ∀ t, ev U t p = χ t := by
  let _ := (sectionsStructureHom f U).toAlgebra
  let χa : Γ(Y, U) →ₐ[ℂ] ℂ := { toRingHom := χ, commutes' := hχ }
  obtain ⟨y, hyU, hyo, hyv⟩ := (hP Y f U).2.1 ⊤ ⟨g, trivial⟩ (χa.comp (⊤ : Subalgebra ℂ Γ(Y, U)).val) hW
    (fun y => ⟨0, trivial⟩) hg
  refine ⟨⟨y, hyo⟩, hyU, fun t => ?_⟩
  rw [ev_of t (y := ⟨y, hyo⟩) hyU]
  exact hyv ⟨t, trivial⟩

theorem point_eq_of_forall_eval_eq (hP : CharactersAndPoints) {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g)) {p p' : ComplexPointsOver f}
    (h : In p (Y.basicOpen g)) (h' : In p' (Y.basicOpen g)) (H : ∀ t : Γ(Y, U), ev U t p = ev U t p') : p = p' := by
  refine complexPointsOver_ext_of_ev_eq hW h h' fun b => ?_
  obtain ⟨K, t', e⟩ := ((hP Y f U).2.2.1 g _ (Y.basicOpen_le g) rfl).2.1 b
  have key : ∀ q : ComplexPointsOver f, In q (Y.basicOpen g) → ev U t' q = ev U g q ^ K * ev _ b q := fun q hq => by
    have hU := hq.mono (Y.basicOpen_le g)
    have := congrArg (fun u => ev _ u q) e
    beta_reduce at this
    rwa [ev_res _ _ hq, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hq, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_pow _ _ hq, ev_res _ _ hq] at this
  have hne := (in_basicOpen g (h.mono (Y.basicOpen_le g))).1 h
  have e1 := key p h
  rw [H t', key p' h', H g] at e1
  exact (mul_left_cancel₀ (pow_ne_zero K (by rw [← H g]; exact hne)) e1).symm

end pts

theorem aff_pre {Y' Y : SmallScheme₂} (q : Y' ⟶ Y) [IsAffineHom q] {U : Y.Opens} (g : Γ(Y, U))
    (hW : IsAffineOpen (Y.basicOpen g)) : Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g) = q ⁻¹ᵁ Y.basicOpen g ∧
      IsAffineOpen (Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g)) := by
  have e : Y'.basicOpen (q.appLE U (q ⁻¹ᵁ U) le_rfl g) = q ⁻¹ᵁ Y.basicOpen g := by
    rw [Scheme.basicOpen_appLE]
    exact inf_eq_right.2 (q.preimage_mono (Y.basicOpen_le g))
  exact ⟨e, e ▸ hW.preimage q⟩

theorem fib_fin {Y' Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {f' : Y' ⟶ Sp ℂ} (q : Y' ⟶ Y) [IsFinite q] {W : Y.Opens}
    (hW : IsAffineOpen W) (p₀ : ComplexPointsOver f) (h0 : In p₀ W) : {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1}.Finite := by
  have hW' : IsAffineOpen (q ⁻¹ᵁ W) := hW.preimage q
  have h0' : ⊤ ≤ p₀.1 ⁻¹ᵁ W := h0
  have hfin : (q.app W).hom.Finite := IsFinite.finite_app q W hW
  have hin : ∀ p : ComplexPointsOver f', p.1 ≫ q = p₀.1 → ⊤ ≤ p.1 ⁻¹ᵁ (q ⁻¹ᵁ W) := fun p e => by
    have : ⊤ ≤ (p.1 ≫ q) ⁻¹ᵁ W := by rw [e]; exact h0
    simpa only [Scheme.Hom.comp_preimage] using this
  have hc : ∀ (p : ComplexPointsOver f') (e : p.1 ≫ q = p₀.1),
      (pointEvalRingHom p.1 _ (hin p e)).comp (q.app W).hom = pointEvalRingHom p₀.1 W h0' := fun p e => by
    ext t
    show pointEvalRingHom p.1 _ _ (q.app W t) = pointEvalRingHom p₀.1 W h0' t
    rw [pointEvalRingHom_apply, pointEvalRingHom_apply, Scheme.Hom.app_eq_appLE, UniformisedCompactification.Cfx.evalAt_appLE q le_rfl p.1 (hin p e) (by rw [e]; exact h0') t]
    exact UniformisedCompactification.Cfx.ev_congr e _ _ t
  have := (fin_chars _ hfin (pointEvalRingHom p₀.1 W h0')).to_subtype
  let J : {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1} → {ρ : Γ(Y', q ⁻¹ᵁ W) →+* ℂ | ρ.comp (q.app W).hom = pointEvalRingHom p₀.1 W h0'} :=
    fun p => ⟨pointEvalRingHom p.1.1 _ (hin p.1 p.2), hc p.1 p.2⟩
  have hJ : Function.Injective J := fun p p' e => by
    apply Subtype.ext
    refine complexPointsOver_ext_of_ev_eq hW' (hin p.1 p.2) (hin p'.1 p'.2) fun b => ?_
    rw [ev_of b (hin p.1 p.2), ev_of b (hin p'.1 p'.2)]
    exact congrArg (fun ρ : Γ(Y', q ⁻¹ᵁ W) →+* ℂ => ρ b) (congrArg Subtype.val e)
  have := Finite.of_injective J hJ
  exact Set.toFinite _
end UnitaryCusps.Cdx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps.Cdx
variable [IwahoriModel.Rank]
open UniformisedCompactification (IsRat LocalSectionFamily₂ SectionsOfCocyclePowers)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem act_mul (a b : GL BlockIndex₅ F) (Z : InfiniteFrame F) : actF (a * b).val Z = actF a.val (actF b.val Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

theorem act_one (Z : InfiniteFrame F) : actF (1 : GL BlockIndex₅ F).val Z = Z := by
  funext w
  simp [actF]

theorem act_chg (a : GL BlockIndex₅ F) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : actF a.val (changeFrame₂ Z h) = changeFrame₂ (actF a.val Z) h := by
  funext w
  simp [actF, changeFrame₂, Matrix.mul_assoc]

theorem act_inv (a : GL BlockIndex₅ F) (Z : InfiniteFrame F) : actF a⁻¹.val (actF a.val Z) = Z := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem chg_inv {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0) (Z : InfiniteFrame F) : changeFrame₂ (changeFrame₂ Z h) (fun w => (h w)⁻¹) = Z := by
  funext w
  have h1 : (h w).det ≠ 0 := Finset.prod_ne_zero_iff.1 hh w (Finset.mem_univ _)
  simp only [changeFrame₂]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h1), Matrix.mul_one]

section coset
variable {X Y Y' : SmallScheme₂} {f : Y ⟶ Sp ℂ} {f' : Y' ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {a' : Y' ⟶ X}

theorem pi_act (hN : StandardSequenceProperties) (u : Unif F f ω a) {j : u.J} {Z : InfiniteFrame F} (hZ : IsNeg Z) {γ : GL BlockIndex₅ F} (hγ : γ ∈ u.Γ j) :
    u.π j (actF γ.val Z) = u.π j Z :=
  PrimeAvoidanceOnCover.pi_frame u hZ ((hN F).2.1 Z γ ((u.ari j).uni γ hγ) hZ) hγ (h := fun _ => 1) (by simp [placeDetProduct])
    (by funext w; simp [changeFrame₂])

theorem coset_ex (hN : StandardSequenceProperties) (u : Unif F f ω a) (u' : Unif F f' ω a') (jj : u.J) (j' : u'.J) (q : Y' ⟶ Y) [IsFinite q]
    (sub : u'.Γ j' ≤ u.Γ jj) (pi : ∀ Z, IsNeg Z → u'.π j' Z ≫ q = u.π jj Z) {W : Y.Opens} (hW : IsAffineOpen W)
    {Z₀ : InfiniteFrame F} (hZ₀ : IsNeg Z₀) (h0 : ⊤ ≤ u.π jj Z₀ ⁻¹ᵁ W) (γs : ℕ → GL BlockIndex₅ F) (hγ : ∀ n, γs n ∈ u.Γ jj) :
    ∃ γ₀ ∈ u.Γ jj, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, ∃ γ' ∈ u'.Γ j', γs (ψ m) = γ' * γ₀ := by
  have hneg : ∀ n, IsNeg (actF (γs n).val Z₀) := fun n => (hN F).2.1 _ _ ((u.ari jj).uni _ (hγ n)) hZ₀
  let p₀ : ComplexPointsOver f := ⟨u.π jj Z₀, u.ovr jj Z₀ hZ₀⟩
  have hfin := fib_fin (f := f) (f' := f') q hW p₀ h0
  have := hfin.to_subtype
  let w : ℕ → {p : ComplexPointsOver f' | p.1 ≫ q = p₀.1} := fun n =>
    ⟨⟨u'.π j' (actF (γs n).val Z₀), u'.ovr j' _ (hneg n)⟩, by
      show u'.π j' _ ≫ q = u.π jj Z₀
      rw [pi _ (hneg n), pi_act hN u hZ₀ (hγ n)]⟩
  obtain ⟨t, ψ, hψ, ht⟩ := PrimeAvoidanceOnCover.exists_const_subseq w
  refine ⟨γs (ψ 0), hγ _, ψ, hψ, fun m => ?_⟩
  have e0 : u'.π j' (actF (γs (ψ m)).val Z₀) = u'.π j' (actF (γs (ψ 0)).val Z₀) := by
    have := (ht m).trans (ht 0).symm
    exact congrArg Subtype.val (congrArg Subtype.val this)
  obtain ⟨-, γ', hγ', h, hh, e⟩ := (u'.eq_iff j' j' _ _ (hneg _) (hneg _)).1 e0
  have hfree := ((free_and_properly_discontinuous F) _ _ _ (u.ari jj)).1 ((γs (ψ 0))⁻¹ * (γ' * γs (ψ m)))
    (mul_mem (inv_mem (hγ _)) (mul_mem (sub hγ') (hγ _))) Z₀ hZ₀ (fun w => (h w)⁻¹) (by
      rw [act_mul, act_mul]
      have e2 := congrArg (fun A => changeFrame₂ A fun w => (h w)⁻¹) e
      simp only [chg_inv hh] at e2
      rw [← e2, act_chg, act_inv])
  refine ⟨γ'⁻¹, inv_mem hγ', ?_⟩
  have e3 : γ' * γs (ψ m) = γs (ψ 0) := by
    have := congrArg (fun A => γs (ψ 0) * A) hfree
    simpa [mul_assoc] using this
  rw [← e3]; group
end coset

section conv
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}

theorem not_conv' (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [SmoothOfRelativeDimension (unitaryDomainDim F) f] [IsAffineHom a]
    (u : Unif F f ω a) {k M : ℕ} {s : Fin M → LocalSectionFamily₂ ω a} {φ : Fin M → u.J → InfiniteFrame F → ℂ} (fam : u.Fam k M s φ)
    (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i)))
    (hr : ∀ l, IsRat ω a (s i) (s l) 1 (r l)) (hsup : ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i))
    (j : u.J) (W : ℕ → InfiniteFrame F) (hW : ∀ m, IsNeg (W m)) (W₀ : InfiniteFrame F) (hW₀ : IsNeg W₀)
    (tW : Tendsto W atTop (𝓝 W₀)) (h : ∀ m, ⊤ ≤ u.π j (W m) ⁻¹ᵁ ω.nz a (s i)) (c : Fin M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (r l)) atTop (𝓝 (c l))) :
    ∃ g' ∈ G, ¬ Tendsto (fun m => evalAt _ _ (h m) g') atTop (𝓝 0) := by
  have hs' : Smooth f := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) f
  have hlft : LocallyOfFiniteType f := inferInstance
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hrep : ∀ l, u.Rep (k * 1) (s l) (φ l) := fun l => by simpa using fam.rep l
  have heq : ∀ l m, evalAt _ _ (h m) (r l) * φ i j (W m) = φ l j (W m) :=
    fun l m => by
      simpa using (rep_rat u hS (fam.sec i) (fam.rep i) (hrep l) (hr l) j (hW m)).2 (h m)
  have hlim : ∀ l, Tendsto (fun m => φ l j (W m)) atTop (𝓝 (φ l j W₀)) :=
    fun l => (((fam.fam j).mf l).hol.continuousOn _ hW₀).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tW, Eventually.of_forall hW⟩)
  have hval : ∀ l, φ l j W₀ = c l * φ i j W₀ := fun l =>
    tendsto_nhds_unique (hlim l) (((hc l).mul (hlim i)).congr fun m => heq l m)
  obtain ⟨l, hl⟩ := (fam.fam j).int _ hW₀
  have hi : φ i j W₀ ≠ 0 := fun e => hl (by rw [hval l, e, mul_zero])
  have h₀ := (PrimeAvoidanceOnCover.rep_nz u hS (fam.sec i) (fam.rep i) j hW₀).2 hi
  obtain ⟨g', hg', hne⟩ := PrimeAvoidanceOnCover.mem_sup (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) hsup h₀
  refine ⟨g', hg', fun hz => hne ?_⟩
  have := ((hT F X Y f ω a u).1 j _ _ _ h₀ hW hW₀ tW).2 h g'
  have e := tendsto_nhds_unique this hz
  exact (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (f := f) (y := ⟨_, u.ovr j _ hW₀⟩) g' h₀).trans e
end conv
end UnitaryCusps.Cdx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps.Cdx
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor SectionsOfCocyclePowers)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c)

structure ArcSequenceData (D : ℕ) (x' : ℕ → (y.B →ₐ[ℂ] ℂ)) (s : ℕ → ℂ) (ε : ℝ) (Zf : ℂ → InfiniteFrame F) (γ : GL BlockIndex₅ F)
    (v : ℕ → ℂ) (ψ : ℕ → ℕ) : Prop where
  hol : DifferentiableOn ℂ Zf {v | 0 < v.im}
  neg : ∀ v : ℂ, 0 < v.im → IsNeg (Zf v)
  mem : γ ∈ x.u.Γ (y.ι y.j')
  mon : ∀ v : ℂ, 0 < v.im → ∃ h, placeDetProduct h ≠ 0 ∧ Zf (v + (D.factorial : ℝ)) = changeFrame₂ (actF γ.val (Zf v)) h
  mono : StrictMono ψ
  im : ∀ n, 0 < (v n).im
  re : ∀ n, |(v n).re| ≤ 1
  nrm : ∀ n, ‖s (ψ n)‖ = ε * Real.exp (-(2 * Real.pi) * (v n).im)
  pt : ∀ n, ∃ h : ⊤ ≤ y.u'.π y.j' (Zf (v n)) ⁻¹ᵁ y.U₁, ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = x' (ψ n) b

include y in
theorem val_pt {Z : InfiniteFrame F} (hZ : IsNeg Z) (h : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁) (d : y.B →ₐ[ℂ] ℂ)
    (hd : ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = d b) :
    ∃ hU : ⊤ ≤ x.u.π (y.ι y.j') Z ⁻¹ᵁ x.U, ∀ t : Γ(x.XC, x.U), evalAt _ _ hU t = d (y.pull t) := by
  have e := y.π₁ y.j' Z hZ
  have h' : ⊤ ≤ (y.u'.π y.j' Z ≫ y.y.q₁) ⁻¹ᵁ x.U := by
    simpa only [Scheme.Hom.comp_preimage] using h
  refine ⟨e ▸ h', fun t => ?_⟩
  rw [← UniformisedCompactification.Cfx.ev_congr e h', ← UniformisedCompactification.Cfx.evalAt_appLE y.y.q₁ le_rfl _ h h' t, hd]
  rfl

theorem arc_data (hN : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hS : SectionsOfCocyclePowers) (hI : BaseVarietyProperties) {D : ℕ} {x' : ℕ → (y.B →ₐ[ℂ] ℂ)} {s : ℕ → ℂ} {ε : ℝ}
    {Zf : ℂ → InfiniteFrame F} {γ : GL BlockIndex₅ F} {v : ℕ → ℂ} {ψ : ℕ → ℕ} (A : ArcSequenceData y D x' s ε Zf γ v ψ) (χ : y.B →ₐ[ℂ] ℂ)
    (hχ : ∀ b, Tendsto (fun n => x' n b) atTop (𝓝 (χ b))) (hG : ∀ g ∈ x.G x.i, χ (y.pull g) = 0)
    {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsNormalisedSeriesSection L m β) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hb : ∀ n, ε₁ ≤ ‖x' (ψ n) β‖) : ∃ R ε₂ : ℝ, 0 < R ∧ 0 < ε₂ ∧ NoLim (x.u.Γ (y.ι y.j')) (fun n => Zf (v n)) ∧
      (∀ n, ε₂ * familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m ≤
        ‖poincareEisensteinSeries (y.u'.Γ y.j') L (2 * x.k * m) (Zf (v n))‖) ∧
      (∀ n, familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖) ∧
      ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0 := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, -⟩ := hI F x
  have hneg : ∀ n, IsNeg (Zf (v n)) := fun n => A.neg _ (A.im n)
  choose h hh using A.pt
  have hvp := fun n => val_pt y (hneg n) (h n) (x' (ψ n)) (hh n)
  choose hU hv using hvp
  have conv : ∀ t : Γ(x.XC, x.U), Tendsto (fun n => evalAt _ _ (hU n) t) atTop (𝓝 (χ (y.pull t))) := fun t =>
    ((hχ (y.pull t)).comp A.mono.tendsto_atTop).congr fun n => (hv n t).symm
  have hrep : ∀ l, x.u.Rep (x.k * 1) (x.s l) (x.φ l) := fun l => by simpa using x.fam.rep l
  have heq : ∀ l n, evalAt _ _ (hU n) (x.r x.i l) * x.φ x.i (y.ι y.j') (Zf (v n)) = x.φ l (y.ι y.j') (Zf (v n)) :=
    fun l n => by
      simpa using (rep_rat x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (hrep l) (x.good.rat x.i l) _ (hneg n)).2 (hU n)
  have hbd : ∀ l, ∃ R : ℝ, ∀ n, ‖evalAt _ _ (hU n) (x.r x.i l)‖ ≤ R := fun l => by
    obtain ⟨R, hR⟩ := (conv (x.r x.i l)).norm.bddAbove_range
    exact ⟨R, fun n => hR ⟨n, rfl⟩⟩
  choose R₀ hR₀ using hbd
  let R : ℝ := 1 + ∑ l, |R₀ l|
  have hRpos : 0 < R := by
    have : 0 ≤ ∑ l, |R₀ l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [R]; linarith
  have hR : ∀ l n, ‖evalAt _ _ (hU n) (x.r x.i l)‖ ≤ R := fun l n => by
    have h1 : |R₀ l| ≤ ∑ l, |R₀ l| := Finset.single_le_sum (f := fun l => |R₀ l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h2 := le_abs_self (R₀ l)
    have h3 := hR₀ l n
    simp only [R]; linarith
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  have hsup : ∀ n, familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ := fun n =>
    ciSup_le fun l => by
      show ‖x.φ l (y.ι y.j') (Zf (v n))‖ ≤ _
      rw [← heq l n, norm_mul]
      exact mul_le_mul_of_nonneg_right (hR l n) (norm_nonneg _)
  have hnn : ∀ n, 0 ≤ familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) := fun n =>
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hne : ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0 := fun n =>
    (PrimeAvoidanceOnCover.rep_nz x.u hS (x.fam.sec x.i) (x.fam.rep x.i) _ (hneg n)).1 (hU n)
  refine ⟨R, ε₁ / R ^ m, hRpos, div_pos hε₁ (pow_pos hRpos m), ?_, fun n => ?_, hsup, hne⟩
  · intro Z₀ φ' γ' h' hZ₀ hφ' hγ' hh' ht
    let W' : ℕ → InfiniteFrame F := fun m => changeFrame₂ (actF (γ' m).val (Zf (v (φ' m)))) (h' m)
    have hW' : ∀ m, IsNeg (W' m) := fun m => (hN F).2.2.1 _ _ (hh' m)
      ((hN F).2.1 _ _ ((x.u.ari _).uni _ (hγ' m)) (hneg _))
    have hπ : ∀ m, x.u.π (y.ι y.j') (W' m) = x.u.π (y.ι y.j') (Zf (v (φ' m))) := fun m =>
      ((x.u.eq_iff _ _ _ _ (hneg _) (hW' m)).2 ⟨rfl, γ' m, hγ' m, h' m, hh' m, rfl⟩).symm
    have h'' : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (W' m) ⁻¹ᵁ x.U := fun m => by rw [hπ]; exact hU _
    have conv' : ∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h'' m) t) atTop (𝓝 (χ (y.pull t))) := fun t =>
      ((conv t).comp hφ'.tendsto_atTop).congr fun m => UniformisedCompactification.Cfx.ev_congr (hπ m).symm _ _ t
    obtain ⟨g', hg', hnot⟩ := not_conv' hT hS x.u x.fam x.i (x.r x.i) (x.G x.i) (x.good.rat x.i) (x.good.sup x.i)
      (y.ι y.j') W' hW' Z₀ hZ₀ ht h'' _ fun l => conv' (x.r x.i l)
    exact hnot (by simpa [hG g' hg'] using conv' g')
  · have e1 := hB.2.2.2 y.j' (Zf (v n)) (h n) (hneg n)
    rw [if_pos rfl, hh n] at e1
    rw [← e1, norm_mul, norm_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hRpos m)]
    have h2 : familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m ≤ (R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖) ^ m :=
      pow_le_pow_left₀ (hnn n) (hsup n) m
    rw [mul_pow] at h2
    calc ε₁ * familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ m
        ≤ ε₁ * (R ^ m * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ m) := mul_le_mul_of_nonneg_left h2 hε₁.le
      _ ≤ ‖x' (ψ n) β‖ * (R ^ m * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ m) :=
        mul_le_mul_of_nonneg_right (hb n) (by positivity)
      _ = _ := by ring

theorem arc_fin {D : ℕ} {x' : ℕ → (y.B →ₐ[ℂ] ℂ)} {s : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    {Zf : ℂ → InfiniteFrame F} {γ : GL BlockIndex₅ F} {v : ℕ → ℂ} {ψ : ℕ → ℕ} (A : ArcSequenceData y D x' s ε Zf γ v ψ) {e K : ℕ} {τ : InfiniteFrame F → ℂ}
    {z : Γ(y.y.Y, y.U₁)} (hz : y.IsVal e τ z) {R C : ℝ}
    (hsup : ∀ n, familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ≤ R * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖)
    (hne : ∀ n, x.φ x.i (y.ι y.j') (Zf (v n)) ≠ 0)
    (hC : ∀ n, ‖τ (actF y.lev (Zf (v n)))‖ ≤ C * Real.exp (-(2 * Real.pi * K) * (v n).im) *
      familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e) :
    ∃ C' : ℝ, ∀ n, ‖x' (ψ n) z‖ ≤ C' * ‖s (ψ n)‖ ^ K := by
  have hκ : 0 < ‖y.κ ^ (x.k * e)‖ := norm_pos_iff.2 (pow_ne_zero _ y.κne)
  refine ⟨|C| * R ^ e / ‖y.κ ^ (x.k * e)‖ / ε ^ K, fun n => ?_⟩
  obtain ⟨h, hh⟩ := A.pt n
  have hneg := A.neg _ (A.im n)
  have e1 := hz (Zf (v n)) h hneg
  rw [hh] at e1
  have hφ : 0 < ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := pow_pos (norm_pos_iff.2 (hne n)) e
  have hnn : 0 ≤ familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) := Real.iSup_nonneg fun _ => norm_nonneg _
  have hE : Real.exp (-(2 * Real.pi * K) * (v n).im) = (‖s (ψ n)‖ / ε) ^ K := by
    rw [A.nrm n, mul_div_cancel_left₀ _ hε.ne', ← Real.exp_nat_mul]
    congr 1; ring
  have h2 : familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e ≤ R ^ e * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hnn (hsup n) e
  have h3 := hC n
  rw [← e1, norm_mul, norm_mul, norm_pow _ e, hE] at h3
  have h4 : ‖y.κ ^ (x.k * e)‖ * ‖x' (ψ n) z‖ * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e ≤
      |C| * R ^ e * (‖s (ψ n)‖ / ε) ^ K * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e := by
    refine h3.trans ?_
    have hq : 0 ≤ (‖s (ψ n)‖ / ε) ^ K := by positivity
    calc C * (‖s (ψ n)‖ / ε) ^ K * familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e
        ≤ |C| * (‖s (ψ n)‖ / ε) ^ K * familySupNorm (fun i => x.φ i (y.ι y.j')) (Zf (v n)) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hq) (pow_nonneg hnn e)
      _ ≤ |C| * (‖s (ψ n)‖ / ε) ^ K * (R ^ e * ‖x.φ x.i (y.ι y.j') (Zf (v n))‖ ^ e) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_right h4 hφ
  rw [div_pow] at h5
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hεK : 0 < ε ^ K := pow_pos hε K
  have h6 : ‖y.κ ^ (x.k * e)‖ * ‖x' (ψ n) z‖ * ε ^ K ≤ |C| * R ^ e * ‖s (ψ n)‖ ^ K := by
    have := mul_le_mul_of_nonneg_right h5 hεK.le
    rwa [mul_assoc (|C| * R ^ e), div_mul_cancel₀ _ hεK.ne'] at this
  nlinarith [h6]
end UnitaryCusps.Cdx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev ev_of in_basicOpen)
noncomputable section
namespace UnitaryCusps.Cdx
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor BlowupChartEtaleData CharactersAndPoints SectionsOfCocyclePowers)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

instance rngN (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) : CommRing ν.T := ν.rng
instance algN (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) : Algebra ℂ ν.T := ν.alg

section diff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def frameActionCLM (g : Matrix BlockIndex₅ BlockIndex₅ F) : InfiniteFrame F →L[ℂ] InfiniteFrame F where
  toFun := actF g
  map_add' Z W := by funext w; simp [actF, Matrix.mul_add]
  map_smul' c Z := by funext w; simp [actF]
  cont := continuous_pi fun w => Continuous.matrix_mul continuous_const (continuous_apply w)

theorem act_diff {Z : ℂ → InfiniteFrame F} {S : Set ℂ} (g : Matrix BlockIndex₅ BlockIndex₅ F) (h : DifferentiableOn ℂ Z S) :
    DifferentiableOn ℂ (fun v => actF g (Z v)) S :=
  fun u hu => show DifferentiableWithinAt ℂ ((frameActionCLM g) ∘ Z) S u from
    ((frameActionCLM g).differentiableAt).comp_differentiableWithinAt u (h u hu)
end diff

theorem im_tendsto {s : ℕ → ℂ} {v : ℕ → ℂ} {ε : ℝ} (hε : 0 < ε) (hs : Tendsto s atTop (𝓝 0))
    (hn : ∀ n, ‖s n‖ = ε * Real.exp (-(2 * Real.pi) * (v n).im)) : Tendsto (fun n => (v n).im) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have hpos : 0 < ε * Real.exp (-(2 * Real.pi) * R) := mul_pos hε (Real.exp_pos _)
  filter_upwards [hs.norm.eventually_lt_const (by simpa using hpos)] with n hlt
  rw [hn n] at hlt
  have h1 := lt_of_mul_lt_mul_left hlt hε.le
  have h2 := Real.exp_lt_exp.1 h1
  have hpi := Real.pi_pos
  nlinarith

theorem step (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) (hI : BaseVarietyProperties) {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c)
    (ν : BlowupChartEtaleData x.B (x.G x.i)) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsNormalisedSeriesSection L m β)
    (d : y.B →ₐ[ℂ] ℂ) (χT : ν.T →ₐ[ℂ] ℂ) (h1 : χT.comp ν.lam = d.comp y.pull) (hβ : d β ≠ 0) (p : ComplexPointsOver x.fC)
    (hp : In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g))) (hv : ∀ t : Γ(x.XC, x.U), ev x.U t p = χT (ν.lam t)) :
    ∃ Z', IsNeg Z' ∧ (∃ h : ⊤ ≤ y.u'.π y.j' Z' ⁻¹ᵁ y.U₁, ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ h b = d b) ∧
      x.u.π (y.ι y.j') Z' = p.1 := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, -⟩ := hY l c y
  have hs₁ : Smooth x.fC := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) x.fC
  have hl₁ : LocallyOfFiniteType x.fC := inferInstance
  have hs₂ : Smooth y.y.g := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) y.y.g
  have hl₂ : LocallyOfFiniteType y.y.g := inferInstance
  have isAffineOpen_coverInter : IsAffineOpen (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) := x.good.aff x.i ν.g ν.gm
  have hdg : d (y.pull ν.g) ≠ 0 := by
    have e : χT (ν.lam ν.g) = d (y.pull ν.g) := DFunLike.congr_fun h1 ν.g
    rw [← e]
    exact (ν.gu.map χT).ne_zero
  obtain ⟨p', hpU, hpv⟩ := char_pt (f := y.y.g) hP (U := y.U₁) (y.y.q₁.appLE x.U y.U₁ le_rfl (show Γ(x.XC, x.U) from ν.g))
    (aff_pre y.y.q₁ _ isAffineOpen_coverInter).2 d.toRingHom (fun c => d.commutes c) hdg
  obtain ⟨m', Z, hZ, e⟩ := y.u'.surj p'.1 p'.2
  have hin : ∀ m'', y.u'.π m'' Z = p'.1 → ⊤ ≤ x.u.π (y.ι m'') Z ⁻¹ᵁ x.U := fun m'' e' => by
    rw [← y.π₁ m'' Z hZ, e', Scheme.Hom.comp_preimage]; exact hpU
  have hm : m' = y.j' := by
    by_contra hne
    have hU' : ⊤ ≤ y.u'.π m' Z ⁻¹ᵁ y.U₁ := e ▸ hpU
    have e1 := hB.2.2.2 m' Z hU' hZ
    rw [if_neg hne] at e1
    have hφ := (PrimeAvoidanceOnCover.rep_nz x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (y.ι m') hZ).1 (hin m' e)
    have e2 : evalAt _ _ hU' β = d β := by
      rw [UniformisedCompactification.Cfx.ev_congr e hU' hpU β, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (y := p') β hpU]; exact hpv β
    rw [e2] at e1
    exact (mul_ne_zero hβ (pow_ne_zero m hφ)) e1
  subst hm
  have hU' : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁ := e ▸ hpU
  have hval : ∀ b : Γ(y.y.Y, y.U₁), evalAt _ _ hU' b = d b := fun b => by
    rw [UniformisedCompactification.Cfx.ev_congr e hU' hpU b, ← UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (y := p') b hpU]; exact hpv b
  obtain ⟨hU, hvU⟩ := val_pt y hZ hU' d hval
  refine ⟨Z, hZ, ⟨hU', hval⟩, ?_⟩
  let P' : ComplexPointsOver x.fC := ⟨x.u.π (y.ι y.j') Z, x.u.ovr _ _ hZ⟩
  have hev : ∀ t : Γ(x.XC, x.U), ev x.U t P' = ev x.U t p := fun t => by
    rw [hv t, ev_of (y := P') t hU, hvU t]
    exact (DFunLike.congr_fun h1 t).symm
  have hinP : In P' (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) := by
    refine (in_basicOpen (y := P') _ hU).2 ?_
    rw [hev]
    exact (in_basicOpen _ (hp.mono (x.XC.basicOpen_le _))).1 hp
  exact congrArg Subtype.val (point_eq_of_forall_eval_eq hP _ isAffineOpen_coverInter hinP hp hev)

theorem branch_ex (hB : BranchLiftsWithMonodromy) (hI : BaseVarietyProperties) (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)) (c : Fin (ν.e + 1) → ℂ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (Bt : Type) (_ : Finite Bt) (j : Bt → x.u.J) (Z : Bt → ℂ → InfiniteFrame F) (γ : Bt → GL BlockIndex₅ F),
      (∀ b, DifferentiableOn ℂ (Z b) {v | 0 < v.im} ∧ γ b ∈ x.u.Γ (j b) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z b v) ∧
        ∃ h, placeDetProduct h ≠ 0 ∧ Z b (v + (ν.D.factorial : ℝ)) = changeFrame₂ (actF (γ b).val (Z b v)) h) ∧
      ∀ (χ : ν.T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
        (∀ i, χ (ν.P (MvPolynomial.X i)) =
          (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (ν.e + 1) → ℂ) i) →
        ∃ b, ∃ p : ComplexPointsOver x.fC, p.1 = x.u.π (j b) (Z b v) ∧ In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) ∧
          ∀ t : Γ(x.XC, x.U), ev x.U t p = χ (ν.lam t) := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, -⟩ := hI F x
  have hs₁ : Smooth x.fC := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) x.fC
  have hl₁ : LocallyOfFiniteType x.fC := inferInstance
  obtain ⟨yT, hy, hyp⟩ := arc_map (f := x.fC) (U := x.U) (show Γ(x.XC, x.U) from ν.g) (x.good.aff x.i ν.g ν.gm)
    ν.lam.toRingHom (fun c => ν.lam.commutes c) ν.gu
  obtain ⟨ε, hε, hne⟩ := eps_ex ν.mon c
  obtain ⟨Bt, hBt, j, Z, γ, h1, h2⟩ := hB F x.X x.XC x.fC x.ω x.b x.u ν.e ν.D ν.T ν.P ν.η ν.hη yT hy ν.fin ν.et ν.card c ε hε
    (fun s hs hlt => hne s hs hlt)
  refine ⟨ε, hε, Bt, hBt, j, Z, γ, h1, fun χ v hv hχ => ?_⟩
  obtain ⟨b, hb⟩ := h2 χ v hv hχ
  obtain ⟨p, e, hin, hval⟩ := hyp χ
  exact ⟨b, p, e.trans hb.symm, hin, hval⟩
end UnitaryCusps.Cdx
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor BlowupChartEtaleData CharactersAndPoints SectionsOfCocyclePowers)
namespace Cdx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem arc_ex (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) (hI : BaseVarietyProperties) {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c)
    (ν : BlowupChartEtaleData x.B (x.G x.i)) (cc : Fin (ν.e + 1) → ℂ) {ε : ℝ} (hε : 0 < ε) {Bt : Type} [Finite Bt] (j : Bt → x.u.J)
    (Z : Bt → ℂ → InfiniteFrame F) (γ : Bt → GL BlockIndex₅ F)
    (hbr : ∀ b, DifferentiableOn ℂ (Z b) {v | 0 < v.im} ∧ γ b ∈ x.u.Γ (j b) ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z b v) ∧
        ∃ h, placeDetProduct h ≠ 0 ∧ Z b (v + (ν.D.factorial : ℝ)) = changeFrame₂ (actF (γ b).val (Z b v)) h)
    (hpt : ∀ (χ : ν.T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
        (∀ i, χ (ν.P (MvPolynomial.X i)) =
          (cc + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (ν.e + 1) → ℂ) i) →
        ∃ b, ∃ p : ComplexPointsOver x.fC, p.1 = x.u.π (j b) (Z b v) ∧ In p (x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g)) ∧
          ∀ t : Γ(x.XC, x.U), ev x.U t p = χ (ν.lam t))
    (x' : ℕ → (y.B →ₐ[ℂ] ℂ)) (xs : ℕ → (ν.T →ₐ[ℂ] ℂ)) (χ : y.B →ₐ[ℂ] ℂ) (s : ℕ → ℂ)
    (h1 : ∀ n, (xs n).comp ν.lam = (x' n).comp y.pull)
    (h2 : ∀ n i, xs n (ν.P (MvPolynomial.X i)) = (cc + Pi.single 0 (s n) : Fin (ν.e + 1) → ℂ) i)
    (h3 : ∀ n, s n ≠ 0) (h4 : Tendsto s atTop (𝓝 0)) (h5 : ∀ b, Tendsto (fun n => x' n b) atTop (𝓝 (χ b)))
    {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ} {β : Γ(y.y.Y, y.U₁)} (hB : y.IsNormalisedSeriesSection L m β) (hχ : χ β ≠ 0) :
    ∃ (Zf : ℂ → InfiniteFrame F) (γ' : GL BlockIndex₅ F) (v : ℕ → ℂ) (ψ : ℕ → ℕ), ArcSequenceData y ν.D x' s ε Zf γ' v ψ ∧
      ∀ n, ‖χ β‖ / 2 ≤ ‖x' (ψ n) β‖ := by
  obtain ⟨⟨i1, i2, i3, i4, -⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, -⟩ := hY l c y
  have hχ2 : 0 < ‖χ β‖ / 2 := half_pos (norm_pos_iff.2 hχ)
  have ev1 : ∀ᶠ n in atTop, ‖s n‖ < ε := h4.norm.eventually_lt_const (by simpa using hε)
  have ev2 : ∀ᶠ n in atTop, ‖χ β‖ / 2 < ‖x' n β‖ :=
    (h5 β).norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hχ))
  obtain ⟨N, hNn⟩ := eventually_atTop.1 (ev1.and ev2)
  have hlog := fun n => log_ex hε (h3 (n + N)) (hNn _ (Nat.le_add_left _ _)).1
  choose v hv1 hv2 hv3 hv4 using hlog
  have hbp := fun n => hpt (xs (n + N)) (v n) (hv1 n) fun i => by rw [h2, ← hv3 n]
  choose b p hp1 hp2 hp3 using hbp
  have hβ : ∀ n, x' (n + N) β ≠ 0 := fun n =>
    norm_pos_iff.1 (hχ2.trans (hNn _ (Nat.le_add_left _ _)).2)
  have hst := fun n => step hS hP hI y ν hB (x' (n + N)) (xs (n + N)) (h1 _) (hβ n) (p n) (hp2 n) (hp3 n)
  choose Z' hZ' hh hπ using hst
  choose hU hUv using hh
  obtain ⟨b₀, ψ₁, hψ₁, hb₀⟩ := PrimeAvoidanceOnCover.exists_const_subseq b
  have hneg₀ : ∀ v : ℂ, 0 < v.im → IsNeg (Z b₀ v) := fun v hv => ((hbr b₀).2.2 v hv).1
  have hπ' : ∀ m, x.u.π (j b₀) (Z b₀ (v (ψ₁ m))) = x.u.π (y.ι y.j') (Z' (ψ₁ m)) := fun m => by
    rw [hπ, hp1, hb₀]
  have hj : j b₀ = y.ι y.j' := ((x.u.eq_iff _ _ _ _ (hneg₀ _ (hv1 _)) (hZ' _)).1 (hπ' 0)).1
  have hfr : ∀ m, ∃ γ₁ ∈ x.u.Γ (y.ι y.j'), ∃ h, placeDetProduct h ≠ 0 ∧
      Z' (ψ₁ m) = changeFrame₂ (actF γ₁.val (Z b₀ (v (ψ₁ m)))) h := fun m => by
    obtain ⟨-, γ₁, hγ₁, h, hh, e⟩ := (x.u.eq_iff _ _ _ _ (hneg₀ _ (hv1 _)) (hZ' _)).1 (hπ' m)
    exact ⟨γ₁, hj ▸ hγ₁, h, hh, e⟩
  choose γs hγs hc hhc hec using hfr
  have hγb : γ b₀ ∈ x.u.Γ (y.ι y.j') := hj ▸ (hbr b₀).2.1
  have hin0 : ⊤ ≤ x.u.π (y.ι y.j') (Z b₀ (v (ψ₁ 0))) ⁻¹ᵁ x.XC.basicOpen (show Γ(x.XC, x.U) from ν.g) := by
    rw [← hj, ← hb₀ 0, ← hp1]; exact hp2 _
  obtain ⟨γ₀, hγ₀, ψ₂, hψ₂, hcos⟩ := coset_ex hN x.u y.u' (y.ι y.j') y.j' y.y.q₁ (y.sub y.j')
    (fun Z hZ => y.π₁ y.j' Z hZ) (x.good.aff x.i ν.g ν.gm) (hneg₀ _ (hv1 (ψ₁ 0))) hin0 γs hγs
  have huni : IsUni γ₀ := (x.u.ari _).uni _ hγ₀
  refine ⟨fun w => actF γ₀.val (Z b₀ w), γ₀ * γ b₀ * γ₀⁻¹, fun m => v (ψ₁ (ψ₂ m)), fun m => ψ₁ (ψ₂ m) + N, ?_,
    fun n => (hNn _ (Nat.le_add_left _ _)).2.le⟩
  exact
  { hol := act_diff _ (hbr b₀).1
    neg := fun w hw => (hN F).2.1 _ _ huni (hneg₀ w hw)
    mem := mul_mem (mul_mem hγ₀ hγb) (inv_mem hγ₀)
    mon := fun w hw => by
      obtain ⟨h, hh, e⟩ := ((hbr b₀).2.2 w hw).2
      refine ⟨h, hh, ?_⟩
      show actF γ₀.val (Z b₀ _) = changeFrame₂ (actF (γ₀ * γ b₀ * γ₀⁻¹).val (actF γ₀.val (Z b₀ w))) h
      rw [e, act_chg, ← act_mul (γ₀ * γ b₀ * γ₀⁻¹), show γ₀ * γ b₀ * γ₀⁻¹ * γ₀ = γ₀ * γ b₀ by group, act_mul]
    mono := fun a b' hab => Nat.add_lt_add_right (hψ₁ (hψ₂ hab)) N
    im := fun n => hv1 _
    re := fun n => hv2 _
    nrm := fun n => hv4 _
    pt := fun n => by
      obtain ⟨γ', hγ', e⟩ := hcos n
      have hW : IsNeg (actF γ₀.val (Z b₀ (v (ψ₁ (ψ₂ n))))) := (hN F).2.1 _ _ huni (hneg₀ _ (hv1 _))
      have e1 : y.u'.π y.j' (actF γ₀.val (Z b₀ (v (ψ₁ (ψ₂ n))))) = y.u'.π y.j' (Z' (ψ₁ (ψ₂ n))) :=
        (y.u'.eq_iff _ _ _ _ hW (hZ' _)).2 ⟨rfl, γ', hγ', hc (ψ₂ n), hhc (ψ₂ n), by
          rw [hec (ψ₂ n), e, act_mul]⟩
      exact ⟨e1 ▸ hU _, fun b' => by rw [UniformisedCompactification.Cfx.ev_congr e1 _ (hU _) b']; exact hUv _ b'⟩ }
end Cdx

open Cdx in
theorem analyticBoundaryDecay_of_arcDecay : StandardSequenceProperties → CuspFormArcDecay → BranchLiftsWithMonodromy → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties → AnalyticBoundaryDecay := by
  intro hN hA hB hT hP hS hI F _ _ _ x ν
  obtain ⟨c₀, hc₀, H⟩ := hA F x.sieg
  have hp : (0 : ℝ) < (ν.D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (2 * Real.pi * ν.K * (ν.D.factorial : ℝ) / c₀)
  refine ⟨T₀, ?_⟩
  intro l c y hTy L m β e τ z hBi hmf hcusp hbd hinv hz
  intro x' xs χ cc s h1 h2 h3 h4 h5 hG hχ
  have hNp : 2 * Real.pi * ν.K * (ν.D.factorial : ℝ) < c₀ * (y.T : ℝ) ^ 2 := by
    have t1 : (T₀ : ℝ) ≤ y.T := by exact_mod_cast hTy
    have t2 : (1 : ℝ) ≤ y.T := by exact_mod_cast y.ParameterPos
    have t3 : 2 * Real.pi * ν.K * (ν.D.factorial : ℝ) < (y.T : ℝ) * c₀ :=
      (div_lt_iff₀ hc₀).1 (hT₀.trans_le t1)
    have t4 : (y.T : ℝ) ≤ (y.T : ℝ) ^ 2 := by nlinarith
    have t5 := mul_le_mul_of_nonneg_left t4 hc₀.le
    linarith
  obtain ⟨ε, hε, Bt, hBt, j, Z, γ, hbr, hpt⟩ := branch_ex hB hI x ν cc
  obtain ⟨Zf, γ', v, ψ, A, hlow⟩ := arc_ex hN hS hP hI y ν cc hε j Z γ hbr hpt x' xs χ s h1 h2 h3 h4 h5 hBi hχ
  obtain ⟨R, ε₂, hR, hε₂, hNL, heis, hsup, hne⟩ := arc_data y hN hT hS hI A χ h5 hG hBi
    (half_pos (norm_pos_iff.2 hχ)) hlow
  have him := im_tendsto hε (h4.comp A.mono.tendsto_atTop) A.nrm
  obtain ⟨C, hC⟩ := H (x.u.Γ (y.ι y.j')) (y.u'.Γ y.j') (x.u.Λ _) x.u.n (y.u'.Λ _) y.u'.n (x.u.ari _) (y.u'.ari _)
    (y.sub _) y.g y.one y.T (ν.D.factorial : ℝ) (2 * Real.pi * ν.K) y.uni y.ParameterPos hp hNp (2 * x.k) e m x.M
    (fun i => x.φ i (y.ι y.j')) τ L (x.fam.fam _) hmf hcusp hbd hinv hBi.1 hBi.2.1 hBi.2.2.1 Zf γ' v ε₂ 1 A.hol A.neg
    A.mem A.mon (fun i => ⟨A.im i, A.re i⟩) him hNL hε₂ heis
  obtain ⟨C', hC'⟩ := arc_fin y hε A hz hsup hne hC
  exact ⟨C', ψ, A.mono, hC'⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def scEnt (one : Fin IwahoriModel.Rank.r) (t : ℝ) (i : Fin IwahoriModel.Rank.r) : ℂ := if i ≤ one then (t : ℂ) else 1
def scMat (one : Fin IwahoriModel.Rank.r) (t : ℝ) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := diagonal (scEnt one t)
def diagonalScaling₃ (one : Fin IwahoriModel.Rank.r) (t : ℝ) (ζ : PlacewiseMatrix F) : PlacewiseMatrix F := fun w => scMat one t * ζ w * scMat one t

theorem scalingEntry_ne_zero {one : Fin IwahoriModel.Rank.r} {t : ℝ} (ht : t ≠ 0) (i : Fin IwahoriModel.Rank.r) : scEnt one t i ≠ 0 := by
  unfold scEnt; split_ifs
  · exact_mod_cast ht
  · exact one_ne_zero

theorem star_scalingEntry (one : Fin IwahoriModel.Rank.r) (t : ℝ) (i : Fin IwahoriModel.Rank.r) : star (scEnt one t i) = scEnt one t i := by
  unfold scEnt; split_ifs <;> simp

theorem scalingEntry_inv (one : Fin IwahoriModel.Rank.r) (t : ℝ) (i : Fin IwahoriModel.Rank.r) : scEnt one t⁻¹ i = (scEnt one t i)⁻¹ := by
  unfold scEnt; split_ifs <;> simp

theorem diagonalScaling_apply (one : Fin IwahoriModel.Rank.r) (t : ℝ) (ζ : PlacewiseMatrix F) (w) (i j : Fin IwahoriModel.Rank.r) :
    diagonalScaling₃ one t ζ w i j = scEnt one t i * ζ w i j * scEnt one t j := by
  simp [diagonalScaling₃, scMat, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem sc_herm (one : Fin IwahoriModel.Rank.r) (t : ℝ) : (scMat one t)ᴴ = scMat one t := by
  ext i j
  simp only [scMat, conjTranspose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp [star_scalingEntry]
  · simp [h, Ne.symm h]

theorem sc_inj {one : Fin IwahoriModel.Rank.r} {t : ℝ} (ht : t ≠ 0) : Function.Injective (scMat one t).mulVec := by
  intro v v' e
  funext i
  have := congrFun e i
  simp only [scMat, mulVec_diagonal] at this
  exact mul_left_cancel₀ (scalingEntry_ne_zero ht i) this

theorem inDomain_diagonalScaling {ζ : PlacewiseMatrix F} (h : InDom ζ) (one : Fin IwahoriModel.Rank.r) {t : ℝ} (ht : t ≠ 0) : InDom (diagonalScaling₃ one t ζ) := by
  intro w
  have e : -(diagonalScaling₃ one t ζ w + (diagonalScaling₃ one t ζ w)ᴴ) = (scMat one t)ᴴ * (-(ζ w + (ζ w)ᴴ)) * scMat one t := by
    simp only [diagonalScaling₃, conjTranspose_mul, sc_herm, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
      Matrix.add_mul]
  rw [e]
  exact (h w).conjTranspose_mul_mul_same (sc_inj ht)

theorem sc_proj (one : Fin IwahoriModel.Rank.r) (t : ℝ) :
    (scMat one t)ᴴ * initialProjector one * scMat one t = ((t ^ 2 : ℝ) : ℂ) • initialProjector one := by
  rw [sc_herm]
  ext i j
  simp only [scMat, initialProjector, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul, scEnt]
  by_cases h : i = j
  · subst h
    by_cases h' : i ≤ one
    · simp [h']; ring
    · simp [h']
  · simp [h]

theorem coordProjection_posSemidef (one : Fin IwahoriModel.Rank.r) : (initialProjector one).PosSemidef := by
  refine Matrix.posSemidef_diagonal_iff.2 fun i => ?_
  split_ifs <;> simp

theorem standardSequence_diagonalScaling {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) {t : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (ht : ∀ m, a ≤ t m ∧ t m ≤ b) : IsStandardBoundarySequence (fun m => diagonalScaling₃ δ.1 (t m) (ζ m)) δ := by
  have tpos : ∀ m, 0 < t m := fun m => ha.trans_le (ht m).1
  have hb : 0 < b := (tpos 0).trans_le (ht 0).2
  have hn : ∀ m i, ‖scEnt δ.1 (t m) i‖ ≤ b + 1 := fun m i => by
    unfold scEnt
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (tpos m)]
      linarith [(ht m).2]
    · simp only [norm_one]; linarith
  have hk : ∀ (x y z : ℂ) (C : ℝ), ‖x‖ ≤ b + 1 → ‖y‖ ≤ C → ‖z‖ ≤ b + 1 → ‖x * y * z‖ ≤ (b + 1) ^ 2 * |C| := by
    intro x y z C hx hy hz
    have hy' : ‖y‖ ≤ |C| := hy.trans (le_abs_self C)
    rw [norm_mul, norm_mul]
    calc ‖x‖ * ‖y‖ * ‖z‖ ≤ (b + 1) * |C| * (b + 1) := by gcongr
      _ = _ := by ring
  have hab : ∀ m, a ^ 2 ≤ t m ^ 2 := fun m => by
    have := (ht m).1
    nlinarith
  refine ⟨fun m => inDomain_diagonalScaling (h.dom m) _ (tpos m).ne', h.neg, fun w i j => ?_, ?_, fun w R => ?_⟩
  · refine (h.lim w i j).congr fun m => ?_
    rw [diagonalScaling_apply]
    simp [scEnt, not_le.2 i.2, not_le.2 j.2]
  · obtain ⟨C, hC⟩ := h.bdd
    refine ⟨(b + 1) ^ 2 * |C|, fun m w i j => ⟨?_, fun hij => ?_⟩⟩
    · have e : (diagonalScaling₃ δ.1 (t m) (ζ m) w - (diagonalScaling₃ δ.1 (t m) (ζ m) w)ᴴ) i j =
          scEnt δ.1 (t m) i * (ζ m w - (ζ m w)ᴴ) i j * scEnt δ.1 (t m) j := by
        simp only [Matrix.sub_apply, conjTranspose_apply, diagonalScaling_apply, star_mul', star_scalingEntry]
        ring
      rw [e]
      exact hk _ _ _ C (hn m i) (hC m w i j).1 (hn m j)
    · rw [diagonalScaling_apply]
      exact hk _ _ _ C (hn m i) ((hC m w i j).2 hij) (hn m j)
  · filter_upwards [h.top w (|R| / a ^ 2)] with m hm
    have ha2 : 0 < a ^ 2 := by positivity
    have e : -(diagonalScaling₃ δ.1 (t m) (ζ m) w + (diagonalScaling₃ δ.1 (t m) (ζ m) w)ᴴ) - (R : ℂ) • initialProjector δ.1 =
        (scMat δ.1 (t m))ᴴ * (-(ζ m w + (ζ m w)ᴴ) - ((|R| / a ^ 2 : ℝ) : ℂ) • initialProjector δ.1) * scMat δ.1 (t m) +
          ((t m ^ 2 * (|R| / a ^ 2) - R : ℝ) : ℂ) • initialProjector δ.1 := by
      have e1 := sc_proj δ.1 (t m)
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, e1, smul_smul]
      simp only [diagonalScaling₃, conjTranspose_mul, sc_herm, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add,
        Matrix.add_mul]
      push_cast
      module
    rw [e]
    have hc : 0 ≤ t m ^ 2 * (|R| / a ^ 2) - R := by
      have : |R| ≤ t m ^ 2 * (|R| / a ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ ha2]
        nlinarith [abs_nonneg R, hab m]
      linarith [le_abs_self R]
    refine Matrix.PosDef.add_posSemidef (hm.conjTranspose_mul_mul_same (sc_inj (tpos m).ne')) ?_
    exact (coordProjection_posSemidef _).smul (by exact_mod_cast hc)

theorem std_comp {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) {ν : ℕ → ℕ} (hν : StrictMono ν) :
    IsStandardBoundarySequence (fun m => ζ (ν m)) δ := by
  obtain ⟨C, hC⟩ := h.bdd
  exact ⟨fun m => h.dom _, h.neg, fun w i j => (h.lim w i j).comp hν.tendsto_atTop, ⟨C, fun m => hC _⟩,
    fun w R => hν.tendsto_atTop.eventually (h.top w R)⟩

theorem std_dom {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) (m : ℕ) : InDom (ζ m) := h.dom m

theorem diagonalScaling_one₂ (one : Fin IwahoriModel.Rank.r) (ζ : PlacewiseMatrix F) : diagonalScaling₃ one 1 ζ = ζ := by
  funext w
  ext i j
  rw [diagonalScaling_apply]
  simp [scEnt]

theorem continuous_diagonalScaling (one : Fin IwahoriModel.Rank.r) (ζ : PlacewiseMatrix F) : Continuous fun t : ℝ => diagonalScaling₃ one t ζ := by
  refine continuous_pi fun w => continuous_matrix fun i j => ?_
  simp only [diagonalScaling_apply]
  have : ∀ i, Continuous fun t : ℝ => scEnt one t i := fun i => by
    unfold scEnt
    split_ifs
    · exact Complex.continuous_ofReal
    · exact continuous_const
  exact ((this i).mul continuous_const).mul (this j)

theorem detP_sc (one : Fin IwahoriModel.Rank.r) {t : ℝ} (ht : t ≠ 0) : placeDetProduct (F := F) (fun _ => scMat one t) ≠ 0 := by
  unfold placeDetProduct
  refine Finset.prod_ne_zero_iff.2 fun _ _ => ?_
  rw [scMat, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => scalingEntry_ne_zero ht i

theorem wt_inl (one : Fin IwahoriModel.Rank.r) (T : ℕ) (i : Fin IwahoriModel.Rank.r) : (T : ℂ) ^ wtW one (Sum.inl i) = scEnt one T i := by
  simp only [wtW, scEnt]; split_ifs <;> simp

theorem wt_inr (one : Fin IwahoriModel.Rank.r) (T : ℕ) (i : Fin IwahoriModel.Rank.r) : (T : ℂ) ^ wtW one (Sum.inr i) = (scEnt one T i)⁻¹ := by
  simp only [wtW, scEnt]; split_ifs <;> simp

theorem lev_act (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) {T : ℕ} (hT : 0 < T) (ζ : PlacewiseMatrix F) :
    actF (cuspLeviElement g one T) (actF g.val (standardFrame ζ)) =
      changeFrame₂ (actF g.val (standardFrame (diagonalScaling₃ one T ζ))) (fun _ => scMat one (T : ℝ)⁻¹) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  funext w
  simp only [actF, changeFrame₂, cuspLeviElement]
  have e2 : (g⁻¹).val.map w.embedding * g.val.map w.embedding = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  rw [Matrix.map_mul, Matrix.map_mul]
  have e3 : g.val.map w.embedding * (diagonal fun i => (T : F) ^ wtW one i).map w.embedding *
      (g⁻¹).val.map w.embedding * (g.val.map w.embedding * standardFrame ζ w) =
      g.val.map w.embedding * ((diagonal fun i => (T : F) ^ wtW one i).map w.embedding * standardFrame ζ w) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ _ (standardFrame ζ w), e2, Matrix.one_mul]
  rw [e3, Matrix.mul_assoc]
  congr 1
  have e4 : (diagonal fun i => (T : F) ^ wtW one i).map w.embedding =
      diagonal fun i => (T : ℂ) ^ wtW one i := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [e4, scMat]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, scalingEntry_inv]
  have hne := scalingEntry_ne_zero (one := one) hT' j
  rcases i with i | i
  · simp only [standardFrame, fromRows_apply_inl]
    rw [diagonalScaling_apply, wt_inl]
    field_simp
  · simp only [standardFrame, fromRows_apply_inr]
    rw [wt_inr]
    by_cases h : i = j
    · subst h; simp
    · simp [h]

end Cex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor SectionsOfCocyclePowers tCpt)
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem bdd_seq {ι : Type} [Finite ι] (a : ι → ℕ → ℂ) (c : ι → ℂ) (h : ∀ i, Tendsto (a i) atTop (𝓝 (c i))) :
    ∃ R : ℝ, ∀ n i, ‖a i n‖ ≤ R := by
  have h1 : ∀ i, ∃ R : ℝ, ∀ n, ‖a i n‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ (h i))
    exact ⟨R, fun n => hR _ ⟨n, rfl⟩⟩
  choose R hR using h1
  obtain ⟨S, hS⟩ := (Set.finite_range R).bddAbove
  exact ⟨S, fun n i => (hR i n).trans (hS ⟨i, rfl⟩)⟩

theorem cpt_sub {ι B : Type} [Finite ι] [CommRing B] [Algebra ℂ B] (P : MvPolynomial ι ℂ →ₐ[ℂ] B)
    (hP : P.toRingHom.Finite) (x : ℕ → (B →ₐ[ℂ] ℂ)) (c : ι → ℂ)
    (h : ∀ i, Tendsto (fun n => x n (P (MvPolynomial.X i))) atTop (𝓝 (c i))) :
    ∃ (χ : B →ₐ[ℂ] ℂ) (ν : ℕ → ℕ), StrictMono ν ∧ ∀ b, Tendsto (fun n => x (ν n) b) atTop (𝓝 (χ b)) := by
  obtain ⟨R, hR⟩ := bdd_seq (fun i n => x n (P (MvPolynomial.X i))) c h
  exact (tCpt ι B P hP).2.1 x R hR

def ratioPolynomialMap (x : BaseVarietyData F) : MvPolynomial (Fin x.M) ℂ →ₐ[ℂ] x.B := MvPolynomial.aeval (x.r x.i)

theorem ratioPolynomialMap_finite (x : BaseVarietyData F) : (ratioPolynomialMap x).toRingHom.Finite := x.good.fin x.i

theorem ratioPolynomialMap_X (x : BaseVarietyData F) (l : Fin x.M) : ratioPolynomialMap x (MvPolynomial.X l) = x.r x.i l := by
  unfold ratioPolynomialMap
  exact MvPolynomial.aeval_X (R := ℂ) (S₁ := x.B) _ _

def chartEvalCharacter (x : BaseVarietyData F) (p : Sp ℂ ⟶ x.XC) (hp : p ≫ x.fC = 𝟙 _) (h : ⊤ ≤ p ⁻¹ᵁ x.U) : x.B →ₐ[ℂ] ℂ :=
  UnitarySimilitudeShimura.AutomorphicAmpleness.evA (f := x.fC) ⟨p, hp⟩ x.U h

theorem chartEvalCharacter_apply (x : BaseVarietyData F) (p : Sp ℂ ⟶ x.XC) (hp : p ≫ x.fC = 𝟙 _) (h : ⊤ ≤ p ⁻¹ᵁ x.U) (b : x.B) :
    chartEvalCharacter x p hp h b = evalAt p x.U h b := rfl

def coverChartEvalCharacter {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c) (p : Sp ℂ ⟶ y.y.Y) (hp : p ≫ y.y.g = 𝟙 _)
    (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) : y.B →ₐ[ℂ] ℂ :=
  UnitarySimilitudeShimura.AutomorphicAmpleness.evA (f := y.y.g) ⟨p, hp⟩ y.U₁ h

theorem coverChartEvalCharacter_apply {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c) (p : Sp ℂ ⟶ y.y.Y) (hp : p ≫ y.y.g = 𝟙 _)
    (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) (b : y.B) : coverChartEvalCharacter y p hp h b = evalAt p y.U₁ h b := rfl

section X
variable (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem rat_val (hS : SectionsOfCocyclePowers) (l : Fin x.M) (j : x.u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    (⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U ↔ x.φ x.i j Z ≠ 0) ∧
      ∀ h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U, evalAt _ _ h (x.r x.i l) * x.φ x.i j Z = x.φ l j Z := by
  have := rep_rat x.u hS (x.fam.sec x.i) (x.fam.rep x.i) (e := 1) (t := x.s l) (τ := x.φ l)
    (by simpa using x.fam.rep l) (x.good.rat x.i l) j hZ
  simpa using this

theorem neg_fr (hN : StandardSequenceProperties) {g : GL BlockIndex₅ F} (hg : IsUni g) {ζ : PlacewiseMatrix F} (hζ : InDom ζ) :
    IsNeg (actF g.val (standardFrame ζ)) := (hN F).1 ζ hζ g hg

theorem exists_boundaryValues (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (j : x.u.J) {g : GL BlockIndex₅ F} (hg : IsUni g) {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F}
    (hζ : IsStandardBoundarySequence ζ δ) (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U) (c : Fin x.M → ℂ)
    (hc : ∀ l, Tendsto (fun m => evalAt _ _ (h m) (x.r x.i l)) atTop (𝓝 (c l))) :
    ∃ v : Fin x.M → ℂ, (∀ l ζ', IsStandardBoundarySequence ζ' δ → Tendsto (fun m => x.φ l j (actF g.val (standardFrame (ζ' m)))) atTop (𝓝 (v l))) ∧
      v x.i ≠ 0 := by
  have h1 := fun l => (x.fam.fam j).bv l g hg
  choose v _ hv using h1
  refine ⟨fun l => v l δ, fun l ζ' h' => hv l ζ' δ h', fun h0 => ?_⟩
  obtain ⟨l, hl⟩ := (x.fam.fam j).boundary₂ g hg ζ δ hζ
  apply hl
  have e : ∀ m, x.φ l j (actF g.val (standardFrame (ζ m))) =
      evalAt _ _ (h m) (x.r x.i l) * x.φ x.i j (actF g.val (standardFrame (ζ m))) := fun m =>
    ((rat_val x hS l j (neg_fr hN hg (std_dom hζ m))).2 (h m)).symm
  have := (hc l).mul (hv x.i ζ δ hζ)
  simp only [← e] at this
  simpa [show v x.i δ = 0 from h0] using this

end X
end Cex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (SectionsOfCocyclePowers tCpt)
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def ttPath (T : ℕ) (τ : ℝ) : ℝ := 1 + max 0 (min 1 τ) * ((T : ℝ) - 1)

theorem continuous_scalingPath (T : ℕ) : Continuous (ttPath T) := by
  unfold ttPath
  fun_prop

theorem scalingPath_zero (T : ℕ) : ttPath T 0 = 1 := by simp [ttPath]
theorem scalingPath_one {T : ℕ} : ttPath T 1 = T := by simp [ttPath]
theorem one_le_scalingPath_and_le {T : ℕ} (hT : 0 < T) (τ : ℝ) : 1 ≤ ttPath T τ ∧ ttPath T τ ≤ T := by
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : 0 ≤ max 0 (min 1 τ) := le_max_left _ _
  have h3 : max 0 (min 1 τ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold ttPath
  constructor <;> nlinarith

section X
variable (x : BaseVarietyData F) [IsQuasiCompactSeparated x.XC] [SmoothOfRelativeDimension (unitaryDomainDim F) x.fC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem unif_ne {T : ℕ} (j : x.u.J) {g : GL BlockIndex₅ F} {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hζ : IsStandardBoundarySequence ζ δ) {v : ℂ}
    (hv : ∀ ζ', IsStandardBoundarySequence ζ' δ → Tendsto (fun m => x.φ x.i j (actF g.val (standardFrame (ζ' m)))) atTop (𝓝 v)) (hv0 : v ≠ 0) :
    ∃ N, ∀ n, N ≤ n → ∀ t : ℝ, 1 ≤ t → t ≤ T → x.φ x.i j (actF g.val (standardFrame (diagonalScaling₃ δ.1 t (ζ n)))) ≠ 0 := by
  by_contra hc
  push Not at hc
  have freq : ∃ᶠ n in atTop, ∃ t : ℝ, 1 ≤ t ∧ t ≤ T ∧ x.φ x.i j (actF g.val (standardFrame (diagonalScaling₃ δ.1 t (ζ n)))) = 0 :=
    frequently_atTop.2 fun N => by
      obtain ⟨n, h1, t, h2, h3, h4⟩ := hc N
      exact ⟨n, h1, t, h2, h3, h4⟩
  obtain ⟨ν, hν, hP⟩ := extraction_of_frequently_atTop freq
  choose t h1 h2 h3 using hP
  have := hv _ (standardSequence_diagonalScaling (std_comp hζ hν) (t := t) one_pos fun m => ⟨h1 m, h2 m⟩)
  simp only [h3] at this
  exact hv0 (tendsto_nhds_unique this tendsto_const_nhds)

theorem path_lim (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hA : UniformisationContinuousOpen) {T : ℕ} (hT : 0 < T) (j : x.u.J) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hζ : IsStandardBoundarySequence ζ δ) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ν : ℕ → ℕ) (h' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame (diagonalScaling₃ δ.1 T (ζ (ν n))))) ⁻¹ᵁ x.U), StrictMono ν ∧
      ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h' n) t) atTop (𝓝 (χ t)) := by
  obtain ⟨v, hv, hv0⟩ := exists_boundaryValues x hN hS j hg hζ h (fun l => χ (x.r x.i l)) (fun l => hlim _)
  obtain ⟨N, hNn⟩ := unif_ne x j hζ (hv x.i) hv0
  have hneg : ∀ n t, 1 ≤ t → IsNeg (actF g.val (standardFrame (diagonalScaling₃ δ.1 t (ζ n)))) := fun n t ht =>
    neg_fr hN hg (inDomain_diagonalScaling (std_dom hζ n) _ (by linarith [ht] : (0 : ℝ) < t).ne')
  have hneg' : ∀ n τ, IsNeg (actF g.val (standardFrame (diagonalScaling₃ δ.1 (ttPath T τ) (ζ n)))) := fun n τ =>
    hneg n _ (one_le_scalingPath_and_le hT τ).1
  have hin : ∀ n τ, ⊤ ≤ x.u.π j (actF g.val (standardFrame (diagonalScaling₃ δ.1 (ttPath T τ) (ζ (n + N))))) ⁻¹ᵁ x.U := fun n τ =>
    (rat_val x hS x.i j (hneg' _ τ)).1.2 (hNn _ (Nat.le_add_left _ _) _ (one_le_scalingPath_and_le hT τ).1 (one_le_scalingPath_and_le hT τ).2)
  let xx : ℕ → ℝ → (x.B →ₐ[ℂ] ℂ) := fun n τ => chartEvalCharacter x _ (x.u.ovr j _ (hneg' _ τ)) (hin n τ)
  have hcont : ∀ n b, Continuous fun τ => xx n τ b := fun n b => by
    refine continuous_iff_seqContinuous.2 fun τs τ₀ hτ => ?_
    have hZ : Tendsto (fun m => actF g.val (standardFrame (diagonalScaling₃ δ.1 (ttPath T (τs m)) (ζ (n + N))))) atTop
        (𝓝 (actF g.val (standardFrame (diagonalScaling₃ δ.1 (ttPath T τ₀) (ζ (n + N)))))) :=
      ((PrimeAvoidanceOnCover.cont_frame g.val).comp ((continuous_diagonalScaling _ _).comp (continuous_scalingPath T))).continuousAt.tendsto.comp hτ
    exact ((hA F x.X x.XC x.fC x.ω x.b x.u).1 j _ _ x.U (hin n τ₀) (fun m => hneg' _ _) (hneg' _ _) hZ).2
      (fun m => hin n (τs m)) b
  have hr : ∀ (μ : ℕ → ℕ) (_ : StrictMono μ) (τs : ℕ → ℝ) (l : Fin x.M),
      Tendsto (fun n => xx (μ n) (τs n) (ratioPolynomialMap x (MvPolynomial.X l))) atTop (𝓝 (v l / v x.i)) := by
    intro μ hμ τs l
    have hs : IsStandardBoundarySequence (fun m => diagonalScaling₃ δ.1 (ttPath T (τs m)) (ζ (μ m + N))) δ :=
      standardSequence_diagonalScaling (std_comp hζ (ν := fun m => μ m + N) fun a b hab => Nat.add_lt_add_right (hμ hab) N) one_pos
        (b := T) fun m => one_le_scalingPath_and_le hT _
    refine ((hv l _ hs).div (hv x.i _ hs) hv0).congr fun n => ?_
    have e := (rat_val x hS l j (hneg' (μ n + N) (τs n))).2 (hin _ _)
    have e0 := hNn (μ n + N) (Nat.le_add_left _ _) _ (one_le_scalingPath_and_le hT (τs n)).1 (one_le_scalingPath_and_le hT (τs n)).2
    have e' : xx (μ n) (τs n) (ratioPolynomialMap x (MvPolynomial.X l)) = evalAt _ x.U (hin (μ n) (τs n)) (x.r x.i l) := by
      rw [ratioPolynomialMap_X]; rfl
    rw [e', Pi.div_apply, ← e, mul_div_assoc, div_self e0, mul_one]
  obtain ⟨χ₁, ν, hν, hχ₁⟩ := cpt_sub (ratioPolynomialMap x) (ratioPolynomialMap_finite x) (fun n => xx n 1) _ (hr id strictMono_id fun _ => 1)
  have h0 : ∀ b : x.B, Tendsto (fun n => xx (ν n) 0 b) atTop (𝓝 (χ b)) := fun b => by
    have hmono : Tendsto (fun n => ν n + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hν.tendsto_atTop
    refine ((hlim b).comp hmono).congr fun n => ?_
    refine PrimeAvoidanceOnCover.evalAt_congr ?_ _ _ _
    simp only [scalingPath_zero, diagonalScaling_one₂]
  have e : χ = χ₁ := (tCpt _ _ (ratioPolynomialMap x) (ratioPolynomialMap_finite x)).2.2.1 (fun n => xx (ν n)) (fun l => v l / v x.i) χ χ₁
    (fun n b => (hcont _ b).continuousOn) (fun t _ l => hr ν hν t l) h0 hχ₁
  subst e
  have hin' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame (diagonalScaling₃ δ.1 T (ζ (ν n + N))))) ⁻¹ᵁ x.U := fun n => by
    have := hin (ν n) 1
    rwa [scalingPath_one] at this
  refine ⟨fun n => ν n + N, hin', fun a b hab => Nat.add_lt_add_right (hν hab) N, fun t => ?_⟩
  refine (hχ₁ t).congr fun n => ?_
  refine PrimeAvoidanceOnCover.evalAt_congr ?_ _ _ _
  simp only [scalingPath_one]

theorem path_lim' (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hA : UniformisationContinuousOpen) {T : ℕ} (hT : 0 < T) (j : x.u.J) {g : GL BlockIndex₅ F} (hg : IsUni g)
    {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (hζ : IsStandardBoundarySequence ζ δ) {one : Fin IwahoriModel.Rank.r} (ho : δ.1 = one) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) :
    ∃ (ν : ℕ → ℕ) (h' : ∀ n, ⊤ ≤ x.u.π j (actF g.val (standardFrame (diagonalScaling₃ one T (ζ (ν n))))) ⁻¹ᵁ x.U), StrictMono ν ∧
      ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h' n) t) atTop (𝓝 (χ t)) := by
  subst ho
  exact path_lim x hN hS hA hT j hg hζ χ h hlim

end X
end Cex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor)
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem stab_of_le (W : Submodule F (BlockIndex₅ → F)) (e : GL BlockIndex₅ F) (h : W.map e.val.mulVecLin ≤ W) (v : BlockIndex₅ → F) :
    e.val *ᵥ v ∈ W ↔ v ∈ W := by
  have hinj : Function.Injective e.val.mulVecLin := fun a b hab => by
    have := congrArg (fun z => (e⁻¹).val *ᵥ z) hab
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have e1 : W.map e.val.mulVecLin = W :=
    Submodule.eq_of_le_of_finrank_eq h (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  constructor
  · intro hv
    rw [← e1] at hv
    obtain ⟨a, ha, hav⟩ := hv
    rwa [← hinj hav]
  · intro hv
    exact h ⟨v, hv, rfl⟩

theorem cuspSubspace_mul (γ g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) : cuspSubspace (γ * g) one = (cuspSubspace g one).map γ.val.mulVecLin := by
  simp only [cuspSubspace, Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp]

theorem act_mul (γ g : GL BlockIndex₅ F) (Z : InfiniteFrame F) : actF (γ * g).val Z = actF γ.val (actF g.val Z) := by
  funext w
  simp [actF, Matrix.map_mul, Matrix.mul_assoc]

section Y
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c)

theorem up_in (m : y.u'.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) : ⊤ ≤ y.u'.π m Z ⁻¹ᵁ y.U₁ ↔ ⊤ ≤ x.u.π (y.ι m) Z ⁻¹ᵁ x.U := by
  show ⊤ ≤ y.u'.π m Z ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U) ↔ _
  rw [← Scheme.Hom.comp_preimage, y.π₁ m Z hZ]

theorem pull_val (m : y.u'.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) (h : ⊤ ≤ y.u'.π m Z ⁻¹ᵁ y.U₁)
    (h' : ⊤ ≤ x.u.π (y.ι m) Z ⁻¹ᵁ x.U) (b : x.B) : evalAt _ y.U₁ h (y.pull b) = evalAt _ x.U h' b := by
  have h2 : ⊤ ≤ (y.u'.π m Z ≫ y.y.q₁) ⁻¹ᵁ x.U := by rwa [y.π₁ m Z hZ]
  have e1 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (y.u'.π m Z) y.y.q₁ (U := x.U) (V := y.U₁) le_rfl h h2 b
  exact e1.symm.trans (PrimeAvoidanceOnCover.evalAt_congr (y.π₁ m Z hZ) h2 h' b)

theorem sig_val (δ : c.Δ) (p : Sp ℂ ⟶ y.y.Y) (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) (h' : ⊤ ≤ (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁)
    (b : Γ(y.y.Y, y.U₁)) : evalAt p y.U₁ h (y.sig δ b) = evalAt (p ≫ y.y.σ δ) y.U₁ h' b :=
  (UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp p (y.y.σ δ) _ h h' b).symm

theorem sig_in (δ : c.Δ) (p : Sp ℂ ⟶ y.y.Y) (h : ⊤ ≤ p ⁻¹ᵁ y.U₁) : ⊤ ≤ (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁ := by
  have : (p ≫ y.y.σ δ) ⁻¹ᵁ y.U₁ = p ⁻¹ᵁ y.U₁ := by
    show (p ≫ y.y.σ δ) ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U) = p ⁻¹ᵁ (y.y.q₁ ⁻¹ᵁ x.U)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Category.assoc, y.y.σq]
  rwa [this]

theorem pull_comp_ratioPolynomialMap_finite (hF : AdaptedPullbackFinite) : (y.pull.comp (ratioPolynomialMap x)).toRingHom.Finite :=
  RingHom.Finite.comp (hF F x l c y) (ratioPolynomialMap_finite x)

theorem d_ex (hF : AdaptedPullbackFinite) {ζ : ℕ → PlacewiseMatrix F} (hneg : ∀ m, IsNeg (actF y.g.val (standardFrame (ζ m)))) (χ : x.B →ₐ[ℂ] ℂ)
    (h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U)
    (hlim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t)))
    (h' : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame (ζ m))) ⁻¹ᵁ y.U₁) :
    ∃ (d : y.B →ₐ[ℂ] ℂ) (ν : ℕ → ℕ), StrictMono ν ∧
      ∀ b : y.B, Tendsto (fun n => evalAt _ y.U₁ (h' (ν n)) b) atTop (𝓝 (d b)) := by
  refine cpt_sub (y.pull.comp (ratioPolynomialMap x)) (pull_comp_ratioPolynomialMap_finite y hF)
    (fun n => coverChartEvalCharacter y _ (y.u'.ovr y.j' _ (hneg n)) (h' n)) (fun i => χ (ratioPolynomialMap x (MvPolynomial.X i))) fun i => ?_
  refine (hlim _).congr fun n => ?_
  exact (pull_val y y.j' (hneg n) (h' n) (h n) _).symm

end Y
end Cex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor SectionsOfCocyclePowers)
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem uni_mul {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

structure RefinedBoundarySequence (y : AdaptedSituation x c) (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (χ : x.B →ₐ[ℂ] ℂ) (d : y.B →ₐ[ℂ] ℂ) : Prop where
  std : IsStandardBoundarySequence ζ δ
  one : δ.1 = y.one
  neg : ∀ m, IsNeg (actF y.g.val (standardFrame (ζ m)))
  h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U
  lim : ∀ t : x.B, Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))
  hy : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame (ζ m))) ⁻¹ᵁ y.U₁
  dl : ∀ b : y.B, Tendsto (fun n => evalAt _ y.U₁ (hy n) b) atTop (𝓝 (d b))
  h₂ : ∀ n, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame (diagonalScaling₃ y.one y.T (ζ n)))) ⁻¹ᵁ x.U
  lim₂ : ∀ t : x.B, Tendsto (fun n => evalAt _ _ (h₂ n) t) atTop (𝓝 (χ t))

variable {y : AdaptedSituation x c} {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} {χ : x.B →ₐ[ℂ] ℂ} {d : y.B →ₐ[ℂ] ℂ}

theorem RefinedBoundarySequence.comp_pull (s : RefinedBoundarySequence y ζ δ χ d) : d.comp y.pull = χ := by
  refine AlgHom.ext fun b => tendsto_nhds_unique (s.dl (y.pull b)) ((s.lim b).congr fun n => ?_)
  exact (pull_val y y.j' (s.neg n) (s.hy n) (s.h n) b).symm

variable [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem RefinedBoundarySequence.exists_boundary_values (s : RefinedBoundarySequence y ζ δ χ d) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) :
    ∃ v : Fin x.M → ℂ, (∀ l ζ', IsStandardBoundarySequence ζ' δ →
      Tendsto (fun m => x.φ l (y.ι y.j') (actF y.g.val (standardFrame (ζ' m)))) atTop (𝓝 (v l))) ∧ v x.i ≠ 0 :=
  exists_boundaryValues x hN hS _ y.uni s.std s.h (fun l => χ (x.r x.i l)) fun _ => s.lim _

theorem RefinedBoundarySequence.lev_tend (s : RefinedBoundarySequence y ζ δ χ d) (hN : StandardSequenceProperties) {v : ℂ}
    (hv : ∀ ζ', IsStandardBoundarySequence ζ' δ → Tendsto (fun m => x.φ x.i (y.ι y.j') (actF y.g.val (standardFrame (ζ' m)))) atTop (𝓝 v)) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun n => x.φ x.i (y.ι y.j') (actF y.lev (actF y.g.val (standardFrame (ζ n))))) atTop (𝓝 (C * v)) := by
  have hT : ((y.T : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast y.ParameterPos.ne')
  have hT0 : (y.T : ℝ) ≠ 0 := by exact_mod_cast y.ParameterPos.ne'
  have hT1 : (0 : ℝ) < y.T := by exact_mod_cast y.ParameterPos
  have hd := detP_sc (F := F) y.one hT
  have hs : IsStandardBoundarySequence (fun m => diagonalScaling₃ y.one y.T (ζ m)) δ := by
    have := standardSequence_diagonalScaling s.std (t := fun _ => (y.T : ℝ)) hT1 (b := y.T) fun _ => ⟨le_rfl, le_rfl⟩
    rwa [s.one] at this
  refine ⟨(placeDetProduct (F := F) (fun _ => scMat y.one (y.T : ℝ)⁻¹) ^ (2 * x.k))⁻¹, inv_ne_zero (pow_ne_zero _ hd), ?_⟩
  refine ((hv _ hs).const_mul _).congr fun n => ?_
  rw [lev_act y.g y.one y.ParameterPos (ζ n)]
  have hneg : IsNeg (actF y.g.val (standardFrame (diagonalScaling₃ y.one y.T (ζ n)))) :=
    neg_fr hN y.uni (inDomain_diagonalScaling (std_dom s.std n) _ hT0)
  have e := ((x.fam.fam (y.ι y.j')).mf x.i).hom _ _ hneg hd
  rw [← e, inv_mul_cancel_left₀ (pow_ne_zero _ hd)]

theorem RefinedBoundarySequence.w_ne (s : RefinedBoundarySequence y ζ δ χ d) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) {w : Γ(y.y.Y, y.U₁)} (hw : y.IsSectionRatio₃ w) : d w ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  obtain ⟨C, hC, ht⟩ := s.lev_tend hN (hv x.i)
  have t1 := ((tendsto_const_nhds (x := y.κ ^ (x.k * 1))).mul (s.dl w)).mul ((hv x.i _ s.std).pow 1)
  have t2 := t1.congr fun n => hw.2.1 _ (s.hy n) (s.neg n)
  have := tendsto_nhds_unique t2 ht
  intro h0
  rw [h0] at this
  simp only [mul_zero, zero_mul] at this
  exact mul_ne_zero hC hv0 this.symm

theorem RefinedBoundarySequence.beta_ex (s : RefinedBoundarySequence y ζ δ χ d) (hE : EisensteinSeriesBoundaryValues) (hZ : ExistsAdaptedSeries) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hFn : AdaptedFunctionsExist) :
    ∃ (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)), y.IsNormalisedSeriesSection L m β ∧ d β ≠ 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  obtain ⟨L, k₀, hL, hrad, hk⟩ := hZ F (y.u'.Γ y.j') _ _ (y.u'.ari y.j') y.g y.uni ζ δ s.std
  have hkpos := x.fam.pos
  obtain ⟨n, hn⟩ : ∃ n, n = k₀ + (2 * (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1) := ⟨_, rfl⟩
  have h2 : n ≤ 2 * x.k * n := Nat.le_mul_of_pos_left _ (by omega)
  have hwt : IsWt (2 * x.k * n) := ⟨by simp, by omega⟩
  have hk₀ : k₀ ≤ 2 * x.k * n := by omega
  rw [s.one] at hrad
  obtain ⟨_, _, _, hB⟩ := hFn F x l c y
  obtain ⟨β, hβ⟩ := hB L (n) hL hrad hwt
  refine ⟨L, n, β, hβ, fun h0 => ?_⟩
  obtain ⟨_, _, hbv, _⟩ := hE F x.sieg _ _ _ L _ (y.u'.ari y.j') hL hwt
  obtain ⟨e, _, he⟩ := hbv y.g y.uni
  have t1 := he ζ δ s.std
  have t2 := (s.dl β).mul ((hv x.i _ s.std).pow (n))
  have t3 := t2.congr fun n => (hβ.2.2.2 y.j' _ (s.hy n) (s.neg n)).trans (if_pos rfl)
  have e0 := tendsto_nhds_unique t3 t1
  rw [h0, zero_mul] at e0
  exact hk _ hk₀ hwt (e0 ▸ t1)

end Cex
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (Cor CharactersAndPoints SectionsOfCocyclePowers restrictSection₂)
namespace Cex
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}
variable {y : AdaptedSituation x c} {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} {χ : x.B →ₐ[ℂ] ℂ} {d : y.B →ₐ[ℂ] ℂ}

section sig
variable [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem RefinedBoundarySequence.sig_zero (s : RefinedBoundarySequence y ζ δ χ d) (hE : EisensteinSeriesBoundaryValues) (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ}
    {β : Γ(y.y.Y, y.U₁)} (hβ : y.IsNormalisedSeriesSection L m β) (σ : c.Δ) (hσ : σ ∉ c.Δ') : d (y.sig σ β) = 0 := by
  obtain ⟨v, hv, hv0⟩ := s.exists_boundary_values hN hS
  refine tendsto_nhds_unique (s.dl (y.sig σ β)) ?_
  rcases y.gal σ with ⟨m', hm, γ, hγ, hπ⟩ | ⟨γ, hγ, hπ, hd⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    have hneg := (hN F).2.1 _ γ hγ (s.neg n)
    have i1 := sig_in y σ _ (s.hy n)
    have i2 : ⊤ ≤ y.u'.π m' (actF γ.val (actF y.g.val (standardFrame (ζ n)))) ⁻¹ᵁ y.U₁ := by rwa [hπ _ (s.neg n)] at i1
    rw [sig_val y σ _ (s.hy n) i1, PrimeAvoidanceOnCover.evalAt_congr (hπ _ (s.neg n)) i1 i2]
    have e := hβ.2.2.2 m' _ i2 hneg
    rw [if_neg hm] at e
    have e0 := (rat_val x hS x.i (y.ι m') hneg).1.1 ((up_in y m' hneg).1 i2)
    exact ((mul_eq_zero.1 e).resolve_right (pow_ne_zero _ e0)).symm
  · have huni : IsUni γ := (x.u.ari _).uni γ hγ
    have ht0 : Tendsto (fun n => poincareEisensteinSeries (y.u'.Γ y.j') L (2 * x.k * m) (actF (γ * y.g).val (standardFrame (ζ n)))) atTop (𝓝 0) := by
      by_contra hc
      obtain ⟨_, _, _, hl⟩ := hE F x.sieg _ _ _ L _ (y.u'.ari y.j') hβ.1 hβ.2.2.1
      obtain ⟨γ', hγ', hle⟩ := hl (γ * y.g) (uni_mul huni y.uni) ζ δ s.std hc
      apply hσ
      apply hd
      refine ⟨γ', hγ', fun v => stab_of_le _ (γ' * γ) ?_ v⟩
      rw [hβ.2.1, s.one, cuspSubspace_mul, ← Submodule.map_comp] at hle
      rwa [Units.val_mul, Matrix.mulVecLin_mul]
    have t1 := ht0.div ((hv x.i _ s.std).pow m) (pow_ne_zero _ hv0)
    rw [zero_div] at t1
    refine t1.congr fun n => ?_
    have hneg := (hN F).2.1 _ γ huni (s.neg n)
    have i1 := sig_in y σ _ (s.hy n)
    have i2 : ⊤ ≤ y.u'.π y.j' (actF γ.val (actF y.g.val (standardFrame (ζ n)))) ⁻¹ᵁ y.U₁ := by rwa [hπ _ (s.neg n)] at i1
    have e := (hβ.2.2.2 y.j' _ i2 hneg).trans (if_pos rfl)
    rw [((x.fam.fam (y.ι y.j')).mf x.i).inv γ hγ _ (s.neg n)] at e
    have e0 := (rat_val x hS x.i (y.ι y.j') (s.neg n)).1.1 (s.h n)
    rw [sig_val y σ _ (s.hy n) i1, PrimeAvoidanceOnCover.evalAt_congr (hπ _ (s.neg n)) i1 i2, Pi.div_apply]
    show poincareEisensteinSeries _ L _ (actF (γ * y.g).val (standardFrame (ζ n))) / _ = _
    rw [act_mul, ← e, mul_div_assoc, div_self (pow_ne_zero _ e0), mul_one]

end sig

theorem RefinedBoundarySequence.q₂_pt (s : RefinedBoundarySequence y ζ δ χ d) (hN : StandardSequenceProperties) (n : ℕ) :
    y.u'.π y.j' (actF y.g.val (standardFrame (ζ n))) ≫ y.y.q₂ =
      x.u.π (y.ι y.j') (actF y.g.val (standardFrame (diagonalScaling₃ y.one y.T (ζ n)))) := by
  have hT : ((y.T : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast y.ParameterPos.ne')
  have hT0 : (y.T : ℝ) ≠ 0 := by exact_mod_cast y.ParameterPos.ne'
  have hW : IsNeg (actF y.g.val (standardFrame (diagonalScaling₃ y.one y.T (ζ n)))) :=
    neg_fr hN y.uni (inDomain_diagonalScaling (std_dom s.std n) _ hT0)
  have e := lev_act y.g y.one y.ParameterPos (ζ n)
  have hZ : IsNeg (actF (cuspLeviElement y.g y.one y.T) (actF y.g.val (standardFrame (ζ n)))) := by
    rw [e]; exact (hN F).2.2.1 _ _ (detP_sc y.one hT) hW
  rw [y.π₂ _ (s.neg n)]
  refine (PrimeAvoidanceOnCover.pi_frame x.u hZ hW (one_mem _) (detP_sc y.one hT) ?_).symm
  rw [← e]
  funext w
  simp [actF]

theorem RefinedBoundarySequence.last (s : RefinedBoundarySequence y ζ δ χ d) (hN : StandardSequenceProperties) (hP : CharactersAndPoints) [IsQuasiCompactSeparated y.y.Y] [LocallyOfFiniteType y.y.g]
    {w : Γ(y.y.Y, y.U₁)} (hw : y.IsSectionRatio₃ w) (hwd : d w ≠ 0) (d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ)
    (hd' : ∀ t : Γ(y.y.Y, y.U₁), d' (restrictSection₂ inf_le_left t) = d t) (t : Γ(x.XC, x.U)) :
    d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t := by
  obtain ⟨_, hx, _⟩ := (hP y.y.Y y.y.g y.U₁).2.2.1 w (y.U₁ ⊓ y.U₂) inf_le_left hw.1
  obtain ⟨N, x', e⟩ := hx (y.y.q₂.appLE x.U _ inf_le_right t)
  have a1 : d x' = d w ^ N * d' (y.y.q₂.appLE x.U _ inf_le_right t) := by
    rw [← hd' x', e, map_mul, map_pow, hd' w]
  have hval : ∀ n, evalAt _ y.U₁ (s.hy n) x' = evalAt _ y.U₁ (s.hy n) w ^ N * evalAt _ _ (s.h₂ n) t := fun n => by
    have h3 : ⊤ ≤ (y.u'.π y.j' (actF y.g.val (standardFrame (ζ n))) ≫ y.y.q₂) ⁻¹ᵁ x.U := by
      rw [s.q₂_pt hN n]; exact s.h₂ n
    have i2 : ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame (ζ n))) ⁻¹ᵁ y.U₂ := by
      show ⊤ ≤ _ ⁻¹ᵁ (y.y.q₂ ⁻¹ᵁ x.U)
      rwa [← Scheme.Hom.comp_preimage]
    have i12 : ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame (ζ n))) ⁻¹ᵁ (y.U₁ ⊓ y.U₂) := fun p hp => ⟨s.hy n hp, i2 hp⟩
    have v1 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) i12 (s.hy n) x'
    have v2 := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ y.U₁) i12 (s.hy n) w
    have v3 := (UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp _ y.y.q₂ (U := x.U) (V := y.U₁ ⊓ y.U₂) inf_le_right i12 h3 t).symm.trans
      (PrimeAvoidanceOnCover.evalAt_congr (s.q₂_pt hN n) h3 (s.h₂ n) t)
    rw [← v1, ← v2, ← v3, ← UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow, ← UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul]
    exact congrArg _ e
  have a2 := tendsto_nhds_unique (s.dl x') (((s.dl w).pow N).mul (s.lim₂ t) |>.congr fun n => (hval n).symm)
  exact mul_left_cancel₀ (pow_ne_zero N hwd) (a1.symm.trans a2)

end Cex

open Cex in
theorem boundaryPointEstimates_of_adaptedSeries : EisensteinSeriesBoundaryValues → ExistsAdaptedSeries → StandardSequenceProperties → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties → AdaptedPullbackFinite → AdaptedFunctionsExist → BoundaryPointEstimates := by
  intro hE hZ hN hA hP hS hI hF hFn F _ _ _ x l c y ζ δ χ h w hζ hone hlim hw
  obtain ⟨⟨i1, i2, i3, i4, _⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, _⟩ := hY l c y
  have := i1
  have := i2
  have := i3
  have := i4
  have := j1
  have hs' : Smooth y.y.g := j2.smooth
  have hlft : LocallyOfFiniteType y.y.g := inferInstance
  obtain ⟨ν, h2, hν, hl2⟩ := path_lim' x hN hS hA y.ParameterPos (y.ι y.j') y.uni hζ hone χ h hlim
  have hneg : ∀ m, IsNeg (actF y.g.val (standardFrame (ζ m))) := fun m => neg_fr hN y.uni (std_dom hζ m)
  have hy1 : ∀ m, ⊤ ≤ y.u'.π y.j' (actF y.g.val (standardFrame (ζ (ν m)))) ⁻¹ᵁ y.U₁ := fun m =>
    (up_in y _ (hneg _)).2 (h _)
  obtain ⟨d, ν₂, hν₂, hd⟩ := d_ex y hF (fun m => hneg (ν m)) χ (fun m => h (ν m))
    (fun t => (hlim t).comp hν.tendsto_atTop) hy1
  have s : RefinedBoundarySequence y (fun m => ζ (ν (ν₂ m))) δ χ d :=
    { std := std_comp (std_comp hζ hν) hν₂
      one := hone
      neg := fun m => hneg _
      h := fun m => h _
      lim := fun t => (hlim t).comp (hν.comp hν₂).tendsto_atTop
      hy := fun m => hy1 _
      dl := hd
      h₂ := fun n => h2 (ν₂ n)
      lim₂ := fun t => (hl2 t).comp hν₂.tendsto_atTop }
  have hwd := s.w_ne hN hS hw
  obtain ⟨L, m, β, hβ, hβd⟩ := s.beta_ex hE hZ hN hS hFn
  refine ⟨d, L, m, β, s.comp_pull, hwd, hβ, hβd, fun σ hσ => ⟨β, fun h0 => hβd ?_⟩,
    fun d' hd' t => s.last hN hP hw hwd d' hd' t⟩
  have e : d (show Γ(y.y.Y, y.U₁) from y.sig σ β - β) = d (y.sig σ β) - d β := map_sub d _ _
  rw [e, s.sig_zero hE hN hS hβ σ hσ, zero_sub] at h0
  simpa using h0
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (IntegralOfBoundedOnLines RingTheoreticFiniteness ZariskiMainTheoremChart tCpt koecherPrinciple_of_proper_finite_maps tPt tSec tVal)
theorem coreC_of' (hqa : ZariskiMainTheoremChart) (h3 : RingTheoreticFiniteness) (eis : EisensteinSeriesBoundaryValues) (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (aeis : EisensteinSeriesAreSections) (aform : SectionsAreForms)
    (afam : ExistsSectionFamily) (atop : UniformisationContinuousOpen) (abr : BranchLiftsWithMonodromy) (aint : IntegralOfBoundedOnLines) : CoreC :=
  have good := tGood standardSequenceProperties_holds atop aint tPt tSec hqa (koecherPrinciple_of_proper_finite_maps tCpt)
  have inst := tInst standardSequenceProperties_holds
  have fin := tFinY standardSequenceProperties_holds tSec good inst tPt
  have fn := tFun standardSequenceProperties_holds aeis tPt tSec inst
  coreC_of standardSequenceProperties_holds afam aint tVal h3 tPt good (boundaryCharactersAreLimits_of_standardSequence standardSequenceProperties_holds atop tPt tSec) adaptedCorrespondenceSituation_holds inst fin fn
    (boundaryPointEstimates_of_adaptedSeries eis nz standardSequenceProperties_holds atop tPt tSec inst fin fn) (boundaryEquationsFromCuspForms_of_sectionsAreForms standardSequenceProperties_holds aform atop tPt tSec inst)
    (analyticBoundaryDecay_of_arcDecay standardSequenceProperties_holds arc abr atop tPt tSec inst)
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (algebraicity_integral ringTheoreticFiniteness_holds tQA)
theorem coreC_of₂ (eis : EisensteinSeriesBoundaryValues) (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (aeis : EisensteinSeriesAreSections) (afam : ExistsSectionFamily) (abr : BranchLiftsWithMonodromy) : CoreC :=
  coreC_of' tQA ringTheoreticFiniteness_holds eis nz arc aeis (sectionsAreForms_of_holomorphic piHol') afam alTop' abr algebraicity_integral
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem coreC_of₃ (nz : ExistsAdaptedSeries) (arc : CuspFormArcDecay) (fam : SeriesFamilyNoCommonZero)
    (nzi : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsCMField F], InteriorNonvanishingSeparation F) : CoreC :=
  have h := algebraic_section_properties eisensteinSeriesBoundaryValues_holds (fun F _ _ _ => majorant_polynomial_growth_along_disc F) (fun F _ _ _ => free_and_properly_discontinuous F) fam nzi
  coreC_of₂ eisensteinSeriesBoundaryValues_holds nz arc h.1 h.2.2.1 h.2.2.2.2.1
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem coreC : CoreC := coreC_of₃ existsAdaptedSeries_holds cuspFormArcDecay_holds seriesFamilyNoCommonZero_holds fun F _ _ _ => nzIAll F
end UnitaryCusps
end
section
set_option linter.unusedSectionVars false
open NumberField
namespace UnitaryCusps
variable [IwahoriModel.Rank]
theorem mainAbs : MainAbs := by
  intro F _ _ _ l R _ _ _ _ _ X XC _ f _ ω fC b u 𝒞 c hd hb hS hA
  obtain ⟨r, hr, H⟩ := UniformisedCompactification.spreadAll l (unitaryDomainDim F) R X f ω 𝒞 c XC fC b hb (coreC F l R X XC f ω fC b u 𝒞 c hd hb hS hA)
  exact ⟨r, hr, fun κ _ _ ρ hρ Z h a ha m s hm hs hc =>
    UniformisedCompactification.assembleAll l (unitaryDomainDim F) R X f ω 𝒞 c κ ρ Z h a ha (H κ ρ hρ Z h a ha) m s hm hs hc⟩
theorem siegAll (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) : SiegAll F := sgA F hU
theorem piLocAll : PiLoc := piLoc fun F _ _ _ => free_and_properly_discontinuous F
end UnitaryCusps
end
section
open CategoryTheory Limits AlgebraicGeometry
namespace UnitaryCusps
namespace FiniteEtaleCoverOfOpen
theorem covOf {Y Z : EtaleCohomologyTheory.SmallScheme₂} (U₀ : Z.Opens) (π₀ : Y ⟶ U₀.toScheme) [IsFinite π₀] [Etale π₀] :
    CovOf (π₀ ≫ U₀.ι) U₀ := by
  have h : IsPullback (𝟙 Y) π₀ (π₀ ≫ U₀.ι) U₀.ι := IsPullback.of_horiz_isIso_mono ⟨by simp⟩
  refine ⟨inferInstance, by simp, ?_⟩
  have h' := isPullback_morphismRestrict (π₀ ≫ U₀.ι) U₀
  have e : (π₀ ≫ U₀.ι) ∣_ U₀ = (h'.flip.isoIsPullback _ _ h).hom ≫ π₀ := (IsPullback.isoIsPullback_hom_snd _ _ h'.flip h).symm
  rw [e]; infer_instance
end FiniteEtaleCoverOfOpen
variable [IwahoriModel.Rank]
theorem mainCov_of (hA : AssembleY) (hY : YConv) : MainCov := by
  intro F _ _ _ l R _ _ _ _ _ X XC _ f _ ω fC b u 𝒞 c hd hb hS hAd
  obtain ⟨r, hr, H⟩ := UniformisedCompactification.spreadAll l (unitaryDomainDim F) R X f ω 𝒞 c XC fC b hb (coreC F l R X XC f ω fC b u 𝒞 c hd hb hS hAd)
  refine ⟨r, hr, fun κ _ _ ρ hρ Z h a ha m s hm hs hc =>
    ⟨UniformisedCompactification.assembleAll l (unitaryDomainDim F) R X f ω 𝒞 c κ ρ Z h a ha (H κ ρ hρ Z h a ha) m s hm hs hc, fun hl Y π₀ _ _ hcv => ?_⟩⟩
  obtain ⟨_, _⟩ := DerivedPatching.NoetherianFibreSpreading.fib_inst ha
  have : Smooth f := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) f
  have : LocallyOfFiniteType h := MorphismProperty.of_isPullback ha (inferInstance : LocallyOfFiniteType f)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  exact hY l (unitaryDomainDim F) Y Z _ π₀ (hA l (unitaryDomainDim F) R X f ω 𝒞 c κ ρ Z h a hl ha (H κ ρ hρ Z h a ha) m s hm hs hc Y _
    (FiniteEtaleCoverOfOpen.covOf _ π₀) hcv)
end UnitaryCusps
end
section
namespace UnitaryCusps
theorem assembleYAll : AssembleY :=
  assembleY (aCoreL rDesc localisedInvariantsComparison₂ sCov) sFin sNorm (kzL rNorm rBase (rIter rPow) sCst)
theorem mainCov [IwahoriModel.Rank] : MainCov := mainCov_of assembleYAll yConv
end UnitaryCusps
end
