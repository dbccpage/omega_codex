import Gln.Results.AllFields.SatoTateIndependence.FrobeniusDensity
import Gln.Results.AllFields.SatoTate.Main

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)
open Transfer (Grp)
open Joint (image toImage)

namespace System
variable {F : Type} [Field F] [NumberField F] [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)]
  {D D' : Datum} {k k' : Fld} [NumberField k] [NumberField k'] {σ : k ≃+* F} {σ' : k' ≃+* F} {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)}
  {γ : Grp D k →ₜ* AuxiliaryCompactGroup F} {γ' : Grp D' k' →ₜ* AuxiliaryCompactGroup F} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
  (P : Gb.Parameters rec D σ) (S : Gb.Sums ε rec D σ)
include P S

theorem isParameter_iff_same_frobenius_eigenvalues (P' : Gb.Parameters rec D' σ') (S' : Gb.Sums ε rec D' σ') {n ψ} {ρ : Param.Rep D k n} (ρ') (h : Gb.IsParameter σ ψ ρ) :
    Gb.IsParameter σ' ψ ρ' ↔ HasSameFrobeniusEigenvalues (sys σ γ) (sys σ' γ') ρ ρ' := by
  obtain ⟨i, a, f, -⟩ := (P.weak n ψ ρ).1 h
  have e := (S.satake n ψ ρ h).1 a f
  refine ⟨fun h' => (e.and ((S'.satake n ψ ρ' h').1 a f)).mono fun v c u u' x x' => (c.1 u x).trans (c.2 u' x').symm, fun t => (P'.weak n ψ ρ').2 ⟨i, a, f, ?_⟩⟩
  obtain ⟨ψ', h'⟩ := P'.automorphic n ρ'
  obtain ⟨-, a', f', unr⟩ := (P'.weak n ψ' ρ').1 h'
  filter_upwards [e, (S'.satake n ψ' ρ' h').1 a' f', t, unr] with v c c' t unr
  obtain ⟨u, x⟩ := S.frobenius v
  obtain ⟨u', x'⟩ := S'.frobenius v
  rwa [← c u x, t u u' x x', c' u' x']

omit [CompactSpace Gal(AlgebraicClosure F/F)] [T2Space Gal(AlgebraicClosure F/F)] [SecondCountableTopology Gal(AlgebraicClosure F/F)] P in
theorem dense {d} (r : Param.Rep D k d) {O : Set (U d)} {z} (o : IsOpen O) (m : r z ∈ O) : ∃ᶠ v in cofinite, ∃ u y, Gb.IsFrobenius σ v u ∧ r (y * u * y⁻¹) ∈ O := by
  choose u f using S.frobenius
  have law := (S.single d r).1 u f
  have := law.compact
  have : ContinuousMul (U d) := (Joint.unitaryIsGroup d).toContinuousMul
  have : ContinuousInv (U d) := (Joint.unitaryIsGroup d).toContinuousInv
  have := Name.secondU d
  have := Name.subGroup (image r)
  let _ := borel (image r)
  have : BorelSpace (image r) := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Law.Indep.exists_haar (image r)
  refine (frequently (G := ⟨image r⟩) μ (law.logarithmic μ) (o.preimage continuous_subtype_val) (g₀ := toImage r z) m).mono fun v ⟨y, q⟩ => ?_
  obtain ⟨_, n, w, rfl⟩ := mem_closure_iff.1 y.2 _ (o.preimage ((continuous_id.mul (continuous_const (y := r (u v)))).mul continuous_inv)) q
  exact ⟨u v, w, f v, by rw [map_mul, map_mul, map_inv]; exact n⟩

theorem isSys (l : D.IsLanglands) (t : Along σ θ γ) : IsSys (sys σ γ) := by
  obtain ⟨J, lies, e⟩ := exists_chart t
  refine ⟨S.frobenius, fun d r O z => dense S r, fun g => ?_, fun d r fin => ?_⟩
  · obtain ⟨g, rfl⟩ := (FunctorialLifts.galOf lies).surjective g
    obtain ⟨z, rfl⟩ := D.gal.subgroupComap_surjective _ D.onto g
    exact ⟨z, e z⟩
  obtain ⟨ψ, A, -, h⟩ := P.automorphic d r
  obtain ⟨-, one, -, two⟩ := (globalCorrespondence.2.2 D l k).galois d A r h
  obtain ⟨a, ⟨un, N, _, ker⟩, q⟩ := two.1 (one.2 fin)
  have : ContinuousMul (U d) := (Joint.unitaryIsGroup d).toContinuousMul
  let b : Gal k →* U d := a.codRestrict _ fun g => Matrix.mem_unitaryGroup_iff'.2 (un g)
  have c : Continuous b := continuous_of_continuousAt_one b (continuousAt_const.congr (mem_of_superset ((N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (one_mem (Gal N)))
    fun g m => (Subtype.ext (ker g m) : b g = 1).symm))
  refine ⟨⟨b.comp (FunctorialLifts.galOf lies).symm.toMonoidHom, c.comp (FunctorialLifts.continuous_galOf_symm lies)⟩, ContinuousMonoidHom.ext fun z => Subtype.ext ?_⟩
  exact (Param.mat_coe r z).symm.trans ((q z).trans (congrArg a ((FunctorialLifts.galOf lies).eq_symm_apply.2 (e z).symm)))

end System
open _root_.SectionsAndComplements.Close.Gr.Two.System

theorem s_system : St_system := fun F _ _ _ _ _ D D' k k' _ _ σ σ' θ θ' γ γ' l l' t t' => by
  obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
  obtain ⟨P, S, -⟩ := (Gb.satoTate a ε rec L F).2.2.2 D l k σ
  obtain ⟨P', S', -⟩ := (Gb.satoTate a ε rec L F).2.2.2 D' l' k' σ'
  refine ⟨⟨isSys P S l t, isSys P' S' l' t', fun d r => ?_, fun d r' => ?_, fun d a => ?_⟩, fun n ψ ρ ρ' => isParameter_iff_same_frobenius_eigenvalues P S P' S' ρ'⟩
  · obtain ⟨ψ, h⟩ := P.automorphic d r
    exact ((P'.representation d ψ).1 ((P.representation d ψ).2 ⟨r, h⟩)).imp fun r' => (isParameter_iff_same_frobenius_eigenvalues P S P' S' r' h).1
  · obtain ⟨ψ, h⟩ := P'.automorphic d r'
    exact ((P.representation d ψ).1 ((P'.representation d ψ).2 ⟨r', h⟩)).imp fun r x => (isParameter_iff_same_frobenius_eigenvalues P S P' S' r' x).1 h
  · obtain ⟨ψ, h⟩ := P.automorphic d (a.comp γ)
    refine Eventually.mono ((isParameter_iff_same_frobenius_eigenvalues (γ := γ) (γ' := γ) P S P S _ h).1 h) fun v c u u' x x' => ?_
    obtain ⟨w, y, e⟩ := same_frobenius t t' x'
    exact (c u w x y).trans (congrArg (fun g => GeneralLinearForms.MainStatements₂.unitaryMatrixEigenvalues (a g)) e)

end SectionsAndComplements.Close.Gr.Two
