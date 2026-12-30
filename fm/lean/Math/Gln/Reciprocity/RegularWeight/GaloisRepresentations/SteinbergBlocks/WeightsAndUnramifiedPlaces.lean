import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum

open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SemistableCompatibility.SteinbergAutomorphicWeights
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]

theorem isRegularHodgeTate_steinbergWeights (m : ℕ) : DworkFamily.IsRegularHodgeTate 2 (stW p m) := fun j => by
  refine ⟨?_, by simp [stW]⟩
  simp only [stW, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true]
  omega

theorem infinitesimalCharacter_eq_map_steinbergWeights (ι : Ql p ≃+* ℂ) {m : ℕ} {a : (k →+* ℂ) → Fin 2 → ℤ} (hl : ∀ τ, a τ 0 = m ∧ a τ 1 = -m)
    {P : Cusp k (Fin 2)} (hw : P.Wt a) (j : Qb →+* Ql p) :
    P.inf (PolarisedDeformation.rsC k (ι.toRingHom.comp j)) = (stW p m j).map fun b : ℤ => ((1 : ℤ) : ℂ) / 2 - (b : ℂ) := by
  rw [(hw _).2]
  simp [stW, Fin.univ_val_map, (hl _).1, (hl _).2, AutomorphicRepresentationsGL.rhoB]
  change (_ ::ₘ {_} : Multiset ℂ) = _
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, Multiset.pair_comm]
  congr 2 <;> norm_num; ring

theorem map_exW_eq_steinbergWeights (ι : Ql p ≃+* ℂ) {m : ℕ} {a : (k →+* ℂ) → Fin 2 → ℤ} (hl : ∀ τ, a τ 0 = m ∧ a τ 1 = -m) :
    (fun j => Finset.univ.val.map (NonPolarizableAndCovers.exW (a (NonPolarizableAndCovers.emb ι k j)))) = stW p m := by
  funext j
  simp [stW, Fin.univ_val_map, NonPolarizableAndCovers.exW, (hl _).1, (hl _).2]
  change (_ ::ₘ {_} : Multiset ℤ) = _
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, Multiset.pair_comm]

theorem deRham_steinberg_weight (hG : NonPolarizableAndCovers.GeoPol2) (ι : Ql p ≃+* ℂ) {m : ℕ} {a : (k →+* ℂ) → Fin 2 → ℤ} (hl : ∀ τ, a τ 0 = m ∧ a τ 1 = -m)
    {P : Cusp k (Fin 2)} (rc : P.IsRegularAlgebraicConjSelfDual) (wt : P.Wt a) {r : Rep 2 (Ol p)} (at' : NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι P r) : DrW k (stW p m) r := by
  intro Q hQ hp
  obtain ⟨u, vQ, eQ⟩ : ∃ u : Pl k, ∃ vQ : UnitarySimilitudeShimura.Over k u, vQ.P = Q := ⟨(PolarisedDeformation.pt k Q hQ).v, ⟨Q, hQ, rfl⟩, rfl⟩
  subst eQ
  have e := hG k p ι 1 P a r le_rfl rc wt at' u vQ ((UnitarySimilitudeShimura.Cg.nat_over vQ p).2 hp)
  have x := map_exW_eq_steinbergWeights (p := p) ι hl
  unfold NonPolarizableAndCovers.ExD at e
  exact x ▸ e

theorem atP_of_attached_semisimple (ι : Ql p ≃+* ℂ) {P : Cusp k (Fin 2)} {r : Rep 2 (Ol p)} (att : AutomorphyLifting.E.IsAttachedHalfExponent P ι (AutomorphyLifting.E.hf 2) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)) : NonPolarizableAndCovers.IsAttachedAlmostEverywhere ι P r := by
  obtain ⟨rep, B, hB⟩ := att
  exact ⟨rep, ss, AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB⟩

theorem splitAe (I : SpectralInputs) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) {w : Pl k}
    {lam : Pl k → Multiset ℂ} (off : D.Off Y {w, cP w} lam) {P : Cusp k (Fin 2)} (bc : D.IsUnitaryBaseChange₃ Y P)
    (ι : Ql p ≃+* ℂ) {r : Rep 2 (Ol p)}
    (hatt : ∀ (u : Pl k) (v : UnitarySimilitudeShimura.Over k u), u ≠ w → u ≠ cP w → cP u ≠ u → u ∉ ovP k p →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial 2 u (lam u))) :
    ∀ᶠ u in cofinite, cP u ≠ u → (P.loc u).Sph ∧ ∀ v : UnitarySimilitudeShimura.Over k u, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial 2 u (AutomorphicTensorProduct.sat (P.loc u))) := by
  have fS : (({w, cP w} : Set (Pl k)) ∪ ovP k p).Finite := (Set.toFinite _).union AttachedGaloisRepresentation.finite_placesOver₄
  refine fS.eventually_cofinite_notMem.mono fun u hu hs => ?_
  have hu' : u ∉ ({w, cP w} : Set (Pl k)) := fun h => hu (Or.inl h)
  have h1 : u ≠ w := fun e => hu' (by simp [e])
  have h2 : u ≠ cP w := fun e => hu' (by simp [e])
  have h3 : u ∉ ovP k p := fun h => hu (Or.inr h)
  obtain ⟨ρ, a, b, e⟩ := off u hu' hs
  obtain ⟨s', e'⟩ := AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hs a (bc.2.2 u hs)) b
  refine ⟨s', fun v => ?_⟩
  rw [e', e]
  exact hatt u v h1 h2 hs h3

theorem sphAway (I : SpectralInputs) (fd : PolarisedDeformation.Fd k) {l : AlgebraicWeight₂ (A0 k 1)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    {w : Pl k} {lam : Pl k → Multiset ℂ} (off : D.Off Y {w, cP w} lam) {P : Cusp k (Fin 2)} (bc : D.IsUnitaryBaseChange₃ Y P) :
    ∀ Q : Ideal Zb, Q.IsMaximal → ∀ v : UnitarySimilitudeShimura.Over k w, ¬ Same (PolarisedDeformation.kp k) v.P Q → PolarisedDeformation.Sph P Q := by
  intro Q hQ v hns
  refine ⟨hQ, ?_⟩
  suffices h : ∀ u : Pl k, (PolarisedDeformation.pt k Q hQ).v = u → (P.loc u).Sph from h _ rfl
  intro u ew
  have oQ : TameTaylorWilesSystems.Ov u Q := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists u Q).2 ⟨hQ, ew⟩
  have ov : TameTaylorWilesSystems.Ov w v.P := ⟨v.max, v.ov.symm⟩
  have kle : PolarisedDeformation.kp k ≤ k := inf_le_left
  by_cases hi : cP u = u
  · exact bc.2.1 u hi
  by_cases h1 : u = w
  · exact absurd (TameTaylorWilesSystems.UnitaryFormTowers.same_mono kle (TameTaylorWilesSystems.TaylorWilesLevels.same_of_over ov (h1 ▸ oQ))) hns
  by_cases h2 : u = cP w
  · exfalso
    obtain ⟨c, hc⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
    have cc : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
    have ck : c ∈ Gal (PolarisedDeformation.kp k) := PolarisedDeformation.kb.conj_mem hc
    have o := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul oQ ck (fd.1.cx c hc)
    rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, h2, AutomorphyLiftingStatement.cPl_cPl] at o
    have s1 := TameTaylorWilesSystems.UnitaryFormTowers.same_mono kle (TameTaylorWilesSystems.TaylorWilesLevels.same_of_over ov o)
    have s2 : Same (PolarisedDeformation.kp k) (c • Q) Q := ⟨c, ck, by rw [smul_smul, cc, one_smul]⟩
    exact hns (TameTaylorWilesSystems.UnitaryFormTowers.same_trans s1 s2)
  have hu' : u ∉ ({w, cP w} : Set (Pl k)) := by simp [h1, h2]
  obtain ⟨ρ, a, b, e⟩ := off u hu' hi
  exact (AttachedGaloisRepresentation.sat_eq I a.1 (AttachedGaloisRepresentation.uniq I D irr hi a (bc.2.2 u hi)) b).1
end SemistableCompatibility.SteinbergAutomorphicWeights
