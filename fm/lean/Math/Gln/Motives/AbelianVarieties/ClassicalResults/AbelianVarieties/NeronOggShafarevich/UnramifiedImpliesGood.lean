import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GoodReductionLemmas
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField NeronModelInfra GoodReductionJacobian MainClauses.AbelianCuspForms

section
variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} {M : X.Modules}

theorem GeomAmple.pullback (h : GeomAmple f M) (φ : R →+* S) {g : Y ⟶ Spec (.of S)} {q : Y ⟶ X}
    (hq : IsPullback q g f (Spec.map (CommRingCat.ofHom φ))) : GeomAmple g ((Scheme.Modules.pullback q).obj M) := fun k _ _ ψ Z f' c hc => by
  have t := hc.paste_horiz hq
  rw [← Spec.map_comp] at t
  exact (h k (ψ.comp φ) Z f' _ t).of_iso ((Scheme.Modules.pullbackComp c q).app M).symm

theorem GeomAmple.tensorPow (h : GeomAmple f M) (n : ℕ) : GeomAmple f (M.tensorPow (n + 1)) := fun k _ _ ψ Z f' c hc =>
  (PSections.finiteBySections_tensorPow (h k ψ Z f' c hc) n).of_iso (Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 c M (n + 1)).some.symm
end

theorem descend (am : LAmple) (sp : LSpecial) (ge : LGenerate) (fi : LFinite) (ra : LRational) (pa : LPatch) (gr : LGroup) {R K : Type} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (D : DenseExtension R K) (A : AbelianVariety K)
    (A' : AbelianVariety D.K') (q : A'.X.left ⟶ A.X.left) (hq : IsBaseChange (algebraMap K D.K') A.X A'.X q) (h : HasModel D.R' A') : HasModel R A := by
  obtain ⟨𝒜, p, hp⟩ := h
  obtain ⟨𝓛, i, a⟩ := am K A
  obtain ⟨𝓝, i', a', ⟨e⟩⟩ := sp D.R' D.K' A' 𝒜 p _ hp (i.pullback q) (a.pullback _ hq.isPullback)
  have i₃ : (𝓛.tensorPow 3).IsInvertible := i.tensorPow_monoidalV2 3
  obtain ⟨N, 𝔓, 𝔔, w⟩ := ra R K D _ _ _ A.X.hom A'.X.hom 𝒜.X.hom q p (𝓛.tensorPow 3) 𝓝 hq.isPullback hp.isPullback i₃ i'
    ⟨(Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 q 𝓛 3).some ≪≫ e.symm⟩ (ge _ 𝒜 𝓝 i' a')
  have := fi K _ _ _ N 𝔓 i₃ (a.tensorPow 2)
  have := fi _ _ _ _ N 𝔔 i' a'
  have : Smooth (𝔔.toProj ≫ ProjSpace.π D.R' N) := by rw [𝔔.toProj_π]; infer_instance
  obtain ⟨Z, s, u, w', h₁, h₂, h₃⟩ := pa R K D _ _ _ _ _ _ _ _ _ _ _ 𝔓.toProj 𝔔.toProj A'.X.hom q p (ProjSpace.isPullback_map R K N)
    (ProjSpace.isPullback_map R D.R' N) (by rw [𝔓.toProj_π]; exact hq.isPullback) (by rw [𝔔.toProj_π]; exact hp.isPullback) w
  rw [𝔓.toProj_π] at h₁
  rw [𝔔.toProj_π] at h₂
  exact gr R K D A A' 𝒜 q p Z s u w' hq hp h₁ h₂ h₃

def Hard : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (v : Place K),
  {m : ℕ | ↑m ∉ v.asIdeal ∧ TorsionUnramifiedAt A m v}.Infinite → GoodReductionAt A v

theorem hard_of (co : LComplete) (st : LSplit) (he : LHensel) (am : LAmple) (sp : LSpecial) (ge : LGenerate) (fi : LFinite) (ra : LRational)
    (pa : LPatch) (gr : LGroup) : Hard := by
  intro K _ _ A v h
  have := PModel.isDiscreteValuationRing v
  obtain ⟨D⟩ := co (ringAt v) K
  obtain ⟨g, hg, -⟩ := dimension K A
  obtain ⟨A', q, hq, -⟩ := base_change.1 K D.K' (algebraMap K D.K') A.X
  refine descend am sp ge fi ra pa gr D A A' q hq (he (ringAt v) K D A A' q g hq hg fun c => ?_)
  obtain ⟨n, ⟨h₁, h₂⟩, lt⟩ := h.exists_gt c
  refine ⟨n, lt, ?_, st K A v g n hg (by omega) h₂⟩
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast, ← map_natCast (GoodReductionLemmas.toResidue v),
    GoodReductionLemmas.toResidue_eq_zero]
  exact h₁

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
