import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMap
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.LeftAdjoint
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SectionExtension
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SurjectivityVanishing
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DirectImage

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X P : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {f : X ⟶ Spec (.of ℤ_[p])} {e : X ⟶ P}

abbrev eb (he : e ≫ π = f) : EtaleSheafToFunctor.GeometricFibre₂ f (φp p) ⟶ EtaleSheafToFunctor.GeometricFibre₂ π (φp p) := UnitarySimilitudeShimura.bcMap (φp p) e he

theorem eb_comp_pullback_fst (he : e ≫ π = f) : eb he ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e := pullback.lift_fst _ _ _

theorem eb_comp_pullback_snd (he : e ≫ π = f) : eb he ≫ pullback.snd _ _ = pullback.snd _ _ := (pullback.lift_snd _ _ _).trans (Category.comp_id _)

def ClosedPullbackDatum (he : e ≫ π = f) : EtaleSheafToFunctor.EtalePullbackFunctoriality.EtalePullbackDatum (AlgClosureEmbCompletion p) (AlgClosureEmbCompletion p) (ClosedSubschemeFunctor he) (eb he) :=
  EtaleSheafToFunctor.EtalePullbackFunctoriality.schemeMapPullbackDatum (AlgClosureEmbCompletion p) (AlgClosureEmbCompletion p) (RingHom.id ℤ_[p]) e (eb he) (RingHom.comp_id _) rfl (over_id he) (eb_comp_pullback_fst he) (eb_comp_pullback_snd he)

variable (f) in
abbrev ΦZ : EtaleCohomologyTheory.Sh ℤ_[p] (EtaleSheafToFunctor.GeometricFibre₂ f (φp p)) ⥤ Fab (TestObjectOverScheme (io p) f) := EtaleSheafToFunctor.Phi f (AlgClosureEmbCompletion p) ℤ_[p]

variable (f) in
abbrev FA' (k n : ℕ) : TestObjectOverScheme (io p) f ⥤ ModuleCat.{0} (Ainf p) := CategoryOfElements.π (pt (io p) f) ⋙ (cA p k n).F

def wz (he : e ≫ π = f) (k n : ℕ) : ClosedSubschemeFunctor he ⋙ (ΦZ π).obj (DirectImageZModPow p (eb he) n) ⟶ (ab (Ainf p)).obj (FA' f k n) :=
  (EtaleSheafToFunctor.EtalePullbackFunctoriality.tau (ClosedPullbackDatum he) ℤ_[p]).app (DirectImageZModPow p (eb he) n) ≫ (ΦZ f).map (κz p (eb he) n) ≫ EtaleSheafToFunctor.w (AlgClosureEmbCompletion p) n ≫ uA (pt (io p) f) k n

theorem onto_phi {k : ℕ} (hk : 0 < k) (F : EtaleCohomologyTheory.Sh ℤ_[p] (EtaleSheafToFunctor.GeometricFibre₂ f (φp p))) : Onto (WittModKerThetaPowOver (pt (io p) f) k) ((ΦZ f).obj F) := fun c ε hε => by
  obtain ⟨τ, hτ, rfl⟩ := WittModKerThetaPow.idem hk c.1 ε hε
  obtain ⟨c', u, hu, s, kr, -⟩ := exists_piece hk _ c τ hτ
  exact ⟨c', u, hu, phi_surjective (AlgClosureEmbCompletion p) ℤ_[p] F u (hτ.map c.1.sh) s kr⟩

def IsNu {k n : ℕ} (he : e ≫ π = f) (𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)) {E : Fab (TestObjectOverScheme (io p) π)}
    (w : ClosedSubschemeFunctor he ⋙ E ⟶ (ab (Ainf p)).obj (FA' f k n)) (ν : ClosedSubschemeFunctor he ⋙ 𝒯.T.obj E ⟶ (ab (Ainf p)).obj (FA' f k n)) : Prop :=
  ∀ (c : TestObjectOverScheme (io p) f) (a : (WittModKerThetaPow p k).obj c.1) (m : E.obj ((ClosedSubschemeFunctor he).obj c)),
    (ν.app c).hom (𝒯.tm E ((ClosedSubschemeFunctor he).obj c) a m) = ULift.up (toPeriodQuotient c.1 k n a * (show AA c.1 k n from ((w.app c).hom m).down))

def IsMu {k n : ℕ} (𝒯 : Tens (WittModKerThetaPowOver (pt (io p) π) k)) {E : Fab (TestObjectOverScheme (io p) π)}
    (w : E ⟶ (ab (Ainf p)).obj (FA' π k n)) (μ : 𝒯.T.obj E ⟶ (ab (Ainf p)).obj (FA' π k n)) : Prop :=
  ∀ (c : TestObjectOverScheme (io p) π) (a : (WittModKerThetaPow p k).obj c.1) (m : E.obj c),
    (μ.app c).hom (𝒯.tm E c a m) = ULift.up (toPeriodQuotient c.1 k n a * (show AA c.1 k n from ((w.app c).hom m).down))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
