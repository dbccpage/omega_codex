import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodFrame
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FrobeniusInertiaGeneration

open PeriodRingTheory Topology Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

set_option maxHeartbeats 400000

section

variable {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {W : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

theorem fixes_of_inertia (periods : Above.IsPeriodsOf M W e A) (h : IsUnramifiedWeilDeligne W) {g} (k : Periods.restrict e g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) :
    Fixes (fun g => M (Periods.restrict e g)) g A := by
  have := x.max
  have eq := periods.weil_eq ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup k⟩ g 0 rfl (isFrobeniusPow_zero.2 k.1)
  rw [h.2 ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup k⟩ k, up_one, Matrix.mul_one, weil_zero] at eq
  exact eq

theorem span_eq_top_of_periods (ext : Above.IsExtended (CharactersWithLocalConditions.Gal x.k) M) (frame : Frame fun g => M (Periods.restrict e g))
    (periods : Above.IsPeriodsOf M W e A) (h : IsUnramifiedWeilDeligne W) :
    Submodule.span (PeriodRing ℓ) {d : Fin r → PeriodRing ℓ | monodromy ℓ (Fin r) d = 0 ∧
      ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → weilAction (fun g => M (Periods.restrict e g)) 0 g d = d} = ⊤ := by
  obtain ⟨f, Φ, G⟩ := exists_generates x periods.mem_iff
  obtain ⟨I', f', Φ', G'⟩ := exists_generates_top x.max periods.mem_iff
  have flat : A.map (der ℓ) = 0 := by rw [periods.der_eq, h.1, map_zero, Matrix.mul_zero]
  have key := Descent.span_eq_top (ρ := fun g => M (Periods.restrict e g)) (Γ := (CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e))
    ((congrArg M (map_one (Periods.restrict e))).trans ext.one)
    (fun g a k b => (congrArg M (map_mul (Periods.restrict e) g k)).trans (ext.mul _ (Subgroup.mem_comap.1 a) _ (Subgroup.mem_comap.1 b))) G G' frame
    (periods.smooth.mono fun g k => ⟨Subgroup.mem_comap.2 k.1, k.2⟩) (fun g k => fixes_of_inertia periods h k) flat periods.free
  first | simpa only [Subgroup.mem_comap] using key | exact key

end

theorem exists_isCrystalline (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R)
    (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) (h : IsUnramifiedWeilDeligne V) :
    ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) ∧ IsCrystalline R e := by
  obtain ⟨e, A, periods⟩ := Above.exists_isPeriodsOf hV
  obtain ⟨frame⟩ := nonempty_frame cont dR e
  have same : (WeilDeligneTheory.ptV F v).k = F := rfl
  have key := span_eq_top_of_periods (x := WeilDeligneTheory.ptV F v) (by first | (rw [same]; exact isExtended_matrixOf R) | exact isExtended_matrixOf R) frame periods h
  refine ⟨e, periods.mem_iff, ?_⟩
  unfold IsCrystalline
  first | simpa only [same] using key | exact key

end ReciprocityAllWeights.LocalGlobalCompatibility
