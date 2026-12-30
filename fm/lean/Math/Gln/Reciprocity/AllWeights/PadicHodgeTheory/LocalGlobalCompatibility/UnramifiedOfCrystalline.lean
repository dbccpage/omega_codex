import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.PeriodFrame

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

open Topology

theorem isUnramifiedWeilDeligne_of_isCrystalline (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) {H ι b}
    (hV : IsFontaineWith (x := WeilDeligneTheory.ptV F v) (matrixOf R) V e H ι b) (h : IsCrystalline R e) : IsUnramifiedWeilDeligne V := by
  obtain ⟨A⟩ := nonempty_frame cont dR e
  obtain ⟨lift, lifts, isWeil⟩ := exists_lift hV.mem_iff
  have near (y) : ∀ᶠ g in 𝓝 1, weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g (b y) = b y :=
    Filter.mem_of_superset H.mem_nhds_one fun g hg => fixed_of_mem (hV.range_eq.le ⟨y, rfl⟩) hg
  have all {S T : Matrix (Fin r) (Fin r) (PeriodRing ℓ)} (k : ∀ d, monodromy ℓ (Fin r) d = 0 →
      (∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g d = d) → S *ᵥ d = T *ᵥ d) (d) :
      S *ᵥ d = T *ᵥ d :=
    (Submodule.span_le (p := LinearMap.eqLocus S.mulVecLin T.mulVecLin)).2 (fun d m => k d m.1 m.2) (h.ge Submodule.mem_top)
  refine ⟨ext_iff_mulVec.2 fun y => hV.injective ?_, fun g mem => ext_iff_mulVec.2 fun y => hV.injective ?_⟩
  · rw [← hV.monodromy_eq, monodromy_eq_mulVec A (near y), zero_mulVec, map_zero, all (T := 0) fun d zero fixed => ?_, zero_mulVec]
    rw [← monodromy_eq_mulVec A ((eventually_mem F e).mono fixed), zero, zero_mulVec]
  · have inertia (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ 0 ∈ (WeilDeligneTheory.ptV F v).P := by
      rw [pow_zero, pow_one]
      exact (inv_mem mem).1 z
    have w := isWeil (φ := g) inertia
    rw [← hV.action_eq g (lift g) 0 (lifts g) inertia, weilAction_eq_mulVec A (near y) w, one_mulVec,
      all (T := 1) fun d _ fixed => ?_, one_mulVec]
    rw [← weilAction_eq_mulVec A ((eventually_mem F e).mono fixed) w, one_mulVec]
    exact fixed _ ((lifts g).symm ▸ mem.2)

end ReciprocityAllWeights.LocalGlobalCompatibility
