import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FontaineTateTwist
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.FrobeniusPolynomials

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

open scoped Pointwise in
theorem exists_conj {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra K Ω] {e e' : Ω →+* PadicAlgCl ℓ}
    (same : ∀ z : 𝓞 K, ‖e (algebraMap K Ω z)‖ < 1 ↔ ‖e' (algebraMap K Ω z)‖ < 1) :
    ∃ (s : Gal(Ω/K)) (γ : PeriodRingTheory.GalK ℚ_[ℓ]), ∀ x, e' (s x) = γ (e x) := by
  have : IsGalois K Ω := .tower_top_of_isGalois ℚ K Ω
  obtain ⟨I, max, mem, iff⟩ := exists_ideal e
  obtain ⟨I', max', -, iff'⟩ := exists_ideal e'
  obtain ⟨s, rfl⟩ : ∃ s : Gal(Ω/K), I' = s • I := DeRham.Purity.exists_smul_eq_of_liesOver (I := I.under (𝓞 K)) ⟨rfl⟩
    ⟨Ideal.ext fun z => (iff (algebraMap (𝓞 K) (𝓞 Ω) z)).trans ((same z).trans (iff' (algebraMap (𝓞 K) (𝓞 Ω) z)).symm)⟩
  obtain ⟨d, hd⟩ : ∃ d : Gal(Ω/ℚ), ∀ x, e (d x) = e' (s x) := by
    let _ := e.toAlgebra
    exact ⟨(e'.comp (s : Ω →+* Ω)).toRatAlgHom.restrictNormal' Ω, (e'.comp (s : Ω →+* Ω)).toRatAlgHom.restrictNormal_commutes Ω⟩
  let 𝔓 : Parameters.PrimeAbove Ω ⟨ℓ, Fact.out⟩ := ⟨I, max, mem⟩
  have keeps : d ∈ 𝔓.group := inv_mem_iff.1 <| 𝔓.mem_group_iff.2 fun x => by
    rw [inv_inv]
    refine (iff _).trans (.trans ?_ ((iff' (s • x)).symm.trans Ideal.smul_mem_pointwise_smul_iff))
    exact iff_of_eq (congrArg (‖·‖ < 1) (hd x))
  obtain ⟨γ, hγ⟩ := Embedding.exists_restrict_eq (𝔓 := 𝔓) ⟨e, rfl, iff⟩ ⟨d, keeps⟩
  exact ⟨s, γ, fun x => by rw [← hd, ← Periods.restrict_apply, show Periods.restrict e γ = d from hγ]⟩

section

variable (X Y : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (g h : PeriodRingTheory.GalK ℚ_[ℓ]) (d : Fin r → PeriodRing ℓ)

theorem action_apply (a) : weilAction (fun _ => X) 0 g d a = ∑ b, X a b • act g (d b) := by rw [weilAction_apply, weil_zero]

theorem action_action : weilAction (fun _ => X) 0 g (weilAction (fun _ => Y) 0 h d) = weilAction (fun _ => X * Y) 0 (g * h) d :=
  funext fun a => by
    simp only [action_apply, map_sum, map_smul, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, act_mul, AlgHom.mul_apply, mul_smul]
    exact Finset.sum_comm

theorem action_one : weilAction (fun _ => (1 : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ))) 0 1 d = d :=
  funext fun a => by simp [action_apply, Matrix.one_apply]

theorem action_smul (c : PeriodRing ℓ) : weilAction (fun _ => X) 0 g (c • d) = act g c • weilAction (fun _ => X) 0 g d :=
  funext fun a => by simp only [action_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_smul_comm]

theorem monodromy_action : monodromy ℓ (Fin r) (weilAction (fun _ => X) 0 g d) = weilAction (fun _ => X) 0 g (monodromy ℓ (Fin r) d) :=
  funext fun a => by
    change der ℓ (weilAction (fun _ => X) 0 g d a) = _
    simp only [action_apply, map_sum, map_smul, der_act]
    rfl

end

theorem IsCrystalline.move {e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (h : IsCrystalline R e) (same : ∀ z : 𝓞 F, ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 ↔
    ‖e' (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1) : IsCrystalline R e' := by
  obtain ⟨s, γ, conj⟩ := exists_conj same
  refine top_le_iff.1 fun z _ => ?_
  obtain ⟨y, rfl⟩ : ∃ y, weilAction (fun _ => (R s).val) 0 γ y = z := ⟨weilAction (fun _ => (R s⁻¹).val) 0 γ⁻¹ z, by
    rw [action_action, ← Units.val_mul, ← map_mul, mul_inv_cancel, mul_inv_cancel, map_one, Units.val_one, action_one]⟩
  have mem := h.ge (Submodule.mem_top (x := y))
  clear * - mem conj
  induction mem using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [action_smul]; exact Submodule.smul_mem _ _ a
  | mem d k =>
    refine Submodule.subset_span ⟨by rw [monodromy_action, k.1, map_zero], fun g hg => ?_⟩
    obtain ⟨a, ha⟩ : ∃ a : Gal(CharactersWithLocalConditions.Qb/F), a.restrictScalars ℚ = Periods.restrict e' g :=
      ⟨AlgEquiv.ofRingEquiv (f := (Periods.restrict e' g).toRingEquiv) hg, rfl⟩
    have moved : Periods.restrict e (γ⁻¹ * g * γ) = (s⁻¹ * a * s).restrictScalars ℚ := AlgEquiv.ext fun x => e.injective <| γ.injective <| by
      rw [Periods.restrict_apply, ← conj]
      change γ (γ.symm (g (γ (e x)))) = e' (s (s.symm (a.restrictScalars ℚ (s x))))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ha, Periods.restrict_apply, conj]
    have fixed : weilAction (fun _ => matrixOf R (Periods.restrict e (γ⁻¹ * g * γ))) 0 (γ⁻¹ * g * γ) d = d :=
      k.2 (γ⁻¹ * g * γ) (moved ▸ fun x => (s⁻¹ * a * s).commutes x)
    rw [moved, matrixOf_restrictScalars] at fixed
    change weilAction (fun _ => matrixOf R (Periods.restrict e' g)) 0 g _ = _
    conv_rhs => rw [← fixed]
    rw [← ha, matrixOf_restrictScalars, action_action, action_action, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]

end ReciprocityAllWeights.LocalGlobalCompatibility
