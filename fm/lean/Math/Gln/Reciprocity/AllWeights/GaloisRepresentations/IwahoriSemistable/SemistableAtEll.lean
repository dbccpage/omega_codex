import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnramifiedDescent
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.CrystallineAtEmbedding
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.EmbeddingIndependence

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

theorem fixes_of_trivial (periods : Above.IsPeriodsOf M W e A) (h : TrivialOnInertia W) {g} (k : Periods.restrict e g ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P) :
    Fixes (fun g => M (Periods.restrict e g)) g A := by
  have := x.max
  have eq := periods.weil_eq ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup k⟩ g 0 rfl (isFrobeniusPow_zero.2 k.1)
  rw [h ⟨_, WeilDeligneTheory.localInertiaGroup_le_weilGroup k⟩ k, up_one, Matrix.mul_one, weil_zero] at eq
  exact eq

theorem span_eq_top_of_trivial (ext : Above.IsExtended (CharactersWithLocalConditions.Gal x.k) M) (frame : Frame fun g => M (Periods.restrict e g))
    (periods : Above.IsPeriodsOf M W e A) (h : TrivialOnInertia W) :
    Submodule.span (PeriodRing ℓ) {d : Fin r → PeriodRing ℓ |
      ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → weilAction (fun g => M (Periods.restrict e g)) 0 g d = d} = ⊤ := by
  obtain ⟨f, Φ, G⟩ := exists_generates x periods.mem_iff
  obtain ⟨I', f', Φ', G'⟩ := exists_generates_top x.max periods.mem_iff
  have key := Descent.span_eq_top' (ρ := fun g => M (Periods.restrict e g)) (Γ := (CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e))
    ((congrArg M (map_one (Periods.restrict e))).trans ext.one)
    (fun g a k b => (congrArg M (map_mul (Periods.restrict e) g k)).trans (ext.mul _ (Subgroup.mem_comap.1 a) _ (Subgroup.mem_comap.1 b))) G G' frame
    (periods.smooth.mono fun g k => ⟨Subgroup.mem_comap.2 k.1, k.2⟩) (fun g k => fixes_of_trivial periods h k) periods.free
  first | simpa only [Subgroup.mem_comap] using key | exact key

end

theorem exists_isSemistable (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R)
    (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) (h : TrivialOnInertia V) :
    ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e z‖ < 1) ∧ IsSemistable R e := by
  obtain ⟨e, A, periods⟩ := Above.exists_isPeriodsOf hV
  obtain ⟨frame⟩ := nonempty_frame cont dR e
  have same : (WeilDeligneTheory.ptV F v).k = F := rfl
  have key := span_eq_top_of_trivial (x := WeilDeligneTheory.ptV F v) (by first | (rw [same]; exact isExtended_matrixOf R) | exact isExtended_matrixOf R) frame periods h
  refine ⟨e, periods.mem_iff, ?_⟩
  unfold IsSemistable
  first | simpa only [same] using key | exact key

theorem trivial_of_isSemistable (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R) {H ι b}
    (hV : IsFontaineWith (x := WeilDeligneTheory.ptV F v) (matrixOf R) V e H ι b) (h : IsSemistable R e) : TrivialOnInertia V := by
  obtain ⟨A⟩ := nonempty_frame cont dR e
  obtain ⟨lift, lifts, isWeil⟩ := exists_lift hV.mem_iff
  have near (y) : ∀ᶠ g in 𝓝 1, weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g (b y) = b y :=
    Filter.mem_of_superset H.mem_nhds_one fun g hg => fixed_of_mem (hV.range_eq.le ⟨y, rfl⟩) hg
  have all {S T : Matrix (Fin r) (Fin r) (PeriodRing ℓ)} (k : ∀ d,
      (∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F → weilAction (fun g => matrixOf R (Periods.restrict e g)) 0 g d = d) → S *ᵥ d = T *ᵥ d) (d) :
      S *ᵥ d = T *ᵥ d :=
    (Submodule.span_le (p := LinearMap.eqLocus S.mulVecLin T.mulVecLin)).2 (fun d m => k d m) (h.ge Submodule.mem_top)
  refine fun g mem => ext_iff_mulVec.2 fun y => hV.injective ?_
  · have inertia (z : CharactersWithLocalConditions.Zb) : g.val⁻¹ • z - z ^ ℓ ^ 0 ∈ (WeilDeligneTheory.ptV F v).P := by
      rw [pow_zero, pow_one]
      exact (inv_mem mem).1 z
    have w := isWeil (φ := g) inertia
    rw [← hV.action_eq g (lift g) 0 (lifts g) inertia, weilAction_eq_mulVec A (near y) w, one_mulVec,
      all (T := 1) fun d fixed => ?_, one_mulVec]
    rw [← weilAction_eq_mulVec A ((eventually_mem F e).mono fixed) w, one_mulVec]
    exact fixed _ ((lifts g).symm ▸ mem.2)

theorem IsSemistable.move {e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (h : IsSemistable R e) (same : ∀ z : 𝓞 F, ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 ↔
    ‖e' (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1) : IsSemistable R e' := by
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
    refine Submodule.subset_span fun g hg => ?_
    obtain ⟨a, ha⟩ : ∃ a : Gal(CharactersWithLocalConditions.Qb/F), a.restrictScalars ℚ = Periods.restrict e' g :=
      ⟨AlgEquiv.ofRingEquiv (f := (Periods.restrict e' g).toRingEquiv) hg, rfl⟩
    have moved : Periods.restrict e (γ⁻¹ * g * γ) = (s⁻¹ * a * s).restrictScalars ℚ := AlgEquiv.ext fun x => e.injective <| γ.injective <| by
      rw [Periods.restrict_apply, ← conj]
      change γ (γ.symm (g (γ (e x)))) = e' (s (s.symm (a.restrictScalars ℚ (s x))))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, ha, Periods.restrict_apply, conj]
    have fixed : weilAction (fun _ => matrixOf R (Periods.restrict e (γ⁻¹ * g * γ))) 0 (γ⁻¹ * g * γ) d = d :=
      k (γ⁻¹ * g * γ) (moved ▸ fun x => (s⁻¹ * a * s).commutes x)
    rw [moved, matrixOf_restrictScalars] at fixed
    change weilAction (fun _ => matrixOf R (Periods.restrict e' g)) 0 g _ = _
    conv_rhs => rw [← fixed]
    rw [← ha, matrixOf_restrictScalars, action_action, action_action, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    simp only [← mul_assoc, mul_inv_cancel, one_mul]

theorem trivial_iff_isSemistable (cont : Continuous R) (dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ R)
    (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) (along : IsOver v e) : TrivialOnInertia V ↔ IsSemistable R e := by
  have same {e₀ : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (k : ∀ z : CharactersWithLocalConditions.Zb, z ∈ (WeilDeligneTheory.ptV F v).P ↔ ‖e₀ z‖ < 1) (z : 𝓞 F) :
      ‖e₀ (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1 :=
    (k (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV F v).ov z).trans (along z))
  refine ⟨fun u => ?_, fun c => ?_⟩
  · obtain ⟨_, k, c⟩ := exists_isSemistable cont dR hV u
    exact c.move (same k)
  · obtain ⟨_, _, _, _, hV⟩ := hV
    exact trivial_of_isSemistable cont dR hV (c.move fun z => (same hV.mem_iff z).symm)

end ReciprocityAllWeights.LocalGlobalCompatibility
