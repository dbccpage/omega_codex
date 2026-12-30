import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltAndAinf
import Gln.PadicHodgeTheory.DeRham.Tilt.Theta

set_option maxHeartbeats 200000

noncomputable section

open WittVector

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def inc : DeRhamLocal.PadicAlgClIntegers₃ p →+* PadicHodge.PadicComplexIntegers₃ p := (DeRhamLocal.toC p).codRestrict _ fun a => (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 (DeRhamLocal.norm_toPadicComplex_le_one a)

theorem inc_smul (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ p) (a : DeRhamLocal.PadicAlgClIntegers₃ p) : inc p (g • a) = PadicHodge.σO g (inc p a) :=
  Subtype.ext (PadicHodge.σC_coe g a.val).symm

theorem mk_pow_eq_iff {n : ℕ} {x y : PadicHodge.PadicComplexIntegers₃ p} :
    Ideal.Quotient.mk (Ideal.span {(p : PadicHodge.PadicComplexIntegers₃ p)} ^ n) x = Ideal.Quotient.mk _ y ↔ ‖x.val - y.val‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [Ideal.Quotient.eq, PadicHodge.mem_span_p_pow_iff_norm_le, DeRhamLocal.norm_p_C]
  rfl

theorem mk_eq_iff {x y : PadicHodge.PadicComplexIntegers₃ p} :
    Ideal.Quotient.mk (Ideal.span {(p : PadicHodge.PadicComplexIntegers₃ p)}) x = Ideal.Quotient.mk _ y ↔ ‖x.val - y.val‖ ≤ (p : ℝ)⁻¹ := by
  have := mk_pow_eq_iff (n := 1) (x := x) (y := y)
  rwa [Ideal.Quotient.eq, pow_one, pow_one, ← Ideal.Quotient.eq] at this

theorem bijective_inc : Function.Bijective (DeRhamLocal.modMap p (inc p)) := by
  refine ⟨fun a b h => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact DeRhamLocal.ThetaAux.mk_eq_iff.2 ((mk_eq_iff (x := inc p a) (y := inc p b)).1 h)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, near⟩ := DeRhamLocal.exists_norm_sub_toPadicComplex_le ((PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).1 y.2) (DeRhamLocal.ThetaAux.q_pos (p := p))
    exact ⟨Ideal.Quotient.mk _ a, ((mk_eq_iff (x := y) (y := inc p a)).2 near).symm⟩

theorem exists_tilt : ∃ v : PadicHodge.Fl p →+* DeRhamLocal.Flat p, Function.Surjective v ∧
    ∀ x n, DeRhamLocal.modMap p (inc p) (PreTilt.coeff n (v x)) = PreTilt.coeff n x := by
  obtain ⟨ε, eq⟩ : ∃ ε : ModP (DeRhamLocal.PadicAlgClIntegers₃ p) p ≃+* ModP (PadicHodge.PadicComplexIntegers₃ p) p, ∀ a, DeRhamLocal.modMap p (inc p) a = ε a :=
    ⟨.ofBijective _ bijective_inc, fun _ => rfl⟩
  exact ⟨DeRhamLocal.tiltMap ε.symm.toRingHom, fun x => ⟨DeRhamLocal.tiltMap ε.toRingHom x, Perfection.ext fun _ => ε.symm_apply_apply _⟩,
    fun _ _ => (eq _).trans (ε.apply_symm_apply _)⟩

theorem exists_ainf : ∃ u : PadicHodge.Ainf p →+* DeRhamLocal.Ainf p, Function.Surjective u ∧ (∀ a, u a ∈ DeRhamLocal.kerTheta p ↔ PadicHodge.θ p a = 0) ∧
    (∀ c, u (algebraMap ℤ_[p] _ c) = DeRhamLocal.zW p c) ∧ ∀ g a, u (PadicHodge.σA g a) = WittVector.map (DeRhamLocal.flatMap g) (u a) := by
  obtain ⟨v, onto, coeff⟩ := exists_tilt (p := p)
  have value (a : PadicHodge.Ainf p) : DeRhamLocal.theta p (WittVector.map v a) = (PadicHodge.θ p a).val := by
    refine DeRhamLocal.ThetaAux.hom_ext (f := (DeRhamLocal.theta p).comp (WittVector.map v)) (g := (algebraMap (PadicHodge.PadicComplexIntegers₃ p) ℂ_[p]).comp (PadicHodge.θ p))
      (fun a => DeRhamLocal.norm_theta_le _) (fun a => (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).1 (PadicHodge.θ p a).2) (fun a => ?_) a
    obtain ⟨b, hb, -⟩ := DeRhamLocal.exists_eq_teichmuller_add a
    refine ⟨_, b, hb, DeRhamLocal.ThetaAux.eq_of_near fun n => ?_⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v (a.coeff 0)))
    have near := (mk_pow_fontaineTheta n _).trans
      (DeRhamLocal.ThetaAux.thetaMod_teichmuller n (a.coeff 0) (inc p r) ((coeff _ n).symm.trans (congrArg _ hr.symm)))
    rw [RingHom.comp_apply, map_teichmuller]
    exact DeRhamLocal.ThetaAux.norm_sub_trans' (DeRhamLocal.norm_sharp_sub hr.symm) (mk_pow_eq_iff.1 near)
  refine ⟨WittVector.map v, map_surjective v onto, fun a => ?_, PadicHodge.wittVector_map_padicInt v,
    fun g a => WittVector.ext fun m => Perfection.ext fun n => bijective_inc.1 ?_⟩
  · rw [← DeRhamLocal.ker_theta, RingHom.mem_ker, value]
    exact ZeroMemClass.coe_eq_zero
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n (v (a.coeff m)))
    refine (coeff (PadicHodge.σF g (a.coeff m)) n).trans ?_
    change PadicHodge.σP g (PreTilt.coeff n (a.coeff m)) =
      DeRhamLocal.modMap p (inc p) (DeRhamLocal.modMap p (MulSemiringAction.toRingHom _ _ g) (PreTilt.coeff n (v (a.coeff m))))
    rw [← coeff (a.coeff m) n, ← hr]
    exact congrArg (Ideal.Quotient.mk _) (inc_smul g r).symm

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt
