import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure

set_option autoImplicit false

open NumberField Matrix Polynomial Complex FontaineMazurTheory.Automorphy.CMFields ArchimedeanWeilGroup ArchimedeanWeilGroup.WeilGroupStructure

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
namespace Sign

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem conj_idempotent {P Q : Module.End ℂ V} (p : IsIdempotentElem P) (q : IsIdempotentElem Q) (t : P.trace ℂ V = Q.trace ℂ V) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v, P (e v) = e (Q v) := by
  replace p := LinearMap.IsIdempotentElem.isProj_range P p
  replace q := LinearMap.IsIdempotentElem.isProj_range Q q
  rw [p.trace, q.trace, Nat.cast_inj] at t
  have k := P.finrank_range_add_finrank_ker.trans Q.finrank_range_add_finrank_ker.symm
  have s {R : Module.End ℂ V} (h : LinearMap.IsProj (LinearMap.range R) R) (x) :
      R (Submodule.prodEquivOfIsCompl _ _ h.isCompl x) = Submodule.prodEquivOfIsCompl _ _ h.isCompl (x.1, 0) := by
    simp [h.map_id _ x.1.2]
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ q.isCompl).symm ≪≫ₗ (LinearEquiv.ofFinrankEq _ _ t.symm).prodCongr (.ofFinrankEq _ _ (by omega)) ≪≫ₗ
    Submodule.prodEquivOfIsCompl _ _ p.isCompl, (Submodule.prodEquivOfIsCompl _ _ q.isCompl).surjective.forall.2 fun x => ?_⟩
  rw [s q]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, s p, LinearEquiv.prodCongr_apply, map_zero]

theorem conj_involution {f g : Module.End ℂ V} (a : f * f = 1) (b : g * g = 1) (t : f.trace ℂ V = g.trace ℂ V) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ v, f (e v) = e (g v) := by
  have i {f : Module.End ℂ V} (a : f * f = 1) : IsIdempotentElem ((2 : ℂ)⁻¹ • (1 + f)) := by
    simp only [IsIdempotentElem, smul_mul_smul_comm, mul_add, add_mul, one_mul, mul_one, a]
    module
  obtain ⟨e, h⟩ := conj_idempotent (i a) (i b) (by simp only [map_smul, map_add, t])
  exact ⟨e, fun v => by simpa using h v⟩
end

theorem involution {F ι : Type} [Field F] {τ : F →+* ℂ} {r : ℕ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin r → ℂ)} {b p q} (H : IsHodgeBasis a b p q)
    (j : ArchimedeanLanglandsParameter.W τ) (hj : j.1 = quatJUnit) (A : Multiset ι) (w : ι → ℤ) (T : ι → ℂ)
    (tr : ∀ x : ArchimedeanLanglandsParameter.W τ, ¬ InC x.1 → (a x).trace ℂ _ = (A.map fun π => (‖x.1.val‖ : ℂ) ^ w π * T π).sum) :
    ∃ α : Module.End ℂ (Fin r → ℂ), (∀ i, α (b i) = I ^ (-p i + -q i) • a j (b i)) ∧ α * α = 1 ∧ α.trace ℂ _ = (A.map fun π => I ^ w π * T π).sum := by
  let z : ℂˣ := .mk0 2 two_ne_zero
  have c : Commute j (toW τ z) := Subtype.ext (by
    have := j_mul z
    rwa [show star z = z from Units.ext (by simp [z]), ← hj] at this)
  have all (Q : ℂ[X]) : Commute (a j) (aeval (a (toW τ z)) Q) ∧ (a j * aeval (a (toW τ z)) Q).trace ℂ _ = (A.map fun π => Q.eval (2 ^ w π) * T π).sum := by
    induction Q using Polynomial.induction_on' with
    | add P Q x y => exact ⟨map_add (aeval (a (toW τ z))) P Q ▸ x.1.add_right y.1, by simp only [map_add, mul_add, x.2, y.2, eval_add, add_mul, Multiset.sum_map_add]⟩
    | monomial n u =>
      have v : (j * toW τ (z ^ n)).1 = quatJUnit * complexUnitToQuat (z ^ n) := hj ▸ rfl
      rw [aeval_monomial, ← Algebra.smul_def]
      refine ⟨((c.map a).pow_right n).smul_right u, ?_⟩
      rw [mul_smul_comm, map_smul, ← map_pow, ← map_pow, ← map_mul, tr _ fun h => not_both h (by rw [v, j_mul]; exact inJ_complexUnitToQuat_mul_quatJUnit _), v, smul_eq_mul,
        ← Multiset.sum_map_mul_left, Units.val_mul, norm_mul, norm_j, norm_complexUnitToQuat]
      simp [z, mul_assoc, ← zpow_natCast, ← _root_.zpow_mul, mul_comm (n : ℤ)]
  obtain ⟨P, hP⟩ : ∃ P : ℂ[X], ∀ n ∈ (Finset.univ.image fun i => -p i + -q i) ∪ (A.map w).toFinset, P.eval (2 ^ n) = I ^ n :=
    ⟨_, fun n => Lagrange.eval_interpolate_at_node (v := fun n : ℤ => (2 : ℂ) ^ n) (fun n => I ^ n) fun m _ n _ h =>
      zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using congrArg norm h)⟩
  have d (i) : aeval (a (toW τ z)) P (b i) = I ^ (-p i + -q i) • b i := by
    rw [← hP _ (by simp)]
    refine Module.End.aeval_apply_of_mem_apply_eq_smul ?_
    rw [H _ 2 rfl, zpow_add₀ two_ne_zero, star_ofNat]
  refine ⟨a j * aeval (a (toW τ z)) P, fun i => by rw [Module.End.mul_apply, d, map_smul], b.ext fun i => ?_,
    (all P).2.trans (congrArg _ (Multiset.map_congr rfl fun π m => by rw [hP _ (Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ m)))]))⟩
  rw [(all P).1.symm.mul_mul_mul_comm, ← map_mul]
  simp only [Module.End.mul_apply, d, map_smul, H (j * j) (-1) (by rw [Subgroup.coe_mul, hj, j_sq]; rfl), smul_smul, star_neg, star_one,
    ← zpow_add₀ (neg_ne_zero.2 (one_ne_zero' ℂ)), ← mul_zpow]
  simp

theorem member {φ : RealParameter₃} {w : ℤ} {h : Multiset ℤ} (e : AutomorphicRepresentationsGL.restrictRealParameterToComplex φ = h.map fun b => (w - 2 * b, -(w : ℂ) / 2)) :
    (∀ x, ¬ InC x → trR φ x = (‖x.val‖ : ℂ) ^ (-w) * (φ.map traceOfJ).sum) ∧ I ^ w * (φ.map traceOfJ).sum = I ^ (-w) * (φ.map traceOfJ).sum := by
  have k (o u s) (m : (Sum.inl (o, u), s) ∈ φ) : 2 * ((s : ℂ) + u * I) = (-w : ℤ) ∧ I ^ w = I ^ (-w) := by
    have n : ((0 : ℤ), (s : ℂ) + u * I) ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex φ := Multiset.mem_bind.2 ⟨_, m, Multiset.mem_singleton_self _⟩
    obtain ⟨b, -, y⟩ := Multiset.mem_map.1 (e ▸ n)
    obtain ⟨y, y'⟩ := Prod.mk.inj y
    refine ⟨by rw [← y']; push_cast; ring, ?_⟩
    rw [sub_eq_zero.1 y, _root_.zpow_neg, _root_.zpow_mul, zpow_two, I_mul_I, ← _root_.inv_zpow, inv_neg_one]
  simp only [← Multiset.sum_map_mul_left]
  refine ⟨fun x n => (ite_eq_right n).trans (congrArg _ (Multiset.map_congr rfl ?_)), congrArg _ (Multiset.map_congr rfl ?_)⟩ <;> rintro ⟨⟨o, u⟩ | c, s⟩ m
  · rw [Sum.elim_inl, (k o u s m).1, cpow_intCast]
    cases o <;> simp [traceOfJ]
  · simp [traceOfJ]
  · rw [(k o u s m).2]
  · simp [traceOfJ]

end Sign

theorem st_sign : St_sign := by
  rintro F _ _ k _ σ θ ⟨J, h, c⟩ ℓ r _ ι ρ ψ A wt has ex _ b p q e g j H rfl conj hj
  refine ⟨AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply conj), fun C two t => ?_⟩
  obtain ⟨g, rfl⟩ := θ.surjective g
  have real := InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.IsReal.comp σ.toRingHom conj.isReal_comp)
  have sign := ex.sign ⟨_, real⟩ (e.comp J.toRingHom) g (congrArg InfinitePlace.mk (RingHom.ext fun x => congrArg e (h x)))
    (RingHom.ext fun x => (RingHom.congr_fun conj (J x)).trans (congrArg e (c g x)))
  obtain ⟨⟨u, hu, -⟩, W⟩ := ex.weights (ι.symm.toRingHom.comp (e.comp J.toRingHom))
  obtain ⟨a, -, W⟩ := W u hu
  rw [show ι.toRingHom.comp ((ι.symm.toRingHom.comp (e.comp J.toRingHom)).comp (algebraMap k _)) = (e.comp (algebraMap F _)).comp σ.toRingHom from
    RingHom.ext fun x => (ι.apply_symm_apply _).trans (congrArg e (h x))] at W
  replace W π m := Sign.member ((dite_eq_left real).symm.trans (W π m))
  obtain ⟨α, v, s, t'⟩ := Sign.involution H j (Units.ext hj) A (-wt ·) (fun π => ((π.f.parR ⟨_, real⟩).map traceOfJ).sum) fun x n => by
    rw [((has.2 _).1 real).2, ← Multiset.map_congr rfl fun π m => (W π m).1 _ n]
    simp only [trR, ite_eq_right n, Model.family, LocalLanglandsTheory.realParameter, Multiset.map_bind, Multiset.sum_bind]
  obtain ⟨X, x⟩ := Sign.conj_involution (f := toLinAlgEquiv' C) (by rw [← map_mul, two, map_one]) s
    ((C.trace_toLin'_eq.trans (t.trans sign)).trans ((congrArg _ (Multiset.map_congr rfl fun π m => (W π m).2)).trans t'.symm))
  have m (y) : (GeneralLinearGroup.toLin.symm (.ofLinearEquiv X)).val *ᵥ y = X y := LinearMap.toMatrix'_mulVec X.toLinearMap y
  exact ⟨_, fun i => by rw [m, m, ← map_smul, ← v, ← x, toLinAlgEquiv'_apply]⟩

end MainClauses.ArithmeticGeometry.Place
