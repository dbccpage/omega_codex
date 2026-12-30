import Gln.Results.AllFields.WeilDeligneOperations.GrothendieckFixedFrobenius
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Kronecker FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.FunctorialOperations.Local MainClauses.ArithmeticGeometry.FunctorialOperations.WeilDeligneOperations
open CharactersWithLocalConditions (Fld IsFrob)

variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n m : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n) (v : AutomorphicTensorProduct.Pl F)

theorem exists_lift : ∃ φ : (ptV F v).W →* Gal(Qb/F), ∀ w, (φ w).restrictScalars ℚ = w := by
  choose φ h using fun w : (ptV F v).W => ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := F) (loc_Gal ((weil.le (ptV F v)).2 w.2))
  exact ⟨.mk' φ fun a b => AlgEquiv.restrictScalars_injective ℚ ((h _).trans (congrArg₂ (· * ·) (h a) (h b)).symm), h⟩

def onWeil : (ptV F v).W →* GL (Fin n) ℂ :=
  (GeneralLinearGroup.map σ.toRingHom).comp ((ρ.comp i.autCongr.toMonoidHom).comp (exists_lift v).choose)

theorem map_exp {M : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)} (nil : IsNilpotent M) (c) :
    σ.toRingHom.mapMatrix (IsNilpotent.exp (c • M)) = NormedSpace.exp (σ c • M.map σ.toRingHom) := by
  have e : σ.toRingHom.mapMatrix (c • M) = σ c • M.map σ.toRingHom := Matrix.ext fun _ _ => map_mul σ _ _
  obtain ⟨K, z⟩ := (nil.smul c).map σ.toRingHom.mapMatrix
  rw [IsNilpotent.map_exp (nil.smul c), IsNilpotent.exp_eq_sum z, ← e, Model.exp_eq z]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast]

variable {i σ ρ v} {V V' : ComplexWeilDeligne (ptV F v) n} (away : (ℓ : 𝓞 F) ∉ v.asIdeal)
include away

omit [Fact ℓ.Prime] in
theorem not_mem : (ℓ : CharactersWithLocalConditions.Zb) ∉ (ptV F v).P := fun h => away ((ptV F v).ov.le (Ideal.mem_comap.2 (by rwa [map_natCast])))

theorem isComplexWeilDeligneOf_iff : IsComplexWeilDeligneOf i σ ρ v V ↔ ∃ Φ t, IsFrob F (ptV F v).P Φ⁻¹ ∧ IsTameInertiaHom F (ptV F v).P t ∧ With Φ (fun s => σ (t s)) (onWeil i σ ρ v) V := by
  have key (U : WeilDeligneRep₂ F (ptV F v).P (PadicAlgCl ℓ) n) (w : (ptV F v).W) (c) : matrixOf (ρ.comp i.autCongr.toMonoidHom) w = U.ρ w * IsNilpotent.exp (c • U.N) ↔
      (onWeil i σ ρ v w).val = (U.map σ.toRingHom).ρ w * NormedSpace.exp (σ c • (U.map σ.toRingHom).N) := by
    rw [← (exists_lift v).choose_spec w, ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict, ← σ.mapMatrix.injective.eq_iff, map_mul]
    exact Iff.of_eq (congrArg₂ Eq rfl (congrArg (_ * ·) (map_exp σ U.nil c)))
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨Φ, t, a, b, c⟩ := (hU.resolve_right fun h => away h.1).2
    exact ⟨Φ, t, a, b, fun j s hs w e => (key U w _).1 (c j s hs w e)⟩
  · rintro ⟨Φ, t, a, b, c⟩
    obtain ⟨U, rfl⟩ : ∃ U : WeilDeligneRep₂ F (ptV F v).P (PadicAlgCl ℓ) n, U.map σ.toRingHom = V := ⟨V.map σ.symm.toRingHom, by
      obtain ⟨r, N, _, _, _⟩ := V
      refine (WeilDeligneRep₂.mk.injEq ..).mpr ⟨MonoidHom.ext fun w => Matrix.ext fun _ _ => σ.apply_symm_apply _, Matrix.ext fun _ _ => σ.apply_symm_apply _⟩⟩
    exact ⟨U, .inl ⟨away, Φ, t, a, b, fun j s hs w e => (key U w _).2 (c j s hs w e)⟩, rfl⟩

theorem iso_of (h : IsComplexWeilDeligneOf i σ ρ v V) (h' : IsComplexWeilDeligneOf i σ ρ v V') : V.Iso V' := by
  obtain ⟨U, hU, rfl⟩ := h
  obtain ⟨U', hU', rfl⟩ := h'
  have := (ptV F v).max
  obtain ⟨X, a, b⟩ := iso_of_isAttachedWeilDeligne (not_mem away) (hU.resolve_right fun h => away h.1).2 (hU'.resolve_right fun h => away h.1).2
  have key {A B : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)} (e : X.val * A = B * X.val) :=
    (map_mul σ.toRingHom.mapMatrix ..).symm.trans ((congrArg σ.toRingHom.mapMatrix e).trans (map_mul σ.toRingHom.mapMatrix ..))
  exact ⟨GeneralLinearGroup.map σ.toRingHom X, key a, fun w => key (b w)⟩

theorem exists_same (h : IsComplexWeilDeligneOf i σ ρ v V) {Φ : GQ} {t : GQ → PadicAlgCl ℓ} (a : IsFrob F (ptV F v).P Φ⁻¹) (b : IsTameInertiaHom F (ptV F v).P t) :
    ∃ U : ComplexWeilDeligne (ptV F v) n, U.Iso V ∧ With Φ (fun s => σ (t s)) (onWeil i σ ρ v) U := by
  obtain ⟨Φ', t', a', b', c'⟩ := (isComplexWeilDeligneOf_iff away).1 h
  have := (ptV F v).max
  obtain ⟨κ, k⟩ := exists_kummer_character₃ (not_mem away)
  obtain ⟨d, ne, e⟩ := k.prop (k := F) (not_mem away) b
  obtain ⟨d', -, e'⟩ := k.prop (k := F) (not_mem away) b'
  obtain ⟨U, u⟩ := c'.scale (t' := fun s => σ (t s)) (c := σ (d' / d)) fun s hs => by
    refine (congrArg σ ?_).trans (map_mul σ (t s) (d' / d))
    rw [e s hs, e' s hs, mul_right_comm, mul_div_cancel₀ _ ne]
  obtain ⟨_, u'⟩ := exists_with (x := ptV F v) (t := fun s => σ (t s)) a u.inertia (u.each a')
  exact ⟨_, iso_of away ((isComplexWeilDeligneOf_iff away).2 ⟨Φ, t, a, b, u'⟩) h, u'⟩

omit away in
theorem isT_restrict {x y : Pt} {s : GQ} (o : Ov x y s) {t : GQ → PadicAlgCl ℓ} (h : IsTameInertiaHom x.k x.P t) : IsTameInertiaHom y.k y.P fun g => t (s⁻¹ * g * s) := by
  obtain ⟨add, cont, a, mem, ne⟩ := h
  have up {g} (k : g ∈ LocalInertiaGroup y.k y.P) := o.memI.1 (o.leI k)
  refine ⟨fun g k g' k' => ?_, cont.comp (by fun_prop) fun g k => up k, ?_⟩
  · exact (congrArg t (by group)).trans (add _ (up k) _ (up k'))
  · have := y.fd
    obtain ⟨j, pos, gal⟩ := exists_pow_Gal y.k (s * a * s⁻¹)
    have pow (j : ℕ) : t (a ^ (j + 1)) = ((j + 1 : ℕ) : PadicAlgCl ℓ) * t a := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [_root_.pow_succ, add _ (pow_mem mem _) _ mem, ih]
        push_cast
        ring
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have e : s⁻¹ * (s * a * s⁻¹) ^ (j + 1) * s = a ^ (j + 1) := by rw [conj_pow]; group
    refine ⟨_, ⟨(o.memI.2 (e ▸ pow_mem mem _)).1, gal⟩, ?_⟩
    beta_reduce
    rw [e, pow]
    exact mul_ne_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) ne

omit away in
theorem exists_conj {K : Fld} [NumberField K] (j : Qb ≃ₐ[K] AlgebraicClosure K) {h : F ≤ K} {res} (r : IsRestriction h res) {w : AutomorphicTensorProduct.Pl K} {s : GQ} (mem : s ∈ CharactersWithLocalConditions.Gal F) :
    ∃ Z, ∀ (g : (ptV K w).W) (g' : (ptV F v).W), (g' : GQ) = s⁻¹ * g * s → onWeil j σ (ρ.comp res) w g = Z * onWeil i σ ρ v g' * Z⁻¹ := by
  obtain ⟨J, base, comm⟩ := r
  obtain ⟨s, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict mem
  let γ : Gal(AlgebraicClosure F/F) := { (i.symm.trans s).toRingEquiv.trans (j.toRingEquiv.trans J.symm) with
    commutes' := fun a => J.symm_apply_eq.2 ((congrArg j ((i.symm.trans s).commutes a)).trans ((j.commutes (IntermediateField.inclusion h a)).trans (base a).symm)) }
  refine ⟨GeneralLinearGroup.map σ.toRingHom (ρ γ), fun g g' e => ?_⟩
  have a := (exists_lift w).choose_spec g
  have b := ((exists_lift v).choose_spec g').trans e
  have key : res (j.autCongr ((exists_lift w).choose g)) * γ = γ * i.autCongr ((exists_lift v).choose g') := AlgEquiv.ext fun z => J.injective (by
    change J (res _ (J.symm (j (s (i.symm z))))) = J (J.symm (j (s (i.symm (i ((exists_lift v).choose g' (i.symm z)))))))
    rw [comm, J.apply_symm_apply, J.apply_symm_apply, i.symm_apply_apply]
    change j ((exists_lift w).choose g (j.symm (j _))) = _
    rw [j.symm_apply_apply]
    exact congrArg j ((AlgEquiv.congr_fun a _).trans ((s.apply_symm_apply _).symm.trans (congrArg s (AlgEquiv.congr_fun b (i.symm z)).symm))))
  rw [eq_mul_inv_iff_mul_eq]
  exact (map_mul ((GeneralLinearGroup.map σ.toRingHom).comp ρ) ..).symm.trans ((congrArg _ key).trans (map_mul ((GeneralLinearGroup.map σ.toRingHom).comp ρ) ..))

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
