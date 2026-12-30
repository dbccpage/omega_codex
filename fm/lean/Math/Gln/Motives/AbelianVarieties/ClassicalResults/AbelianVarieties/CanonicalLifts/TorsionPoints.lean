import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat Family)
open VersalFamily (E)
open ComplexMultiplication (Mx Tor cls act point Induces Carries)
open SiegelFamily (Pts Frames)

namespace CalcAux

section
variable {κ : Type} {P Q R : κ → ℂ}

theorem refl (h : P ≠ 0) : Same P P := ⟨h, 1, (one_smul _ _).symm⟩

theorem coef (h : Same P Q) : ∃ c : ℂ, c ≠ 0 ∧ P = c • Q := by
  obtain ⟨h, c, rfl⟩ := h
  exact ⟨c, fun e => h (by rw [e, zero_smul]), rfl⟩

theorem symm (h : Same P Q) : Same Q P := by
  obtain ⟨c, hc, e⟩ := coef h
  refine ⟨fun z => h.1 (by rw [e, z, smul_zero]), c⁻¹, ?_⟩
  rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem trans (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨h, c, rfl⟩ := h
  obtain ⟨-, d, rfl⟩ := h'
  exact ⟨h, c * d, smul_smul _ _ _⟩

theorem smul_left {c : ℂ} (hc : c ≠ 0) (h : P ≠ 0) : Same (c • P) P := ⟨smul_ne_zero hc h, c, rfl⟩

theorem map (τ : ℂ →+* ℂ) (h : Same P Q) : Same (τ ∘ P) (τ ∘ Q) := by
  obtain ⟨h, c, rfl⟩ := h
  refine ⟨fun z => h (funext fun i => τ.injective ?_), τ c, funext fun i => by simp⟩
  simpa using congrFun z i

theorem minors (h : Same P Q) (i k : κ) : P i * Q k = P k * Q i := by
  obtain ⟨-, c, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem of_minors (hP : P ≠ 0) (hQ : Q ≠ 0) (h : ∀ i k, P i * Q k = P k * Q i) : Same P Q := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hQ
  have hk' : Q k ≠ 0 := hk
  refine ⟨hP, P k / Q k, funext fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  exact h i k

variable [Fintype κ] [DecidableEq κ]

theorem mul_inv {S : Type} [CommRing S] {γ : Matrix κ κ S} (h : IsUnit γ) : γ * γ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)

theorem inv_mul {S : Type} [CommRing S] {γ : Matrix κ κ S} (h : IsUnit γ) : γ⁻¹ * γ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)

theorem inv_unit {S : Type} [CommRing S] {γ : Matrix κ κ S} (h : IsUnit γ) : IsUnit γ⁻¹ :=
  ⟨⟨γ⁻¹, γ, inv_mul h, mul_inv h⟩, rfl⟩

theorem mulVec_ne {γ : Matrix κ κ ℂ} (h : IsUnit γ) (hP : P ≠ 0) : γ *ᵥ P ≠ 0 := fun z => hP (by
  rw [← one_mulVec P, ← inv_mul h, ← mulVec_mulVec, z, mulVec_zero])

theorem mulVec_same {γ : Matrix κ κ ℂ} (hγ : IsUnit γ) (h : Same P Q) : Same (γ *ᵥ P) (γ *ᵥ Q) := by
  refine ⟨mulVec_ne hγ h.1, ?_⟩
  obtain ⟨-, c, rfl⟩ := h
  exact ⟨c, mulVec_smul _ _ _⟩

omit [DecidableEq κ] in
theorem map_mulVec (τ : ℂ →+* ℂ) (γ : Matrix κ κ ℂ) (P : κ → ℂ) : γ.map τ *ᵥ (τ ∘ P) = τ ∘ (γ *ᵥ P) :=
  funext fun i => (RingHom.map_mulVec τ γ P i).symm
end

variable {g : ℕ}

theorem cls_surj (t : Tor g) : ∃ a, cls a = t := by
  choose a ha using fun i => QuotientAddGroup.mk_surjective (t i)
  exact ⟨a, funext ha⟩

theorem cls_add (a b : HomologyBasisIndex g → ℚ) : cls (a + b) = cls a + cls b := rfl

theorem cls_zero : cls (0 : HomologyBasisIndex g → ℚ) = 0 := rfl

theorem cls_eq {a b : HomologyBasisIndex g → ℚ} : cls a = cls b ↔ ∀ i, ∃ k : ℤ, a i - b i = k := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  show ((a i : ℚ) : AddCircle (1 : ℚ)) = (b i : ℚ) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

theorem act_cls (s : Mx g ℤ) (a : HomologyBasisIndex g → ℚ) : act s (cls a) = cls (intMat ℚ s *ᵥ a) := by
  funext i
  show ∑ k, s i k • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (a k)) =
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (∑ k, ((s i k : ℤ) : ℚ) * a k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← zsmul_eq_mul, map_zsmul]

def actHom (s : Mx g ℤ) : Tor g →+ Tor g where
  toFun := act s
  map_zero' := funext fun i => by simp [act]
  map_add' t t' := funext fun i => by simp [act, Finset.sum_add_distrib]

theorem act_add (s : Mx g ℤ) (t t' : Tor g) : act s (t + t') = act s t + act s t' := map_add (actHom s) t t'
theorem act_neg (s : Mx g ℤ) (t : Tor g) : act s (-t) = -act s t := map_neg (actHom s) t
theorem act_zero (s : Mx g ℤ) : act s 0 = 0 := map_zero (actHom s)
theorem act_nsmul (s : Mx g ℤ) (n : ℕ) (t : Tor g) : act s (n • t) = n • act s t := map_nsmul (actHom s) n t

theorem intMat_mul (S : Type) [Ring S] (s s' : Mx g ℤ) : intMat S (s * s') = intMat S s * intMat S s' :=
  Matrix.map_mul (f := Int.castRingHom S)

theorem intMat_one (S : Type) [Ring S] : intMat S (1 : Mx g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem act_mul (s s' : Mx g ℤ) (t : Tor g) : act (s * s') t = act s (act s' t) := by
  obtain ⟨a, rfl⟩ := cls_surj t
  rw [act_cls, act_cls, act_cls, intMat_mul, mulVec_mulVec]

theorem act_one (t : Tor g) : act 1 t = t := by
  obtain ⟨a, rfl⟩ := cls_surj t
  rw [act_cls, intMat_one, one_mulVec]

theorem cast_mulVec (s : Mx g ℤ) (a : HomologyBasisIndex g → ℚ) :
    (fun i => ((intMat ℚ s *ᵥ a) i : ℝ)) = intMat ℝ s *ᵥ fun i => (a i : ℝ) := by
  funext i
  simp [mulVec, dotProduct]

theorem dense {f f' : (HomologyBasisIndex g → ℝ) → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ a : HomologyBasisIndex g → ℚ, f (fun i => a i) = f' fun i => a i) (a : HomologyBasisIndex g → ℝ) : f a = f' a := by
  have d : DenseRange (Pi.map fun (_ : HomologyBasisIndex g) (q : ℚ) => (q : ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  exact congrFun (d.equalizer hf hf' (funext h)) a

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g}

theorem on_map {z : Fin X.m → ℂ} (τ : ℂ →+* ℂ) (h : X.IsPointOfBase z) : X.IsPointOfBase (τ ∘ z) := fun q hq => by
  have := congrArg τ.toRatAlgHom (h q hq)
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at this
  exact this

theorem of_same {z : Fin X.m → ℂ} {t : Tor g} {P Q : Fin (X.n + 1) → ℂ} (h : Same Q P) (hP : IsPt X z t P) : IsPt X z t Q := by
  obtain ⟨a, ha, hP⟩ := hP
  exact ⟨a, ha, trans h hP⟩

theorem pt_ne {z : Fin X.m → ℂ} {t : Tor g} {P : Fin (X.n + 1) → ℂ} (hP : IsPt X z t P) : P ≠ 0 := hP.choose_spec.2.1

theorem pt_conj {z : Fin X.m → ℂ} {τ : ℂ →+* ℂ} {κ : Tor g ≃+ Tor g} {t : Tor g} {P : Fin (X.n + 1) → ℂ}
    (h : Carries X τ z κ) (hP : IsPt X z t P) : IsPt X (τ ∘ z) (κ t) (τ ∘ P) := by
  obtain ⟨a, rfl, hP⟩ := hP
  obtain ⟨b, hb⟩ := cls_surj (κ (cls a))
  exact ⟨b, hb, trans (map τ hP) (h a b hb.symm)⟩

theorem pt_move {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ} {b : HomologyBasisIndex g → ℚ} (h : Moves X z z' γ (fun i => b i) s)
    (t : Tor g) (P : Fin (X.n + 1) → ℂ) (hP : IsPt X z (t + cls b) P) : IsPt X z' (act s t) (γ *ᵥ P) := by
  obtain ⟨a, ha, hP⟩ := hP
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + b := ⟨a - b, (sub_add_cancel _ _).symm⟩
  rw [cls_add, add_left_inj] at ha
  subst ha
  refine ⟨_, (act_cls s a).symm, trans (mulVec_same h.frame hP) ?_⟩
  have := h.same fun i => a i
  rw [← cast_mulVec] at this
  have e : (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + fun i => (b i : ℝ) := funext fun i => by simp
  simp only [point]
  rw [e]
  exact this

theorem isPt_act_of_moves_zero {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ} (h : Moves X z z' γ 0 s)
    {t : Tor g} {P : Fin (X.n + 1) → ℂ} (hP : IsPt X z t P) : IsPt X z' (act s t) (γ *ᵥ P) := by
  have e : (0 : HomologyBasisIndex g → ℝ) = fun i => ((0 : HomologyBasisIndex g → ℚ) i : ℝ) := funext fun i => by simp
  rw [e] at h
  exact pt_move h t P (by rwa [cls_zero, add_zero])

theorem moves_comp {z z' z'' : Fin X.m → ℂ} {γ γ' : HomogeneousSquareMatrix X.n ℂ} {s s' : Mx g ℤ} (h : Moves X z z' γ 0 s) (h' : Moves X z' z'' γ' 0 s') :
    Moves X z z'' (γ' * γ) 0 (s' * s) := by
  obtain ⟨L, hL⟩ := h.linear
  obtain ⟨L', hL'⟩ := h'.linear
  refine ⟨h'.unit.mul h.unit, h'.frame.mul h.frame, ⟨L' ∘ₗ L, fun a => ?_⟩, fun a => ?_⟩
  · rw [LinearMap.comp_apply, hL, hL', intMat_mul, mulVec_mulVec]
  · rw [intMat_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    have := h'.same (intMat ℝ s *ᵥ a)
    rw [add_zero] at this
    exact trans (mulVec_same h'.frame (h.same a)) this

theorem moves_inv {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ} (h : Moves X z z' γ 0 s) : Moves X z' z γ⁻¹ 0 s⁻¹ := by
  obtain ⟨L, hL⟩ := h.linear
  have e (a : HomologyBasisIndex g → ℝ) : intMat ℝ s *ᵥ intMat ℝ s⁻¹ *ᵥ a = a := by
    rw [mulVec_mulVec, ← intMat_mul, mul_inv h.unit, intMat_one, one_mulVec]
  have su : Function.Surjective L := fun w => ⟨_, by rw [hL (intMat ℝ s⁻¹ *ᵥ (X.period z').symm w), e, LinearEquiv.apply_symm_apply]⟩
  let M := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.2 su, su⟩
  refine ⟨inv_unit h.unit, inv_unit h.frame, ⟨M.symm.toLinearMap, fun a => ?_⟩, fun a => ?_⟩
  · refine M.symm_apply_eq.2 ?_
    show _ = L _
    rw [hL, e]
  · have := mulVec_same (inv_unit h.frame) (h.same (intMat ℝ s⁻¹ *ᵥ a))
    rw [mulVec_mulVec, inv_mul h.frame, one_mulVec, e, add_zero] at this
    rw [add_zero]
    exact symm this

theorem moves_scale {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {b : HomologyBasisIndex g → ℝ} {s : Mx g ℤ} {c : ℂ} (h : Moves X z z' γ b s) (hc : c ≠ 0) :
    Moves X z z' (c • γ) b s := by
  refine ⟨h.unit, ?_, h.linear, fun a => ?_⟩
  · rw [Algebra.smul_def]
    exact (hc.isUnit.map _).mul h.frame
  · rw [smul_mulVec]
    exact trans (smul_left hc (h.same a).1) (h.same a)

variable (Φ : Frames X 3)
include Φ

theorem theta_same {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) (a b : HomologyBasisIndex g → ℝ) :
    Same (X.theta z (X.period z a)) (X.theta z (X.period z b)) ↔ ∀ i, ∃ k : ℤ, a i - b i = k := by
  have p : (Φ.fr ⟨z, hz⟩).Ω = X.period z := Φ.period ⟨z, hz⟩
  have t (w) : Same (X.theta z w) ((Φ.fr ⟨z, hz⟩).θ w) := Φ.theta ⟨z, hz⟩ w
  rw [← p]
  refine ⟨fun h => (Φ.fr ⟨z, hz⟩).inj a b (trans (symm (t _)) (trans h (t _))), fun h => ?_⟩
  choose k hk using h
  refine trans (t _) (trans ⟨(Φ.fr _).ne _, ?_⟩ (symm (t _)))
  have e : a = b + fun i => (k i : ℝ) := funext fun i => by rw [Pi.add_apply, ← hk i]; ring
  rw [e, map_add]
  exact ⟨_, funext fun i => ((Φ.fr ⟨z, hz⟩).theta i).shift k _⟩

theorem pt_point {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) (a : HomologyBasisIndex g → ℚ) : IsPt X z (cls a) (point X z a) :=
  ⟨a, rfl, refl (Φ.theta ⟨z, hz⟩ _).1⟩

theorem pt_ex {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) (t : Tor g) : ∃ P, IsPt X z t P := by
  obtain ⟨a, rfl⟩ := cls_surj t
  exact ⟨_, pt_point Φ hz a⟩

theorem pt_same {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) {t t' : Tor g} {P P' : Fin (X.n + 1) → ℂ} (h : IsPt X z t P) (h' : IsPt X z t' P') :
    Same P P' ↔ t = t' := by
  obtain ⟨a, rfl, h⟩ := h
  obtain ⟨a', rfl, h'⟩ := h'
  have e : Same (point X z a) (point X z a') ↔ cls a = cls a' := by
    rw [cls_eq]
    refine (theta_same Φ hz _ _).trans (forall_congr' fun i => exists_congr fun k => ?_)
    norm_cast
  rw [← e]
  exact ⟨fun s => trans (symm h) (trans s h'), fun s => trans h (trans s (symm h'))⟩

theorem cont (z : Pts X) : Continuous fun a : HomologyBasisIndex g → ℝ => (Φ.fr z).θ (X.period z a) :=
  (continuous_pi fun i => ((Φ.fr z).theta i).diff.continuous).comp (X.period z).toLinearMap.continuous_of_finiteDimensional

theorem pt_span {z : Fin X.m → ℂ} (hz : X.IsPointOfBase z) (l : Fin (X.n + 1) → ℂ) (h : ∀ t P, IsPt X z t P → l ⬝ᵥ P = 0) : l = 0 := by
  have d := dense (f := fun a => l ⬝ᵥ (Φ.fr ⟨z, hz⟩).θ (X.period z a)) (f' := fun _ => 0)
    (continuous_const.dotProduct (cont Φ ⟨z, hz⟩)) continuous_const
    fun a => h _ _ (of_same (symm (Φ.theta ⟨z, hz⟩ _)) (pt_point Φ hz a))
  refine funext (Fintype.linearIndependent_iff.1 (Φ.fr ⟨z, hz⟩).indep l (funext fun w => ?_))
  have := d ((X.period z).symm w)
  simp only [LinearEquiv.apply_symm_apply] at this
  simpa [dotProduct] using this

theorem moves_of {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ} {L : E g →ₗ[ℂ] E g} (b : HomologyBasisIndex g → ℚ) (hz : X.IsPointOfBase z) (hz' : X.IsPointOfBase z')
    (hs : IsUnit s) (hγ : IsUnit γ) (hL : Induces X z z' s L)
    (h : ∀ t P, IsPt X z (t + cls b) P → IsPt X z' (act s t) (γ *ᵥ P)) : Moves X z z' γ (fun i => b i) s := by
  have t (w) : Same (X.theta z w) ((Φ.fr ⟨z, hz⟩).θ w) := Φ.theta ⟨z, hz⟩ w
  have t' (w) : Same (X.theta z' w) ((Φ.fr ⟨z', hz'⟩).θ w) := Φ.theta ⟨z', hz'⟩ w
  refine ⟨hs, hγ, ⟨L, hL⟩, fun a => trans (mulVec_same hγ (t _)) (trans ?_ (symm (t' _)))⟩
  have c : Continuous fun a : HomologyBasisIndex g → ℝ => γ *ᵥ (Φ.fr ⟨z, hz⟩).θ (X.period z (a + fun i => (b i : ℝ))) :=
    continuous_const.matrix_mulVec ((cont Φ ⟨z, hz⟩).comp (continuous_id.add continuous_const))
  have c' : Continuous fun a : HomologyBasisIndex g → ℝ => (Φ.fr ⟨z', hz'⟩).θ (X.period z' (intMat ℝ s *ᵥ a)) :=
    (cont Φ ⟨z', hz'⟩).comp (continuous_const.matrix_mulVec continuous_id)
  refine of_minors (mulVec_ne hγ ((Φ.fr _).ne _)) ((Φ.fr _).ne _) fun i k => ?_
  refine dense (((continuous_apply i).comp c).mul ((continuous_apply k).comp c'))
    (((continuous_apply k).comp c).mul ((continuous_apply i).comp c')) (fun q => ?_) a
  have h1 := h (cls q) _ (pt_point Φ hz (q + b))
  rw [act_cls] at h1
  have h2 := (pt_same Φ hz' h1 (pt_point Φ hz' _)).2 rfl
  have e : (fun i => ((q + b) i : ℝ)) = (fun i => (q i : ℝ)) + fun i => (b i : ℝ) := funext fun i => by simp
  simp only [point] at h2
  rw [e, cast_mulVec] at h2
  exact minors (trans (mulVec_same hγ (symm (t _))) (trans h2 (t' _))) i k

theorem moves_unique {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s s' : Mx g ℤ} (hz' : X.IsPointOfBase z') (h : Moves X z z' γ 0 s)
    (h' : Moves X z z' γ 0 s') : s = s' := by
  ext i k
  by_contra ne
  have n : ((s i k : ℝ) - s' i k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ne)
  obtain ⟨m, hm⟩ := (theta_same Φ hz' _ _).1 (trans (symm (h.same (Pi.single k (1 / (2 * ((s i k : ℝ) - s' i k)))))) (h'.same _)) i
  simp only [mulVec_single, MulOpposite.smul_eq_mul_unop, Pi.smul_apply, MulOpposite.unop_op, col_apply, map_apply] at hm
  have : (1 : ℝ) = 2 * m := by rw [← hm]; field_simp
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega

theorem heis_conj {z : Fin X.m → ℂ} {τ : ℂ →+* ℂ} {κ : Tor g ≃+ Tor g} {ι : HomogeneousSquareMatrix X.n ℂ} {T : Tor g → HomogeneousSquareMatrix X.n ℂ} (hz : X.IsPointOfBase z)
    (h : Carries X τ z κ) (H : Heis X z ι T) : Heis X (τ ∘ z) (ι.map τ) fun c => (T (κ.symm c)).map τ := by
  have key (t P) (hP : IsPt X (τ ∘ z) t P) : ∃ (c : ℂ) (Q : _), c ≠ 0 ∧ IsPt X z (κ.symm t) Q ∧ P = c • (τ ∘ Q) := by
    obtain ⟨Q, hQ⟩ := pt_ex Φ hz (κ.symm t)
    obtain ⟨c, hc, e⟩ := coef ((pt_same Φ (on_map τ hz) hP (pt_conj h hQ)).2 (κ.apply_symm_apply t).symm)
    exact ⟨c, Q, hc, hQ, e⟩
  have three {c : Tor g} (hc : 3 • c = 0) : 3 • κ.symm c = 0 := by rw [← map_nsmul, hc, map_zero]
  refine ⟨fun t P hP => ?_, fun P hP => ?_, fun d t P hd hP => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨c, Q, hc, hQ, rfl⟩ := key t P hP
    have := pt_conj h (H.neg _ _ hQ)
    rw [map_neg, κ.apply_symm_apply] at this
    rw [mulVec_smul, map_mulVec]
    exact of_same (smul_left hc (pt_ne this)) this
  · obtain ⟨c, Q, hc, hQ, rfl⟩ := key 0 P hP
    rw [map_zero] at hQ
    rw [mulVec_smul, map_mulVec, H.fix Q hQ]
  · obtain ⟨c, Q, hc, hQ, rfl⟩ := key t P hP
    have := pt_conj h (H.add _ _ _ (three hd) hQ)
    rw [map_add, κ.apply_symm_apply, κ.apply_symm_apply] at this
    rw [mulVec_smul, map_mulVec]
    exact of_same (smul_left hc (pt_ne this)) this
  · have := congrArg τ.mapMatrix (H.cube _ (three hc))
    rwa [map_pow, map_one] at this
  · have := congrArg τ.mapMatrix (H.symm _ (three hc))
    rwa [map_mul, map_mul, map_mul, map_one] at this

omit Φ in
theorem heis_move {z z' : Fin X.m → ℂ} {γ : HomogeneousSquareMatrix X.n ℂ} {s : Mx g ℤ} {ι : HomogeneousSquareMatrix X.n ℂ} {T : Tor g → HomogeneousSquareMatrix X.n ℂ}
    (h : Moves X z z' γ 0 s) (H : Heis X z ι T) : Heis X z' (γ * ι * γ⁻¹) fun c => γ * T (act s⁻¹ c) * γ⁻¹ := by
  have e (t : Tor g) : act s (act s⁻¹ t) = t := by rw [← act_mul, mul_inv h.unit, act_one]
  have three {c : Tor g} (hc : 3 • c = 0) : 3 • act s⁻¹ c = 0 := by rw [← act_nsmul, hc, act_zero]
  have cj (A B : HomogeneousSquareMatrix X.n ℂ) : γ * A * γ⁻¹ * (γ * B * γ⁻¹) = γ * (A * B) * γ⁻¹ := by
    calc _ = γ * A * (γ⁻¹ * γ) * B * γ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [inv_mul h.frame]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  refine ⟨fun t P hP => ?_, fun P hP => ?_, fun d t P hd hP => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have := isPt_act_of_moves_zero h (H.neg _ _ (isPt_act_of_moves_zero (moves_inv h) hP))
    rwa [act_neg, e, mulVec_mulVec, mulVec_mulVec] at this
  · have := isPt_act_of_moves_zero (moves_inv h) hP
    rw [act_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, H.fix _ this, mulVec_mulVec, mul_inv h.frame, one_mulVec]
  · have := isPt_act_of_moves_zero h (H.add _ _ _ (three hd) (isPt_act_of_moves_zero (moves_inv h) hP))
    rwa [act_add, e, e, mulVec_mulVec, mulVec_mulVec] at this
  · have := H.cube _ (three hc)
    rw [pow_three] at this
    rw [pow_three, cj, cj, this, Matrix.mul_one, mul_inv h.frame]
  · rw [cj, cj, cj, H.symm _ (three hc), Matrix.mul_one, mul_inv h.frame]

end CalcAux

open CalcAux in
theorem fCalc : TorsionPointCalculus := fun _ _ _ _ Φ =>
  { ex := fun _ t hz => pt_ex Φ hz t
    ne := pt_ne
    same := fun hz h h' => pt_same Φ hz h h'
    smul := fun h hc => of_same (smul_left hc (pt_ne h)) h
    span := fun l hz h => pt_span Φ hz l h
    conj := pt_conj
    moves := fun b hz hz' hs hγ hL => ⟨pt_move, moves_of Φ b hz hz' hs hγ hL⟩
    comp := moves_comp
    inv := moves_inv
    scale := moves_scale
    unique := moves_unique Φ
    heis_conj := heis_conj Φ
    heis_move := fun _ _ => heis_move }

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
