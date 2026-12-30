import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped TensorProduct

noncomputable section
namespace SectionsAndComplements.Close.Gq.Twist
open MainClauses.ArithmeticGeometry FunctorialLifts Weil
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)

variable {n m : ℕ}

theorem exists_unit {f : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ} (h : Function.Surjective f) : ∃ X : GL (Fin n) ℂ, ∀ z, X.val *ᵥ z = f z :=
  have e (z) : LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.congr_fun (toLin'_toMatrix' f) z
  ⟨(mulVec_surjective_iff_isUnit.1 (funext e ▸ h)).unit, e⟩

theorem one_vec (M : LocalCorrespondence.Mat 1) (y : Fin 1 → ℂ) : M *ᵥ y = M.trace • y := funext fun a => by
  rw [Subsingleton.elim a 0, trace_fin_one]
  simp [mulVec, dotProduct]

theorem one_ne (g : GL (Fin 1) ℂ) : g.val.trace ≠ 0 := ((trace_fin_one _).trans (det_fin_one _).symm).trans_ne g.det_ne_zero

theorem chain {a b c : LocalCorrespondence.Mat n} {X Y : GL (Fin n) ℂ} {s t : ℂ} (h : b * X.val = s • (X.val * a)) (h' : c * Y.val = t • (Y.val * b)) :
    c * (Y * X).val = (t * s) • ((Y * X).val * a) := by
  rw [Units.val_mul, ← mul_assoc, h', smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul, mul_assoc]

theorem trace_eq {a b : LocalCorrespondence.Mat n} {X : GL (Fin n) ℂ} {s : ℂ} (h : b * X.val = s • (X.val * a)) : b.trace = s * a.trace := by
  rw [(Units.eq_mul_inv_iff_mul_eq X).2 h, smul_mul_assoc, trace_smul, trace_units_conj, smul_eq_mul]

section
variable {x : LocalCorrespondence.LF} {V U : LocalCorrespondence.WD x n}

def ScaledAt (c : x.W → ℂ) (V U : LocalCorrespondence.WD x n) : Prop := ∃ X : GL (Fin n) ℂ, U.N * X.val = X.val * V.N ∧ ∀ w, U.ρ w * X.val = c w • (X.val * V.ρ w)

theorem sum_fin : LocalCorrespondence.WD.IsSum (fun _ : Unit => V) 0 U ↔ ScaledAt 1 V U := by
  have e (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]
  refine ⟨fun ⟨_, j, s, p⟩ => ?_, fun ⟨X, p, q⟩ => ⟨by simp, fun _ => X.val, ?_, fun _ => ⟨p, fun w => (q w).trans (congrArg (· • _) (e w).symm)⟩⟩⟩
  · rw [iSup_unique, LinearMap.range_eq_top] at s
    exact ⟨(mulVec_surjective_iff_isUnit.1 s).unit, (p ()).1, fun w => ((p ()).2 w).trans (congrArg (· • _) (e w))⟩
  · rw [iSup_unique, LinearMap.range_eq_top]
    exact mulVec_surjective_iff_isUnit.2 X.isUnit

theorem isTensor_iff_scaledAt (W : LocalCorrespondence.WD x 1) : V.IsTensorProductWD W U ↔ ScaledAt W.tr V U := by
  have N (b) : W.N *ᵥ b = 0 := by rw [one_vec, (isNilpotent_trace_of_isNilpotent W.nil).eq_zero, zero_smul]
  refine ⟨fun ⟨_, t, s, p⟩ => ?_, fun ⟨X, p, q⟩ => ⟨(mul_one n).symm, ((LinearMap.proj 0).smulRight X.val.mulVecLin).flip, eq_top_iff.2 fun z _ => ?_, fun a b => ⟨?_, fun w => ?_⟩⟩⟩
  · obtain ⟨X, e⟩ := exists_unit (f := t.flip 1) (LinearMap.range_eq_top.1 (eq_top_iff.2 (s ▸ Submodule.span_le.2 fun _ ⟨a, b, h⟩ => ⟨b 0 • a, by
      rw [h, map_smul, LinearMap.flip_apply, ← map_smul]
      exact congrArg _ (funext fun i => (mul_one _).trans (congrArg b (Subsingleton.elim _ _)))⟩)))
    refine ⟨X, ext_iff_mulVec.2 fun a => ?_, fun w => ext_iff_mulVec.2 fun a => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, LinearMap.flip_apply, (p a 1).1, N, map_zero, add_zero, LinearMap.flip_apply]
    · rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, e, LinearMap.flip_apply, (p a 1).2, one_vec (W.ρ w), map_smul]
      rfl
  · obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 X.isUnit z
    exact Submodule.subset_span ⟨a, 1, (one_smul ℂ _).symm⟩
  · rw [N, map_zero, add_zero]
    show U.N *ᵥ b 0 • X.val *ᵥ a = b 0 • X.val *ᵥ V.N *ᵥ a
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, p]
  · rw [one_vec (W.ρ w), map_smul]
    show U.ρ w *ᵥ b 0 • X.val *ᵥ a = W.tr w • b 0 • X.val *ᵥ V.ρ w *ᵥ a
    rw [mulVec_smul, mulVec_mulVec, mulVec_mulVec, q, smul_mulVec, smul_comm]
end

variable {F : Type} [Field F]

section
variable {τ : F →+* ℂ} {a b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}

def ScaledAlong (c : ArchimedeanLanglandsParameter.W τ → ℂ) (a b : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) : Prop := ∃ X : GL (Fin n) ℂ, ∀ w, (mat b w).val * X.val = c w • (X.val * (mat a w).val)

theorem along_iff {c} : ScaledAlong c a b ↔ ∃ X : GL (Fin n) ℂ, ∀ w z, b w (X.val *ᵥ z) = c w • X.val *ᵥ a w z := by
  simp only [ScaledAlong, ext_iff_mulVec, smul_mulVec, ← mulVec_mulVec, mat_vec]

theorem equiv_iff {c} {V : Type} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ (ArchimedeanLanglandsParameter.W τ) V} (u : (Fin n → ℂ) ≃ₗ[ℂ] V) (h : ∀ w z, R w (u z) = c w • u (a w z)) :
    Nonempty (b.Equiv R) ↔ ScaledAlong c a b := by
  refine .trans ⟨fun ⟨e⟩ => ?_, fun ⟨X, p⟩ => ⟨.symm (.mk (u.symm.trans (.ofBijective X.val.mulVecLin
    ⟨mulVec_injective_iff_isUnit.2 X.isUnit, mulVec_surjective_iff_isUnit.2 X.isUnit⟩)) fun w => LinearMap.ext fun y => ?_)⟩⟩ along_iff.symm
  · obtain ⟨X, p⟩ := exists_unit (f := (u.trans e.symm.toLinearEquiv).toLinearMap) (LinearEquiv.surjective _)
    refine ⟨X, fun w z => ?_⟩
    rw [p, p]
    exact (LinearMap.congr_fun (e.symm.isIntertwining' w) (u z)).symm.trans ((congrArg e.symm (h w z)).trans (map_smul e.symm _ _))
  · obtain ⟨z, rfl⟩ := u.surjective y
    show X.val *ᵥ u.symm (R w (u z)) = b w (X.val *ᵥ u.symm (u z))
    rw [h, map_smul, u.symm_apply_apply, u.symm_apply_apply, p, mulVec_smul]

theorem det_eq (c : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 1 → ℂ)) (w) : LinearMap.det (c w) = (mat c w).val.trace :=
  (LinearMap.det_toMatrix' _).symm.trans ((det_fin_one _).trans (trace_fin_one _).symm)

theorem sum_inf : Nonempty (b.Equiv (Representation.directSum fun _ : Unit => a)) ↔ ScaledAlong 1 a b :=
  equiv_iff (DirectSum.lid ℂ _ Unit).symm fun w z => (DirectSum.lmap_lof (fun _ : Unit => a w) () z).trans (one_smul ℂ _).symm

theorem equiv_tprod_iff_scaledAlong (c : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin 1 → ℂ)) : Nonempty (b.Equiv (a.tprod c)) ↔ ScaledAlong (fun w => LinearMap.det (c w)) a b :=
  equiv_iff ((TensorProduct.rid ℂ _).symm.trans (TensorProduct.congr (.refl ℂ _) (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)) fun w z => by
    show a w z ⊗ₜ[ℂ] c w 1 = _ • a w z ⊗ₜ[ℂ] (1 : Fin 1 → ℂ)
    rw [← mat_vec c, one_vec, TensorProduct.tmul_smul, det_eq]
end

variable [NumberField F] {φ ψ χ : Fam F n}

def Scaled (c : ∀ v : RamanujanSelberg.Pl F, (lf v).W → ℂ) (c' : ∀ τ : F →+* ℂ, ArchimedeanLanglandsParameter.W τ → ℂ) (ψ χ : Fam F n) : Prop :=
  (∀ v, ScaledAt (c v) (ψ.fin v) (χ.fin v)) ∧ ∀ τ, ScaledAlong (c' τ) (ψ.inf τ) (χ.inf τ)

theorem Scaled.refl (ψ : Fam F n) : Scaled 1 1 ψ ψ := ⟨fun _ => ⟨1, by simp, fun _ => by simp⟩, fun _ => ⟨1, fun _ => by simp⟩⟩

theorem Scaled.trans {c c' e e'} (h : Scaled c c' φ ψ) (h' : Scaled e e' ψ χ) : Scaled (e * c) (e' * c') φ χ :=
  ⟨fun v => (h.1 v).elim fun X p => (h'.1 v).elim fun Y q => ⟨Y * X, LiftsAlongModels.chain p.1 q.1, fun w => chain (p.2 w) (q.2 w)⟩,
    fun τ => (h.2 τ).elim fun X p => (h'.2 τ).elim fun Y q => ⟨Y * X, fun w => chain (p w) (q w)⟩⟩

theorem twisted_iff {ι : Type} [Fintype ι] {η : ι → Fam F 1} {d : ι → ℤ} :
    IsTwisted η d ψ χ ↔ Scaled (fun v w => ∏ i, ((η i).fin v).tr w ^ d i) (fun τ w => ∏ i, LinearMap.det ((η i).inf τ w) ^ d i) ψ χ :=
  ⟨fun h => ⟨h.1, fun τ => along_iff.2 (h.2 τ)⟩, fun h => ⟨h.1, fun τ => along_iff.1 (h.2 τ)⟩⟩

theorem twisted_one {η : Fam F 1} : IsTwisted ![η] 1 ψ χ ↔ Scaled (fun v => (η.fin v).tr) (fun τ w => LinearMap.det (η.inf τ w)) ψ χ := by
  simp only [twisted_iff, Fin.prod_univ_one, cons_val_zero, Pi.one_apply, zpow_one]

theorem tensor (η : Fam F 1) (ψ χ : Fam F n) : IsTwisted ![η] 1 ψ χ ↔ ∃ Z, ψ.IsTensorFamily η Z ∧ IsSum (fun _ : Unit => Z) χ := by
  have key (l) (e : n = l) : IsTwisted ![η] 1 ψ χ ↔ ∃ Z : Fam F l, ((∀ v, (ψ.fin v).IsTensorProductWD (η.fin v) (Z.fin v)) ∧
      ∀ τ, Nonempty ((Z.inf τ).Equiv ((ψ.inf τ).tprod (η.inf τ)))) ∧ IsSum (fun _ : Unit => Z) χ := by
    subst e
    simp only [twisted_one, IsSum, isTensor_iff_scaledAt, equiv_tprod_iff_scaledAlong, sum_fin, sum_inf]
    refine ⟨fun h => ⟨χ, h, Scaled.refl χ⟩, fun ⟨Z, p, q⟩ => ?_⟩
    have := Scaled.trans (e := 1) (e' := 1) p q
    rwa [one_mul, one_mul] at this
  exact key _ (mul_one n).symm

end SectionsAndComplements.Close.Gq.Twist
